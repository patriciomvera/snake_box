import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H1_R1_H3_R1_H4_R1_H3_R1_H1_R1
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
private def s26208 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 107214598537270) (lf 57349) (lf 57349)) (node (lf 8486322024707295297670) (lf 954849988058923038) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 12322920488879339913230) (lf 1130538755527983112) (lf 12322920488879339913230) (lf 12322920488879339913230)) (node (lf 69826975162455) (lf 8560181070686570725444) (lf 69826975162455) (lf 69826975162455))) (node (node (lf 109960357789828) (lf 86869874556944) (lf 109960357789828) (lf 109960357789828)) (node (lf 130853629149326) (lf 783720898397323308) (lf 130853629149326) (lf 130853629149326)) (node (lf 12691792317210438565960) (lf 138004682096696) (lf 12691792317210438565960) (lf 12691792317210438565960)) (lf 3260709)) (node (node (lf 3556941843) (lf 8456732688) (lf 3556941843) (lf 3556941843)) (node (lf 516147) (lf 918829986730311726) (lf 516147) (lf 516147)) (node (lf 1892547) (lf 74772696727560) (lf 1892547) (lf 1892547)) (lf 3195235)) (node (node (lf 10478020865789331144716) (lf 918820094212669468) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 48933166964805) (lf 100064014630966) (lf 48933166964805) (lf 48933166964805)) (node (lf 1941613) (lf 82469278122006) (lf 1941613) (lf 1941613)) (lf 878301993364799516))) (node (node (node (lf 7158066364012550996100) (lf 112163273293900) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 128104447402121) (lf 7527046293573482151976) (lf 128104447402121) (lf 128104447402121)) (node (lf 64327403610181) (lf 137998642118676) (lf 64327403610181) (lf 64327403610181)) (node (lf 2056315) (lf 1098987168514900038) (lf 2056315) (lf 2056315))) (node (node (lf 24740957921293) (lf 94564442800144) (lf 24740957921293) (lf 24740957921293)) (node (lf 33538930286629) (lf 819749695416352812) (lf 33538930286629) (lf 33538930286629)) (node (lf 1728715) (lf 108862053744710) (lf 1728715) (lf 1728715)) (lf 3506479)) (node (node (lf 810733704834072708) (lf 756690504540028956) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 8389107741) (lf 963865986225324078) (lf 8389107741) (lf 8389107741)) (node (lf 6778560549) (lf 1071931485487562760) (lf 6778560549) (lf 6778560549)) (lf 3539313)) (node (node (lf 1302685) (lf 6420223629252828135454) (lf 1302685) (lf 1302685)) (node (lf 114912455614601) (lf 112158508171340) (lf 114912455614601) (lf 114912455614601)) (node (lf 130307833036972) (lf 7305793448880598712356) (lf 130307833036972) (lf 130307833036972)) (lf 954849988058832926))) (node (node (node (lf 11074183301) (lf 117660831187030) (lf 11074183301) (lf 11074183301)) (node (lf 11745452171) (lf 810740297138339880) (lf 11745452171) (lf 11745452171)) (node (lf 1098999269653250196) (lf 137999715598372) (lf 1098999269653250196) (lf 1098999269653250196)) (lf 3227907)) (node (node (lf 918828892453707908) (lf 954862082686615568) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 1098977826827436180) (lf 94566456344620) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 14832804045) (lf 1130538762373087342) (lf 14832804045) (lf 14832804045)) (lf 3162439)) (node (node (lf 100615985488007) (lf 6641611578635998052380) (lf 100615985488007) (lf 100615985488007)) (node (lf 1613893) (lf 918833286473154612) (lf 1613893) (lf 1613893)) (node (lf 7047274535) (lf 135249460641806) (lf 7047274535) (lf 7047274535)) (lf 3473789)) (node (node (lf 95119098552453) (lf 774706003769131038) (lf 95119098552453) (lf 95119098552453)) (node (lf 99740291179273090748661770) (lf 8322285646) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 16040902830) (lf 1703992) (lf 16040902830) (lf 16040902830)) (lf 92369916264488))) (node (node (node (lf 10134610055) (lf 819740897712504848) (lf 10134610055) (lf 10134610055)) (node (lf 129753983303844) (lf 918826691416653864) (lf 129753983303844) (lf 129753983303844)) (node (lf 1108007568553951430) (lf 2056248) (lf 1108007568553951430) (lf 1108007568553951430)) (lf 3375385)) (node (node (lf 95668115988614) (lf 112156629106704) (lf 95668115988614) (lf 95668115988614)) (node (lf 93696104730988573316399126) (lf 7896017207143898185774) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 14967029918) (lf 738665109437841416) (lf 14967029918) (lf 14967029918)) (lf 3424599)) (node (node (lf 3825377289) (lf 810733701276532764) (lf 3825377289) (lf 3825377289)) (node (lf 1630279) (lf 900819986267308086) (lf 1630279) (lf 1630279)) (node (lf 1908841) (lf 936856484565254164) (lf 1908841) (lf 1908841)) (lf 107212987154448)) (node (node (lf 88859811120685952419553314) (lf 810734800788160542) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 114912724033677) (lf 1130484879457419272) (lf 114912724033677) (lf 114912724033677)) (node (lf 64329148440629) (lf 15838576728) (lf 64329148440629) (lf 64329148440629)) (lf 107214061289518)))) (node (node (node (node (lf 1106053) (lf 109964249792584) (lf 1106053) (lf 1106053)) (node (lf 57727112241189) (lf 954849988864278558) (lf 57727112241189) (lf 57727112241189)) (node (lf 1712328) (lf 137998105247756) (lf 1712328) (lf 1712328)) (node (lf 13798700558169410289718) (lf 114362363347012) (lf 13798700558169410289718) (lf 13798700558169410289718))) (node (node (lf 109962438189188) (lf 819747494782369808) (lf 109962438189188) (lf 109962438189188)) (node (lf 3691421747) (lf 783720901484331052) (lf 3691421747) (lf 3691421747)) (node (lf 778323) (lf 1130512371275055172) (lf 778323) (lf 778323)) (lf 3260711)) (node (node (lf 5704491029) (lf 6715326497336932417564) (lf 5704491029) (lf 5704491029)) (node (lf 94905178124558540946620442) (lf 918829989817319470) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 1925283) (lf 882780299661443080) (lf 1925283) (lf 1925283)) (lf 3342691)) (node (node (lf 10537312397) (lf 85770229104668) (lf 10537312397) (lf 10537312397)) (node (lf 48933166964745) (lf 109959484915784) (lf 48933166964745) (lf 48933166964745)) (node (lf 8389501029) (lf 91270471270436) (lf 8389501029) (lf 8389501029)) (lf 963856087936163868))) (node (node (node (lf 2483134469) (lf 117660831105102) (lf 2483134469) (lf 2483134469)) (node (lf 1044928033423917192) (lf 774711501327269928) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 102762089264516544363790356) (lf 1130493676490096662) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (lf 2056427)) (node (node (lf 81000834017446539126980612) (lf 819750793317302288) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 64324987297813) (lf 819749698503360556) (lf 64324987297813) (lf 64324987297813)) (node (lf 9224371956932425629850) (lf 1130534361642156102) (lf 9224371956932425629850) (lf 9224371956932425629850)) (lf 3359031)) (node (node (lf 954862087519248516) (lf 756690507761254428) (lf 954862087519248516) (lf 954862087519248516)) (node (lf 4228243487) (lf 7379517383576880857140) (lf 4228243487) (lf 4228243487)) (node (lf 15638241445) (lf 13959790604) (lf 15638241445) (lf 15638241445)) (lf 3309941)) (node (node (lf 352291) (lf 7822176178857304195102) (lf 352291) (lf 352291)) (node (lf 128106595131529) (lf 954875279510765644) (lf 128106595131529) (lf 128106595131529)) (node (lf 8523735147) (lf 107763280150566) (lf 8523735147) (lf 8523735147)) (lf 107212987695134))) (node (node (node (lf 1006706695) (lf 8322285603) (lf 1006706695) (lf 1006706695)) (node (lf 24741897609229) (lf 810740300225347624) (lf 24741897609229) (lf 24741897609229)) (node (lf 65426915254343) (lf 137999715860516) (lf 65426915254343) (lf 65426915254343)) (lf 3350935)) (node (node (lf 43431850270727) (lf 98964502642704) (lf 43431850270727) (lf 43431850270727)) (node (lf 65425170178103) (lf 954857687458938924) (lf 65425170178103) (lf 65425170178103)) (node (lf 1826911) (lf 639585919782993928) (lf 1826911) (lf 1826911)) (lf 3293515)) (node (node (lf 819742003734659206) (lf 783712102304301084) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 97926681079912863791333380) (lf 98962489589812) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 7986798631) (lf 82473304375316) (lf 7986798631) (lf 7986798631)) (lf 3383707)) (node (node (lf 99517413499013) (lf 6715398556030482104350) (lf 99517413499013) (lf 99517413499013)) (node (lf 1679437) (lf 116556554829908) (lf 1679437) (lf 1679437)) (node (lf 24696963176) (lf 15972810808) (lf 24696963176) (lf 24696963176)) (lf 92369916510248))) (node (node (node (lf 13355901063) (lf 85768349646864) (lf 13355901063) (lf 13355901063)) (node (lf 1433647) (lf 7896161319033439420456) (lf 1433647) (lf 1433647)) (node (lf 1108007568553853078) (lf 2056280) (lf 1108007568553853078) (lf 1108007568553853078)) (lf 3391773)) (node (node (lf 149534722342924) (lf 117653516173328) (lf 149534722342924) (lf 149534722342924)) (node (lf 100617260679318) (lf 7379517380278345973806) (lf 100617260679318) (lf 100617260679318)) (node (lf 193520556818524) (lf 747672310840082440) (lf 193520556818524) (lf 193520556818524)) (lf 3359067)) (node (node (lf 1261038683465875464) (lf 7527091322972686172188) (lf 1261038683465875464) (lf 1261038683465875464)) (node (lf 98531217821735768226848834) (lf 900819989488533558) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 15638257833) (lf 1071971070456479764) (lf 15638257833) (lf 15638257833)) (lf 5235040272)) (node (node (lf 100617059377319) (lf 7527091324072197799966) (lf 100617059377319) (lf 100617059377319)) (node (lf 8707854109071898132676) (lf 16845438984) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 64328208916533) (lf 130857453863016) (lf 64328208916533) (lf 64328208916533)) (lf 107214061666350)))) (node (node (node (node (lf 1597573) (lf 112155421147203) (lf 1597573) (lf 1597573)) (node (lf 31338833158153) (lf 963857189998084126) (lf 31338833158153) (lf 31338833158153)) (node (lf 102158438002440724053245970) (lf 1130512367651176462) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 16577781943) (lf 1044942872669519940) (lf 16577781943) (lf 16577781943))) (node (node (lf 13624254603) (lf 92367432777744) (lf 13624254603) (lf 13624254603)) (node (lf 16308936883) (lf 7527082324569524437036) (lf 16308936883) (lf 16308936883)) (node (lf 104576584825608356753915930) (lf 138001863344196) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (lf 3244331)) (node (node (lf 46732801187861) (lf 711654509474201628) (lf 46732801187861) (lf 46732801187861)) (node (lf 2056363) (lf 95663954706478) (lf 2056363) (lf 2056363)) (node (lf 7315726437) (lf 8560181037701221892104) (lf 7315726437) (lf 7315726437)) (lf 3309929)) (node (node (lf 10551816850382935736334) (lf 954848891365916700) (lf 10551816850382935736334) (lf 10551816850382935736334)) (node (lf 57729259970569) (lf 954873080621727816) (lf 57729259970569) (lf 57729259970569)) (node (lf 7315497005) (lf 108862657576996) (lf 7315497005) (lf 7315497005)) (lf 107212853706780))) (node (node (node (lf 4630814725) (lf 13087244366) (lf 4630814725) (lf 4630814725)) (node (lf 1400875) (lf 7379481348182792060968) (lf 1400875) (lf 1400875)) (node (lf 134705007206597) (lf 1130512368188047382) (lf 134705007206597) (lf 134705007206597)) (lf 14020088513050138345532)) (node (node (lf 95118293049477) (lf 954858784151683088) (lf 95118293049477) (lf 95118293049477)) (node (lf 93091568025198314593222676) (lf 918828887218683948) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 8389402717) (lf 138004548681836) (lf 8389402717) (lf 8389402717)) (lf 3391803)) (node (node (lf 3691241495) (lf 7379472334386467536924) (lf 3691241495) (lf 3691241495)) (node (lf 565315) (lf 819754096684089396) (lf 565315) (lf 565315)) (node (lf 16443547845) (lf 936830095883141134) (lf 16443547845) (lf 16443547845)) (lf 3342711)) (node (node (lf 1400995) (lf 6420241643651337650206) (lf 1400995) (lf 1400995)) (node (lf 8560226109437932765320) (lf 112158642536524) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 8523735119) (lf 135251071254566) (lf 8523735119) (lf 8523735119)) (lf 107212987940894))) (node (node (node (lf 4764852231) (lf 8456503363) (lf 4764852231) (lf 4764852231)) (node (lf 11068532857727317475340) (lf 819747499614322728) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 65427317907527) (lf 1130538757407031332) (lf 65427317907527) (lf 65427317907527)) (lf 3514795)) (node (node (lf 43433863667727) (lf 100064014286864) (lf 43433863667727) (lf 43433863667727)) (node (lf 30239992635415) (lf 94566322274348) (lf 30239992635415) (lf 30239992635415)) (node (lf 6510338079) (lf 936830095480487944) (lf 6510338079) (lf 6510338079)) (lf 3490125)) (node (node (lf 963870386419851398) (lf 783712105391308828) (lf 963870386419851398) (lf 963870386419851398)) (node (lf 125908377215173) (lf 954862085371232308) (lf 125908377215173) (lf 125908377215173)) (node (lf 15638257831) (lf 90169885884436) (lf 15638257831) (lf 15638257831)) (lf 3506559)) (node (node (lf 8412526040113757855906) (lf 7822203200455068467230) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 12249124496039062568972) (lf 117656200675414) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 16577896691) (lf 13288276038) (lf 16577896691) (lf 16577896691)) (lf 918841537910636588))) (node (node (node (lf 2751602697) (lf 783713199668314128) (lf 2751602697) (lf 2751602697)) (node (lf 11142328842320922066958) (lf 963862685677174824) (lf 11142328842320922066958) (lf 11142328842320922066958)) (node (lf 5973401685) (lf 16846274670) (lf 5973401685) (lf 5973401685)) (lf 3522845)) (node (node (lf 12013707411) (lf 116554675683344) (lf 12013707411) (lf 12013707411)) (node (lf 1107986125593821334) (lf 7896026214343152943150) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 106994141370981130044981282) (lf 13959757832) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3375457)) (node (node (lf 1261056277933621256) (lf 819740902410338332) (lf 1261056277933621256) (lf 1261056277933621256)) (node (lf 118210990497927) (lf 100062001217590) (lf 118210990497927) (lf 118210990497927)) (node (lf 15638012073) (lf 108861718052886) (lf 15638012073) (lf 15638012073)) (lf 13087014928)) (node (node (lf 127005875314855) (lf 900806792127774750) (lf 127005875314855) (lf 127005875314855)) (node (lf 8707854107422429315212) (lf 138002669043720) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 16443547861) (lf 891820483057057848) (lf 16443547861) (lf 16443547861)) (lf 963877534721294388)))) (node (node (node (node (lf 1597575) (lf 112163273048140) (lf 1597575) (lf 1597575)) (node (lf 10920724715757726105608) (lf 86869875327006) (lf 10920724715757726105608) (lf 10920724715757726105608)) (node (lf 16309215443) (lf 16845537300) (lf 16309215443) (lf 16309215443)) (node (lf 2023669) (lf 1044949476047650886) (lf 2023669) (lf 2023669))) (node (node (lf 1155085) (lf 918828887084204048) (lf 1155085) (lf 1155085)) (node (lf 8929043885775664726162) (lf 810742497369554988) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 2056413) (lf 1130538759554515012) (lf 2056413) (lf 2056413)) (lf 3506477)) (node (node (lf 99516339626117) (lf 6420223628153316507676) (lf 99516339626117) (lf 99516339626117)) (node (lf 4094074909) (lf 954858786836348974) (lf 4094074909) (lf 4094074909)) (node (lf 7315693637) (lf 1098992667415445512) (lf 7315693637) (lf 7315693637)) (lf 3375473)) (node (node (lf 86441664369572064459407374) (lf 85770229252124) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 114912455614661) (lf 109959485063240) (lf 114912455614661) (lf 114912455614661)) (node (lf 130307497500845) (lf 129753378816036) (lf 130307497500845) (lf 130307497500845)) (lf 878297595452440606))) (node (node (node (lf 13221568645) (lf 116561319559252) (lf 13221568645) (lf 13221568645)) (node (lf 90068884478223274941366282) (lf 783718702461075496) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 990909030104334484) (lf 1130537656955863062) (lf 990909030104334484) (lf 990909030104334484)) (lf 14093884496544902398014)) (node (node (lf 774704907278172292) (lf 95665967710224) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 134702322458773) (lf 918828890439909420) (lf 134702322458773) (lf 134702322458773)) (node (lf 6241820701) (lf 138005084799064) (lf 6241820701) (lf 6241820701)) (lf 3178821)) (node (node (lf 47832447049751) (lf 7895981168451274506268) (lf 47832447049751) (lf 47832447049751)) (node (lf 1614019) (lf 900818887963639860) (lf 1614019) (lf 1614019)) (node (lf 1892455) (lf 13959806990) (lf 1892455) (lf 1892455)) (lf 3375485)) (node (node (lf 88255274414894044227608610) (lf 7527046288075924013086) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 1663051) (lf 116556688949326) (lf 1663051) (lf 1663051)) (node (lf 69826438094895) (lf 882796792335859750) (lf 69826438094895) (lf 69826438094895)) (lf 878301994170105896))) (node (node (node (lf 9597689991) (lf 756690501989793808) (lf 9597689991) (lf 9597689991)) (node (lf 130303739125925) (lf 900812290893873192) (lf 130303739125925) (lf 130303739125925)) (node (lf 103367511432038939215151126) (lf 1130512369261789222) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (lf 3326223)) (node (node (lf 783713206178758790) (lf 109957605818384) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 93694038668630720082395158) (lf 7379508373079091216430) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 8523604047) (lf 936831194992132104) (lf 8523604047) (lf 8523604047)) (lf 3277139)) (node (node (lf 5972877333) (lf 7527082315773431414812) (lf 5972877333) (lf 5972877333)) (node (lf 7822338331541218279556) (lf 963869284760207412) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 16577781959) (lf 9932832788) (lf 16577781959) (lf 16577781959)) (lf 13087260707)) (node (node (lf 1368103) (lf 783713205037154334) (lf 1368103) (lf 1368103)) (node (lf 130306155323595) (lf 137998775836694) (lf 130306155323595) (lf 130306155323595)) (node (lf 16309182643) (lf 15570960488) (lf 16309182643) (lf 16309182643)) (lf 94568939520044))) (node (node (node (lf 79791760605864921497911300) (lf 954849988058529808) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 131403384971407) (lf 92367433465896) (lf 131403384971407) (lf 131403384971407)) (node (lf 53332287332425) (lf 138001997414456) (lf 53332287332425) (lf 53332287332425)) (lf 3473695)) (node (node (lf 14161436819) (lf 117656066375696) (lf 14161436819) (lf 14161436819)) (node (lf 1405154423445291048) (lf 900815588220796974) (lf 1405154423445291048) (lf 1405154423445291048)) (node (lf 1876163) (lf 130851011411976) (lf 1876163) (lf 1876163)) (lf 3490145)) (node (node (lf 1302683) (lf 900805695703154716) (lf 1302683) (lf 1302683)) (node (lf 1035937878814244998) (lf 954863184882860086) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 15906726091) (lf 129752439291926) (lf 15906726091) (lf 15906726091)) (lf 756694358065217564)) (node (node (lf 6715398561535624495238) (lf 7896125284738862252062) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 61028197523471) (lf 1130531058946473992) (lf 61028197523471) (lf 61028197523471)) (node (lf 1103514964915290292) (lf 108857557303352) (lf 1103514964915290292) (lf 1103514964915290292)) (lf 107214464319540))))) (node (node (node (node (node (lf 548871) (lf 109956397858883) (lf 548871) (lf 548871)) (node (lf 1384489) (lf 86867861684254) (lf 1384489) (lf 1384489)) (node (lf 14027423944) (lf 16845471756) (lf 14027423944) (lf 14027423944)) (node (lf 69826975031351) (lf 8781541999571487998020) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 900812293645844612) (lf 774711497837576208) (lf 900812293645844612) (lf 900812293645844612)) (node (lf 130853629116558) (lf 7822203208151649861676) (lf 130853629116558) (lf 130853629116558)) (node (lf 778333) (lf 138005084799032) (lf 778333) (lf 778333)) (lf 3309861)) (node (node (lf 29139004465171) (lf 6346391615862070296604) (lf 29139004465171) (lf 29139004465171)) (node (lf 516139) (lf 7822338317239982850094) (lf 516139) (lf 516139)) (node (lf 1892515) (lf 1107960283043135496) (lf 1892515) (lf 1892515)) (lf 3228003)) (node (node (lf 10478164980977407000588) (lf 918820094346887196) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 57729259987013) (lf 100064014860342) (lf 57729259987013) (lf 57729259987013)) (node (lf 8389501035) (lf 882787996242837526) (lf 8389501035) (lf 8389501035)) (lf 85767142006812))) (node (node (node (lf 872488965) (lf 116553870327875) (lf 872488965) (lf 872488965)) (node (lf 128104447385737) (lf 774711500119310376) (lf 128104447385737) (lf 128104447385737)) (node (lf 48933972254741) (lf 1130531059751780372) (lf 48933972254741) (lf 48933972254741)) (node (lf 1024123) (lf 1107994367903858758) (lf 1024123) (lf 1024123))) (node (node (lf 42333143965709) (lf 94566321848336) (lf 42333143965709) (lf 42333143965709)) (node (lf 31339638464533) (lf 7822239236948668891180) (lf 31339638464533) (lf 31339638464533)) (node (lf 2056403) (lf 138001997561926) (lf 2056403) (lf 2056403)) (lf 3375413)) (node (node (lf 954848892909928580) (lf 7822176177757792567324) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 4228309039) (lf 95665833902126) (lf 4228309039) (lf 4228309039)) (node (lf 15906709733) (lf 1098953083654438920) (lf 15906709733) (lf 15906709733)) (lf 3178869)) (node (node (lf 1294492) (lf 6641584558137745408030) (lf 1294492) (lf 1294492)) (node (lf 128106595147913) (lf 112158642389068) (lf 128106595147913) (lf 128106595147913)) (node (lf 1067481769849749676) (lf 882795692824231972) (lf 1067481769849749676) (lf 1067481769849749676)) (lf 954870333990141982))) (node (node (node (lf 13221666949) (lf 117660831416406) (lf 13221666949) (lf 13221666949)) (node (lf 15772016811) (lf 7822230227550390878248) (lf 15772016811) (lf 15772016811)) (node (lf 1761367) (lf 1130511269615927332) (lf 1761367) (lf 1761367)) (lf 3293443)) (node (node (lf 1171471) (lf 963869282075574288) (lf 1171471) (lf 1171471)) (node (lf 134152566636692) (lf 7896161321232462676012) (lf 134152566636692) (lf 134152566636692)) (node (lf 14832803997) (lf 1130538762775740532) (lf 14832803997) (lf 14832803997)) (lf 3293511)) (node (node (lf 118208171532423) (lf 6715398554930970476572) (lf 118208171532423) (lf 118208171532423)) (node (lf 46734412161093) (lf 918833288352202804) (lf 46734412161093) (lf 46734412161093)) (node (lf 7986864231) (lf 114358739206158) (lf 7986864231) (lf 7986864231)) (lf 3506557)) (node (node (lf 125905692598437) (lf 774706005648179230) (lf 125905692598437) (lf 125905692598437)) (node (lf 15772262603) (lf 8456503374) (lf 15772262603) (lf 15772262603)) (node (lf 131407344877742) (lf 720952) (lf 131407344877742) (lf 131407344877742)) (lf 107213658783784))) (node (node (node (lf 11208351879) (lf 85767141687312) (lf 11208351879) (lf 11208351879)) (node (lf 129753983303820) (lf 92365419823144) (lf 129753983303820) (lf 129753983303820)) (node (lf 999917328870719638) (lf 16845930564) (lf 999917328870719638) (lf 999917328870719638)) (lf 3408153)) (node (node (lf 9346855575561) (lf 112158508154896) (lf 9346855575561) (lf 9346855575561)) (node (lf 100617327796375) (lf 810743596881182766) (lf 100617327796375) (lf 100617327796375)) (node (lf 1585320401457348696) (lf 738665111585325064) (lf 1585320401457348696) (lf 1585320401457348696)) (lf 3490135)) (node (node (lf 5972860937) (lf 810733703155580956) (lf 5972860937) (lf 5972860937)) (node (lf 47834058006599) (lf 7822320307239519846454) (lf 47834058006599) (lf 47834058006599)) (node (lf 7047028777) (lf 882786896731209748) (lf 7047028777) (lf 7047028777)) (lf 92369915805712)) (node (node (lf 88859811084653856798556166) (lf 810734802667208734) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 130306960662733) (lf 1130485978969063432) (lf 130306960662733) (lf 130306960662733)) (node (lf 68727329300565) (lf 15972810840) (lf 68727329300565) (lf 68727329300565)) (lf 954870335063883822)))) (node (node (node (node (lf 1138821) (lf 109964250021960) (lf 1138821) (lf 1138821)) (node (lf 31338833174537) (lf 954849990743326750) (lf 31338833174537) (lf 31338833174537)) (node (lf 14027423944) (lf 1130493675953225742) (lf 14027423944) (lf 14027423944)) (node (lf 16577880279) (lf 1044949475913433156) (lf 16577880279) (lf 16577880279))) (node (node (lf 2885787659) (lf 954855485616750608) (lf 2885787659) (lf 2885787659)) (node (lf 7717969971) (lf 783720901618548780) (lf 7717969971) (lf 7717969971)) (node (lf 778315) (lf 138002669535300) (lf 778315) (lf 778315)) (lf 3309863)) (node (node (lf 3556941829) (lf 7379409283991684235292) (lf 3556941829) (lf 3556941829)) (node (lf 1466539) (lf 918829989951537198) (lf 1466539) (lf 1466539)) (node (lf 1990851) (lf 8560172030501967134728) (lf 1990851) (lf 1990851)) (lf 3178857)) (node (node (lf 14832345237) (lf 85770363322396) (lf 14832345237) (lf 14832345237)) (node (lf 57729259986953) (lf 109959619133512) (lf 57729259986953) (lf 57729259986953)) (node (lf 7315693613) (lf 747687704002871332) (lf 7315693613) (lf 7315693613)) (lf 85768349704220))) (node (node (node (lf 4630618117) (lf 6443089987) (lf 4630618117) (lf 4630618117)) (node (lf 1044928033423917192) (lf 774711503206318120) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 102762974726248130400632852) (lf 16845553686) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (lf 14020088513050675347548)) (node (node (lf 95118293049483) (lf 900815587817930768) (lf 95118293049483) (lf 95118293049483)) (node (lf 93089501971846011145191444) (lf 819749698637578284) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 1810525) (lf 1130537660177088582) (lf 1810525) (lf 1810525)) (lf 3424567)) (node (node (lf 1237015) (lf 6420241642551826022428) (lf 1237015) (lf 1237015)) (node (lf 8523341871) (lf 7896026217641687826484) (lf 8523341871) (lf 8523341871)) (node (lf 16443613413) (lf 9395961868) (lf 16443613413) (lf 16443613413)) (lf 3211639)) (node (node (lf 417827) (lf 756691605259616286) (lf 417827) (lf 417827)) (node (lf 128107132035209) (lf 963882478765523020) (lf 128107132035209) (lf 128107132035209)) (node (lf 7449960527) (lf 13960003622) (lf 7449960527) (lf 7449960527)) (lf 86869740642334))) (node (node (node (lf 2617319431) (lf 10939760736) (lf 2617319431) (lf 2617319431)) (node (lf 59926403915789) (lf 810740300359565352) (lf 59926403915789) (lf 59926403915789)) (node (lf 48934106488855) (lf 1130533259848810532) (lf 48934106488855) (lf 48934106488855)) (lf 3416479)) (node (node (lf 25840603766799) (lf 954863182198259728) (lf 25840603766799) (lf 25840603766799)) (node (lf 31339772698647) (lf 963864884700430380) (lf 31339772698647) (lf 31339772698647)) (node (lf 6510338135) (lf 5534689829625983565832) (lf 6510338135) (lf 6510338135)) (lf 3375437)) (node (node (lf 963857191810515078) (lf 7822203199355556839452) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 97926681115941660810297348) (lf 98964368638004) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 6912794663) (lf 675621311724306452) (lf 6912794663) (lf 6912794663)) (lf 3408255)) (node (node (lf 125906229502117) (lf 7379481342685233922078) (lf 125906229502117) (lf 125906229502117)) (node (lf 59928551661581) (lf 116556689047636) (lf 59928551661581) (lf 59928551661581)) (node (lf 24696946792) (lf 13960249412) (lf 24696946792) (lf 24696946792)) (lf 783720896249823267))) (node (node (node (lf 13356032135) (lf 85770228695056) (lf 13356032135) (lf 13356032135)) (node (lf 61026049777679) (lf 954855486422417448) (lf 61026049777679) (lf 61026049777679)) (node (lf 9076798001593970114710) (lf 16846225512) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 3440925)) (node (node (lf 149534722342920) (lf 6443089936) (lf 149534722342920) (lf 149534722342920)) (node (lf 135252212596902) (lf 7527091332868290822190) (lf 135252212596902) (lf 135252212596902)) (node (lf 193520556818520) (lf 9127264264) (lf 193520556818520) (lf 193520556818520)) (lf 3391835)) (node (node (lf 1261056275651919880) (lf 7822239228152575868956) (lf 1261056275651919880) (lf 1261056275651919880)) (node (lf 98531217785703672605851654) (lf 918834385984782390) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 128108608430249) (lf 90170020102166) (lf 128108608430249) (lf 128108608430249)) (lf 13086867472)) (node (node (lf 96218610196615) (lf 819742000042917918) (lf 96218610196615) (lf 96218610196615)) (node (lf 8117504253868195217548) (lf 137997836550152) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 13724904574675183108148) (lf 134156257230956) (lf 13724904574675183108148) (lf 13724904574675183108148)) (lf 107214061682734)))) (node (node (node (node (lf 1138823) (lf 954875284275494988) (lf 1138823) (lf 1138823)) (node (lf 57728185999397) (lf 963857190132301854) (lf 57728185999397) (lf 57728185999397)) (node (lf 14430150867) (lf 137998239465486) (lf 14430150867) (lf 14430150867)) (node (lf 16577650871) (lf 1098986069003272260) (lf 16577650871) (lf 16577650871))) (node (node (lf 11476787339) (lf 783720896249823248) (lf 11476787339) (lf 11476787339)) (node (lf 12282388627) (lf 810742496161595436) (lf 12282388627) (lf 12282388627)) (node (lf 1827037) (lf 1130531062973005892) (lf 1827037) (lf 1827037)) (lf 3375405)) (node (node (lf 99516339626131) (lf 711654511353249820) (lf 99516339626131) (lf 99516339626131)) (node (lf 2056347) (lf 95665833754670) (lf 2056347) (lf 2056347)) (node (lf 7852597349) (lf 8707754990291166740488) (lf 7852597349) (lf 7852597349)) (lf 3342697)) (node (node (lf 10551960965571011592206) (lf 963856088607408156) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 57730333745161) (lf 963880277863219272) (lf 57730333745161) (lf 57730333745161)) (node (lf 68726792233005) (lf 13959987236) (lf 68726792233005) (lf 68726792233005)) (lf 85770363232284))) (node (node (node (lf 9463472261) (lf 8456355907) (lf 9463472261) (lf 9463472261)) (node (lf 3154485291) (lf 7822203205952626606120) (lf 3154485291) (lf 3154485291)) (node (lf 121510330671253) (lf 137998776336406) (lf 121510330671253) (lf 121510330671253)) (lf 114852565098911132447113276)) (node (node (lf 112710479093893) (lf 963865983540641808) (lf 112710479093893) (lf 112710479093893)) (node (lf 99517816152213) (lf 7896125292435443646508) (lf 99517816152213) (lf 99517816152213)) (node (lf 6510321693) (lf 138004279394392) (lf 6510321693) (lf 6510321693)) (lf 3522875)) (node (node (lf 5838725143) (lf 7527046286976412385308) (lf 5838725143) (lf 5838725143)) (node (lf 581699) (lf 900818886755680308) (lf 581699) (lf 581699)) (node (lf 16443547813) (lf 82472901722126) (lf 16443547813) (lf 16443547813)) (lf 3449251)) (node (node (lf 1466531) (lf 6641602572536254922782) (lf 1466531) (lf 1466531)) (node (lf 1044945627757707400) (lf 112158642765900) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 8523735087) (lf 91265371144230) (lf 8523735087) (lf 8523735087)) (lf 774711505823563816))) (node (node (node (lf 2617434119) (lf 13087260768) (lf 2617434119) (lf 2617434119)) (node (lf 11068532865973856059404) (lf 7527172394363048755240) (lf 11068532865973856059404) (lf 11068532865973856059404)) (node (lf 65426780905495) (lf 16845684774) (lf 65426780905495) (lf 65426780905495)) (lf 3383707)) (node (node (lf 81605370723245044522893318) (lf 109956397858832) (lf 81605370723245044522893318) (lf 81605370723245044522893318)) (node (lf 65424633258023) (lf 94566456492076) (lf 65424633258023) (lf 65424633258023)) (node (lf 6376054863) (lf 666607517547266056) (lf 6376054863) (lf 6376054863)) (lf 3359055)) (node (node (lf 7896026205551422750854) (lf 783712105525526556) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 125907571875973) (lf 954862085505450036) (lf 125907571875973) (lf 125907571875973)) (node (lf 16577847527) (lf 91269397528596) (lf 16577847527) (lf 16577847527)) (lf 3539327)) (node (node (lf 8412490009117514285188) (lf 7895990176750040891422) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 12249124504285601153036) (lf 117656200904790) (lf 12249124504285601153036) (lf 12249124504285601153036)) (node (lf 16443662515) (lf 130855172161606) (lf 16443662515) (lf 16443662515)) (lf 954870334929666092))) (node (node (node (lf 4899086345) (lf 810734797835190288) (lf 4899086345) (lf 4899086345)) (node (lf 11142328850567594852366) (lf 963862687690440744) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 53332287348809) (lf 16846323828) (lf 53332287348809) (lf 53332287348809)) (lf 3359007)) (node (node (lf 14161191059) (lf 116556554731536) (lf 14161191059) (lf 14161191059)) (node (lf 3825655861) (lf 819750796135940142) (lf 3825655861) (lf 3825655861)) (node (lf 1892581) (lf 9127526408) (lf 1892581) (lf 1892581)) (lf 3408225)) (node (node (lf 237595) (lf 819740902544556060) (lf 237595) (lf 237595)) (node (lf 127008023044231) (lf 100063880265782) (lf 127008023044231) (lf 127008023044231)) (node (lf 1049465172316979368) (lf 13959872534) (lf 1049465172316979368) (lf 1049465172316979368)) (lf 8322048016)) (node (node (lf 100617059360903) (lf 900806793335734302) (lf 100617059360903) (lf 100617059360903)) (node (lf 8707854109071898083468) (lf 74772696489992) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 16443547829) (lf 114362363183160) (lf 16443547829) (lf 16443547829)) (lf 98962489499700)))) (node (node (node (node (lf 1204363) (lf 112163273277516) (lf 1204363) (lf 1204363)) (node (lf 10920940896786378424328) (lf 6641602578033813061672) (lf 10920940896786378424328) (lf 10920940896786378424328)) (node (lf 14430134419) (lf 137998641856532) (lf 14430134419) (lf 14430134419)) (node (lf 2023657) (lf 1098992671576195142) (lf 2023657) (lf 2023657))) (node (node (lf 15944059559947) (lf 94563234840592) (lf 15944059559947) (lf 15944059559947)) (node (lf 1482805) (lf 810742499248603180) (lf 1482805) (lf 1482805)) (node (lf 1827027) (lf 114362497417243) (lf 1827027) (lf 1827027)) (lf 3522861)) (node (node (lf 117108525670533) (lf 6641584557038233780252) (lf 117108525670533) (lf 117108525670533)) (node (lf 8389107765) (lf 954858786970566702) (lf 8389107765) (lf 8389107765)) (node (lf 7315693605) (lf 1107999866670202888) (lf 7315693605) (lf 7315693605)) (lf 3408241)) (node (node (lf 10671546511) (lf 85770363469852) (lf 10671546511) (lf 10671546511)) (node (lf 128106595147973) (lf 109959619280968) (lf 128106595147973) (lf 128106595147973)) (node (lf 130307833233612) (lf 130852890460196) (lf 130307833233612) (lf 130307833233612)) (lf 878301993499017246))) (node (node (node (lf 10000375941) (lf 116561319788628) (lf 10000375941) (lf 10000375941)) (node (lf 11745468587) (lf 783718702595293224) (lf 11745468587) (lf 11745468587)) (node (lf 1098999269653364884) (lf 1130538756467507222) (lf 1098999269653364884) (lf 1098999269653364884)) (lf 14093884496544365527102)) (node (node (lf 918820095354028164) (lf 819754091852234768) (lf 918820095354028164) (lf 918820095354028164)) (node (lf 99517749035156) (lf 954857684640317484) (lf 99517749035156) (lf 99517749035156)) (node (lf 8389369933) (lf 138005219033176) (lf 8389369933) (lf 8389369933)) (lf 3195205)) (node (node (lf 100615985488019) (lf 774704904257503260) (lf 100615985488019) (lf 100615985488019)) (node (lf 1630403) (lf 900818889842688052) (lf 1630403) (lf 1630403)) (node (lf 7449944167) (lf 9530179598) (lf 7449944167) (lf 7449944167)) (lf 3391869)) (node (node (lf 88255274378863047984037892) (lf 774706002561171486) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 5302231115) (lf 117654187327566) (lf 5302231115) (lf 5302231115)) (node (lf 16040935654) (lf 891803991590617126) (lf 16040935654) (lf 16040935654)) (lf 918841537642201128))) (node (node (node (lf 10134560903) (lf 774704900767711248) (lf 10134560903) (lf 10134560903)) (node (lf 130303739125901) (lf 900812292772921384) (lf 130303739125901) (lf 130303739125901)) (node (lf 118211661586583) (lf 137999850078246) (lf 118211661586583) (lf 118211661586583)) (lf 3408145)) (node (node (lf 86871016292486) (lf 109959484866576) (lf 86871016292486) (lf 86871016292486)) (node (lf 93696104730989123407855638) (lf 7527082325669036064814) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 6375989279) (lf 675614716802023432) (lf 6375989279) (lf 6375989279)) (lf 3391829)) (node (node (lf 3825393673) (lf 810733700068573212) (lf 3825393673) (lf 3825393673)) (node (lf 8412634141899923931268) (lf 98964368785460) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 16577781927) (lf 129752305074196) (lf 16577781927) (lf 16577781927)) (lf 85766403489808)) (node (node (lf 30239724216359) (lf 6715425577628246376478) (lf 30239724216359) (lf 30239724216359)) (node (lf 130305886871693) (lf 138005084799003) (lf 130305886871693) (lf 130305886871693)) (node (lf 9224480056519836713138) (lf 15839395948) (lf 9224480056519836713138) (lf 9224480056519836713138)) (lf 94564442988588))) (node (node (node (lf 110512261111943) (lf 963857187447488528) (lf 110512261111943) (lf 110512261111943)) (node (lf 131403384938639) (lf 6641611587432091074604) (lf 131403384938639) (lf 131403384938639)) (node (lf 6510288981) (lf 16845045816) (lf 6510288981) (lf 6510288981)) (lf 3490079)) (node (node (lf 7748434236364146507923) (lf 117656200593424) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 516157) (lf 7896107279136445759534) (lf 516157) (lf 516157)) (node (lf 1876131) (lf 135249057988616) (lf 1876131) (lf 1876131)) (lf 3514795)) (node (node (lf 1269907) (lf 900805695837372444) (lf 1269907) (lf 1269907)) (node (lf 8486466154191170060422) (lf 963870382258569270) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 15906726059) (lf 130851950936086) (lf 15906726059) (lf 15906726059)) (lf 878296495806578716)) (node (node (lf 8486322024707362447522) (lf 918821191845249054) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 12322920488879339946054) (lf 1130533257969762312) (lf 12322920488879339946054) (lf 12322920488879339946054)) (node (lf 2023543) (lf 13959364664) (lf 2023543) (lf 2023543)) (lf 107214464335924))))) (node (node (node (node (node (lf 548875) (lf 954873085252239432) (lf 548875) (lf 548875)) (node (lf 31338833174565) (lf 86869740732446) (lf 31338833174565) (lf 31338833174565)) (node (lf 14027423944) (lf 137998104985612) (lf 14027423944) (lf 14027423944)) (node (lf 65427854778423) (lf 9002902928456405270596) (lf 65427854778423) (lf 65427854778423))) (node (node (lf 900812293645844612) (lf 783718697226534928) (lf 900812293645844612) (lf 900812293645844612)) (node (lf 1071952929991475342) (lf 7895990184446622285868) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 761939) (lf 138005219033144) (lf 761939) (lf 761939)) (lf 3326245)) (node (node (lf 1946329093) (lf 6420178592157042720796) (lf 1946329093) (lf 1946329093)) (node (lf 516123) (lf 7896125293534955274286) (lf 516123) (lf 516123)) (node (lf 1990891) (lf 7305793433487435923464) (lf 1990891) (lf 1990891)) (lf 3260771)) (node (node (lf 10478164998020038606868) (lf 963856087936253980) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 40136939708425) (lf 918844281589432392) (lf 40136939708425) (lf 40136939708425)) (node (lf 7315742765) (lf 891795195497594902) (lf 7315742765) (lf 7315742765)) (lf 107212853329948))) (node (node (node (lf 2483101701) (lf 116561319460942) (lf 2483101701) (lf 2483101701)) (node (lf 92919873962120) (lf 7822194198753371848744) (lf 92919873962120) (lf 92919873962120)) (node (lf 64327672045637) (lf 1130537656821645332) (lf 64327672045637) (lf 64327672045637)) (node (lf 1040507) (lf 127557308317784) (lf 1040507) (lf 1040507))) (node (node (lf 42334217707533) (lf 94566456066064) (lf 42334217707533) (lf 42334217707533)) (node (lf 64325255864357) (lf 7896026213243641315372) (lf 64325255864357) (lf 64325255864357)) (node (lf 1728667) (lf 1130531063107223622) (lf 1728667) (lf 1728667)) (lf 3391797)) (node (node (lf 954862087519248530) (lf 756690505747988508) (lf 954862087519248530) (lf 954862087519248530)) (node (lf 4228309023) (lf 95665968119854) (lf 4228309023) (lf 4228309023)) (node (lf 16443580645) (lf 1107960283043397640) (lf 16443580645) (lf 16443580645)) (lf 3228021)) (node (node (lf 303139) (lf 7379454321087469649950) (lf 303139) (lf 303139)) (node (lf 128107132035269) (lf 7896161338824648720460) (lf 128107132035269) (lf 128107132035269)) (node (lf 130307430383788) (lf 891802892078989348) (lf 130307430383788) (lf 130307430383788)) (lf 963857187447791646))) (node (node (node (lf 13221798021) (lf 117656200593475) (lf 13221798021) (lf 13221798021)) (node (lf 8633859947400709554314) (lf 7896017203845363302440) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 48934106587207) (lf 891802896575283236) (lf 48934106587207) (lf 48934106587207)) (lf 3318163)) (node (node (lf 17043571204107) (lf 98962489376784) (lf 17043571204107) (lf 17043571204107)) (node (lf 1499191) (lf 954857685445673004) (lf 1499191) (lf 1499191)) (node (lf 14832738461) (lf 78074452492296) (lf 14832738461) (lf 14832738461)) (lf 3457353)) (node (node (lf 118209782210711) (lf 7379481341585722294300) (lf 118209782210711) (lf 118209782210711)) (node (lf 97926681115943860034904130) (lf 918833288486420532) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (node (lf 7449927751) (lf 114358739468302) (lf 7449927751) (lf 7449927751)) (lf 3539325)) (node (node (lf 99517145063557) (lf 774706005782396958) (lf 99517145063557) (lf 99517145063557)) (node (lf 13758980235) (lf 8456732750) (lf 13758980235) (lf 13758980235)) (node (lf 7449976937) (lf 15570108472) (lf 7449976937) (lf 7449976937)) (lf 92369916493864))) (node (node (node (lf 13355835527) (lf 954848888546885648) (lf 13355835527) (lf 13355835527)) (node (lf 1062944631225090188) (lf 92367298871336) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 1108007568553951382) (lf 16845946950) (lf 1108007568553951382) (lf 1108007568553951382)) (lf 3424537)) (node (node (lf 1224988445433233416) (lf 112158642372624) (lf 1224988445433233416) (lf 1224988445433233416)) (node (lf 135801968418967) (lf 810743598760230958) (lf 135801968418967) (lf 135801968418967)) (node (lf 1585320401457348696) (lf 91268592222216) (lf 1585320401457348696) (lf 1585320401457348696)) (lf 3211609)) (node (node (lf 5973155861) (lf 810733703289798684) (lf 5973155861) (lf 5973155861)) (node (lf 47834057990151) (lf 900819987475267638) (lf 47834057990151) (lf 47834057990151)) (node (lf 13282128667113555558440) (lf 891794095985967124) (lf 13282128667113555558440) (lf 13282128667113555558440)) (lf 107213926793232)) (node (node (lf 88859811120682653817520134) (lf 810734802801426462) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 130306155323533) (lf 1130493675550572552) (lf 130306155323533) (lf 130306155323533)) (node (lf 68727329300533) (lf 16509747288) (lf 68727329300533) (lf 68727329300533)) (lf 95668451147822)))) (node (node (node (node (lf 1204357) (lf 109959619084355) (lf 1204357) (lf 1204357)) (node (lf 57728185999399) (lf 954849990877544478) (lf 57728185999399) (lf 57728185999399)) (node (lf 1728595) (lf 16845488142) (lf 1728595) (lf 1728595)) (node (lf 16577880247) (lf 1098992671441977412) (lf 16577880247) (lf 16577880247))) (node (node (lf 5033287691) (lf 92365419511824) (lf 5033287691) (lf 5033287691)) (node (lf 12282405043) (lf 6715425585324827770924) (lf 12282405043) (lf 12282405043)) (node (lf 1007711) (lf 107758045659163) (lf 1007711) (lf 1007711)) (lf 3326247)) (node (node (lf 5704687637) (lf 7526983236581629083676) (lf 5704687637) (lf 5704687637)) (node (lf 2056371) (lf 954858784151945262) (lf 2056371) (lf 2056371)) (node (lf 8929278100447367282850) (lf 936857583271591944) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 3211625)) (node (node (lf 990878240020267148) (lf 954848889352650780) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 57730333745221) (lf 7896161336625625464904) (lf 57730333745221) (lf 57730333745221)) (node (lf 8389501005) (lf 11006312484) (lf 8389501005) (lf 8389501005)) (lf 85768349966364))) (node (node (node (lf 2483200005) (lf 13087014990) (lf 2483200005) (lf 2483200005)) (node (lf 127554691580040) (lf 774711503340535848) (lf 127554691580040) (lf 127554691580040)) (node (lf 134704470319301) (lf 137998776074262) (lf 134704470319301) (lf 134704470319301)) (lf 14020088513050675347516)) (node (node (lf 112710479093899) (lf 918829986595848208) (lf 112710479093899) (lf 112710479093899)) (node (lf 93091568025198314593337364) (lf 900814489917128748) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 6510321749) (lf 1130538759688732742) (lf 6510321749) (lf 6510321749)) (lf 3277113)) (node (node (lf 2080563219) (lf 6641602571436743295004) (lf 2080563219) (lf 2080563219)) (node (lf 8523341855) (lf 819754094670823476) (lf 8523341855) (lf 8523341855)) (node (lf 15906676933) (lf 129751768203276) (lf 15906676933) (lf 15906676933)) (lf 3252619)) (node (node (lf 1351843) (lf 756691607138664478) (lf 1351843) (lf 1351843)) (node (lf 1044949476249747652) (lf 963882478899740748) (lf 1044949476249747652) (lf 1044949476249747652)) (node (lf 8523735143) (lf 11140792358) (lf 8523735143) (lf 8523735143)) (lf 107212987924510))) (node (node (node (lf 4764803079) (lf 8322285635) (lf 4764803079) (lf 4764803079)) (node (lf 11068316684945203691532) (lf 7379517376979811090472) (lf 11068316684945203691532) (lf 11068316684945203691532)) (node (lf 65426915254295) (lf 1130534359360454692) (lf 65426915254295) (lf 65426915254295)) (lf 3449251)) (node (node (lf 43432789811215) (lf 100062001020944) (lf 43432789811215) (lf 43432789811215)) (node (lf 65424767508519) (lf 963864886579478572) (lf 65424767508519) (lf 65424767508519)) (node (lf 6510338127) (lf 81372987424776) (lf 6510338127) (lf 6510338127)) (lf 3391821)) (node (node (lf 963870386419851410) (lf 7895990175650529263644) (lf 963870386419851410) (lf 963870386419851410)) (node (lf 117111747322053) (lf 98964502855732) (lf 117111747322053) (lf 117111747322053)) (node (lf 16040927463) (lf 936831195797438484) (lf 16040927463) (lf 16040927463)) (lf 3441023)) (node (node (lf 125906229436549) (lf 7527055295275178770462) (lf 125906229436549) (lf 125906229436549)) (node (lf 12249124504285601153092) (lf 116556689277012) (lf 12249124504285601153092) (lf 12249124504285601153092)) (node (lf 7986913395) (lf 13154058308) (lf 7986913395) (lf 7986913395)) (lf 810742501865848876))) (node (node (node (lf 1122313) (lf 85770362912784) (lf 1122313) (lf 1122313)) (node (lf 11142112669538808283150) (lf 954855488301465640) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 53332287348821) (lf 15838576667) (lf 53332287348821) (lf 53332287348821)) (lf 3473693)) (node (node (lf 149534722326536) (lf 8322138128) (lf 149534722326536) (lf 149534722326536)) (node (lf 135252212596886) (lf 819750794927980590) (lf 135252212596886) (lf 135252212596886)) (node (lf 193520556802136) (lf 107761266884616) (lf 193520556802136) (lf 193520556802136)) (lf 3440987)) (node (node (lf 1261056277933637652) (lf 7896026204447548293148) (lf 1261056277933637652) (lf 1261056277933637652)) (node (lf 98531217821732469624815622) (lf 918834387863830582) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 15638241481) (lf 91269531746326) (lf 15638241481) (lf 15638241481)) (lf 116561319460880)) (node (node (lf 127005338443943) (lf 819742001921966110) (lf 127005338443943) (lf 127005338443943)) (node (lf 8707800064226900869260) (lf 1130511267736879112) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 16443662549) (lf 135255768875116) (lf 16443662549) (lf 16443662549)) (lf 900818886352863267)))) (node (node (node (node (lf 1204359) (lf 963882483530252364) (lf 1204359) (lf 1204359)) (node (lf 57727112224777) (lf 86869740879902) (lf 57727112224777) (lf 57727112224777)) (node (lf 16309199059) (lf 1130485979774369812) (lf 16309199059) (lf 16309199059)) (node (lf 135805189939383) (lf 1107993268392230980) (lf 135805189939383) (lf 135805189939383))) (node (node (lf 13624270987) (lf 810742494416699408) (lf 13624270987) (lf 13624270987)) (node (lf 16308953267) (lf 7822230229749414133804) (lf 16308953267) (lf 16308953267)) (node (lf 1810643) (lf 1130534361507938372) (lf 1810643) (lf 1810643)) (lf 3391789)) (node (node (lf 117108525670547) (lf 711654511487467548) (lf 117108525670547) (lf 117108525670547)) (node (lf 137450900242586) (lf 95665967972398) (lf 137450900242586) (lf 137450900242586)) (node (lf 7047258181) (lf 9002902895471056437256) (lf 7047258181) (lf 7047258181)) (lf 3195245)) (node (node (lf 10551960982613777399830) (lf 963856090486456348) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 12101460469257547055112) (lf 963880279742267464) (lf 12101460469257547055112) (lf 12101460469257547055112)) (node (lf 110016824868412175078228012) (lf 11006574628) (lf 110016824868412175078228012) (lf 110016824868412175078228012)) (lf 107212853723164))) (node (node (node (lf 10000343173) (lf 13087260750) (lf 10000343173) (lf 10000343173)) (node (lf 3020251147) (lf 7895990182247599030312) (lf 3020251147) (lf 3020251147)) (node (lf 134704470204565) (lf 1130531059885998102) (lf 134704470204565) (lf 134704470204565)) (lf 14093884496544902529118)) (node (node (lf 112711552835717) (lf 95663954444304) (lf 112711552835717) (lf 112711552835717)) (node (lf 134702322573477) (lf 918828888426643500) (lf 134702322573477) (lf 134702322573477)) (node (lf 6241820749) (lf 138004547862616) (lf 6241820749) (lf 6241820749)) (lf 3350935)) (node (node (lf 3691175943) (lf 774704903049543708) (lf 3691175943) (lf 3691175943)) (node (lf 614467) (lf 7822320306140008218676) (lf 614467) (lf 614467)) (node (lf 15369543845) (lf 90169483231246) (lf 15369543845) (lf 15369543845)) (lf 3187075)) (node (node (lf 1351717) (lf 6715389548831227346974) (lf 1351717) (lf 1351717)) (node (lf 1044949476249747592) (lf 116554675683406) (lf 1044949476249747592) (lf 1044949476249747592)) (node (lf 7449731119) (lf 7305793449980110340134) (lf 7449731119) (lf 7449731119)) (lf 878296496611885096))) (node (node (node (lf 4764917767) (lf 8456732739) (lf 4764917767) (lf 4764917767)) (node (lf 11068532865973856010252) (lf 7822320299542938452008) (lf 11068532865973856010252) (lf 11068532865973856010252)) (node (lf 103367511432038939215151174) (lf 137999849816102) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (lf 3293449)) (node (node (lf 96217938911371) (lf 954873077803057168) (lf 96217938911371) (lf 96217938911371)) (node (lf 65424633258007) (lf 94566456721452) (lf 65424633258007) (lf 65424633258007)) (node (lf 8523604055) (lf 82472499068936) (lf 8523604055) (lf 8523604055)) (lf 3408207)) (node (node (lf 1543675913) (lf 6715425576528734748700) (lf 1543675913) (lf 1543675913)) (node (lf 125908377247941) (lf 963869282746941492) (lf 125908377247941) (lf 125908377247941)) (node (lf 16040911047) (lf 9932570644) (lf 16040911047) (lf 16040911047)) (lf 13086867491)) (node (node (lf 8412526037914533249156) (lf 783713203023888414) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 12249124504285601103884) (lf 8456732768) (lf 12249124504285601103884) (lf 12249124504285601103884)) (node (lf 16577880275) (lf 135253218738246) (lf 16577880275) (lf 16577880275)) (lf 963877534184423468))) (node (node (node (lf 40134926016521) (lf 900806791724777488) (lf 40134926016521) (lf 40134926016521)) (node (lf 11142328850567594819598) (lf 92367299018792) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 6510288983) (lf 16846340214) (lf 6510288983) (lf 6510288983)) (lf 3408159)) (node (node (lf 12013723795) (lf 116556688949264) (lf 12013723795) (lf 12013723795)) (node (lf 3825655849) (lf 819750798014988334) (lf 3825655849) (lf 3825655849)) (node (lf 1925349) (lf 127552476479496) (lf 1925349) (lf 1925349)) (lf 3440993)) (node (node (lf 253979) (lf 900805692616146972) (lf 253979) (lf 253979)) (node (lf 1035945575462789314) (lf 100064014483510) (lf 1035945575462789314) (lf 1035945575462789314)) (node (lf 7449976939) (lf 10067050518) (lf 7449976939) (lf 7449976939)) (lf 13087244304)) (node (node (lf 127005875364007) (lf 900806795214782494) (lf 127005875364007) (lf 127005875364007)) (node (lf 61028197556295) (lf 74775045799944) (lf 61028197556295) (lf 61028197556295)) (node (lf 16443416757) (lf 107758045659192) (lf 16443416757) (lf 16443416757)) (lf 107214464090164)))) (node (node (node (node (lf 1597579) (lf 112158642372643) (lf 1597579) (lf 1597579)) (node (lf 92919941079177) (lf 6715389554328785485864) (lf 92919941079177) (lf 92919941079177)) (node (lf 1744981) (lf 1130511268542185492) (lf 1744981) (lf 1744981)) (node (lf 2007273) (lf 1107999870830952518) (lf 2007273) (lf 2007273))) (node (node (lf 15944059559941) (lf 954857684640038928) (lf 15944059559941) (lf 15944059559941)) (node (lf 31339638579237) (lf 810742499382820908) (lf 31339638579237) (lf 31339638579237)) (node (lf 1827019) (lf 138002669551686) (lf 1827019) (lf 1827019)) (lf 3359023)) (node (node (lf 117110136348821) (lf 6715371533333206204444) (lf 117110136348821) (lf 117110136348821)) (node (lf 4094009373) (lf 963865984212058158) (lf 4094009373) (lf 4094009373)) (node (lf 7852564549) (lf 1044909887320686600) (lf 7852564549) (lf 7852564549)) (lf 3457393)) (node (node (lf 14966579343) (lf 85770363699228) (lf 14966579343) (lf 14966579343)) (node (lf 110514274869385) (lf 109959619510344) (lf 110514274869385) (lf 110514274869385)) (node (lf 130307833233580) (lf 135250937036836) (lf 130307833233580) (lf 130307833233580)) (lf 900806791725080606))) (node (node (node (lf 11074117765) (lf 116556688949315) (lf 11074117765) (lf 11074117765)) (node (lf 11611234443) (lf 6715425583125804515368) (lf 11611234443) (lf 11611234443)) (node (lf 1098995421161226388) (lf 1130494776941264932) (lf 1098995421161226388) (lf 1098995421161226388)) (lf 3162371)) (node (node (lf 918828891447050372) (lf 900818886352863248) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 134152566751396) (lf 94564443078700) (lf 134152566751396) (lf 134152566751396)) (node (lf 6241755165) (lf 1130537662458789992) (lf 6241755165) (lf 6241755165)) (lf 3293509)) (node (node (lf 118208171532435) (lf 774704906136551452) (lf 118208171532435) (lf 118208171532435)) (node (lf 1663171) (lf 900818889976905780) (lf 1663171) (lf 1663171)) (node (lf 7986815079) (lf 127552879132686) (lf 7986815079) (lf 7986815079)) (lf 3416479)) (node (node (lf 88255274414891845003001860) (lf 7822194193255813709854) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 5167996939) (lf 117656066375758) (lf 5167996939) (lf 5167996939)) (node (lf 131407344877742) (lf 13153894456) (lf 131407344877742) (lf 131407344877742)) (lf 954870334661230632))) (node (node (node (lf 11208302727) (lf 783712100156669968) (lf 11208302727) (lf 11208302727)) (node (lf 130303739076749) (lf 900812292907139112) (lf 130303739076749) (lf 130303739076749)) (node (lf 135804116164759) (lf 1130537658029604902) (lf 135804116164759) (lf 135804116164759)) (lf 3457297)) (node (node (lf 95667109314694) (lf 109959619084304) (lf 95667109314694) (lf 95667109314694)) (node (lf 93696104703966975552176150) (lf 810743595673223214) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 8523603999) (lf 9076473698983914684424) (lf 8523603999) (lf 8523603999)) (lf 3424597)) (node (node (lf 5972877321) (lf 7822230220953321111580) (lf 5972877321) (lf 5972877321)) (node (lf 8412670170696942895236) (lf 98964503003188) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 15503777959) (lf 114359141859348) (lf 15503777959) (lf 15503777959)) (lf 107212852920336)) (node (node (lf 30239724199943) (lf 7527082316872943042590) (lf 30239724199943) (lf 30239724199943)) (node (lf 121510062301381) (lf 1130480481410842632) (lf 121510062301381) (lf 121510062301381)) (node (lf 2007157) (lf 15973613678) (lf 2007157) (lf 2007157)) (lf 107213927219244))) (node (node (node (lf 110512261111941) (lf 86867861291024) (lf 110512261111941) (lf 110512261111941)) (node (lf 96218677297294) (lf 6715398563727063498796) (lf 96218677297294) (lf 96218677297294)) (node (lf 5973385289) (lf 138004279394360) (lf 5973385289) (lf 5973385289)) (lf 3178789)) (node (node (lf 1220629) (lf 8322285584) (lf 1220629) (lf 1220629)) (node (lf 499755) (lf 900815589428756526) (lf 499755) (lf 499755)) (node (lf 1925351) (lf 891787497708126216) (lf 1925351) (lf 1925351)) (lf 3539297)) (node (node (lf 1269899) (lf 7896125283639350624284) (lf 1269899) (lf 1269899)) (node (lf 1035945575395639430) (lf 963870384271835190) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 16040943819) (lf 135249997512726) (lf 16040943819) (lf 16040943819)) (lf 878297595318222876)) (node (node (lf 8486285992611741450374) (lf 918821193724297246) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 12322848423038629232654) (lf 1130534357481406472) (lf 12322848423038629232654) (lf 12322848423038629232654)) (node (lf 69826975260759) (lf 936857587298123844) (lf 69826975260759) (lf 69826975260759)) (lf 900827140072210486))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 963880284506996808) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 22542605918217) (lf 86869874950174) (lf 22542605918217) (lf 22542605918217)) (node (lf 1712332) (lf 85221547114508) (lf 1712332) (lf 1712332)) (node (lf 13798732086116386390102) (lf 9076689904751377694788) (lf 13798732086116386390102) (lf 13798732086116386390102))) (node (node (lf 109962438189190) (lf 810740295393411088) (lf 109962438189190) (lf 109962438189190)) (node (lf 1466419) (lf 783720899605282860) (lf 1466419) (lf 1466419)) (node (lf 761931) (lf 891820488761327684) (lf 761931) (lf 761931)) (lf 3162407)) (node (node (lf 3557007381) (lf 6641539521041959993372) (lf 3557007381) (lf 3557007381)) (node (lf 1007679) (lf 918829987938271278) (lf 1007679) (lf 1007679)) (node (lf 1925315) (lf 936856483759947784) (lf 1925315) (lf 1925315)) (lf 3309923)) (node (node (lf 10478164998020038606860) (lf 85768350056476) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 57730333745223) (lf 109957605867592) (lf 57730333745223) (lf 57730333745223)) (node (lf 68726792478765) (lf 114359276339222) (lf 68726792478765) (lf 68726792478765)) (lf 954848888547205148))) (node (node (node (lf 4630585349) (lf 117653516173379) (lf 4630585349) (lf 4630585349)) (node (lf 127554691580068) (lf 7895981175048344272936) (lf 127554691580068) (lf 127554691580068)) (node (lf 64327135043605) (lf 1130538756333289492) (lf 64327135043605) (lf 64327135043605)) (node (lf 2056435) (lf 130855843250264) (lf 2056435) (lf 2056435))) (node (node (lf 42334217805837) (lf 810743593928343568) (lf 42334217805837) (lf 42334217805837)) (node (lf 64325255864341) (lf 819749696624312364) (lf 64325255864341) (lf 64325255864341)) (node (lf 2056395) (lf 1130533262130511942) (lf 2056395) (lf 2056395)) (lf 3424565)) (node (node (lf 954862087049461892) (lf 756690507627036700) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 8523341879) (lf 95665968349230) (lf 8523341879) (lf 8523341879)) (node (lf 15638241477) (lf 9395699724) (lf 15638241477) (lf 15638241477)) (lf 3277173)) (node (node (lf 319523) (lf 7527028273677414498334) (lf 319523) (lf 319523)) (node (lf 114912455598217) (lf 954875277631717452) (lf 114912455598217) (lf 114912455598217)) (node (lf 1957999) (lf 11140530214) (lf 1957999) (lf 1957999)) (lf 86867861594142))) (node (node (node (lf 1105927) (lf 117660831432790) (lf 1105927) (lf 1105927)) (node (lf 1417261) (lf 810740298346299432) (lf 1417261) (lf 1417261)) (node (lf 52232775721031) (lf 1130512369127571492) (lf 52232775721031) (lf 52232775721031)) (lf 3326211)) (node (node (lf 43431850270731) (lf 98964368424976) (lf 43431850270731) (lf 43431850270731)) (node (lf 65424767508531) (lf 954857687324721196) (lf 65424767508531) (lf 65424767508531)) (node (lf 121510263619740) (lf 936826796945555464) (lf 121510263619740) (lf 121510263619740)) (lf 3244363)) (node (node (lf 118209782145159) (lf 7527055294175667142684) (lf 118209782145159) (lf 118209782145159)) (node (lf 97926090784102505085681668) (lf 954862082686828596) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 7986798663) (lf 1071971070053826574) (lf 7986798663) (lf 7986798663)) (lf 3359103)) (node (node (lf 125906229469349) (lf 6641611579735509680158) (lf 125906229469349) (lf 125906229469349)) (node (lf 1053954476615417994) (lf 963886876812034132) (lf 1053954476615417994) (lf 1053954476615417994)) (node (lf 24696963180) (lf 15838576696) (lf 24696963180) (lf 24696963180)) (lf 107213659013160))) (node (node (node (lf 11208417415) (lf 963856087935844368) (lf 11208417415) (lf 11208417415)) (node (lf 129753983254668) (lf 92367433089064) (lf 129753983254668) (lf 129753983254668)) (node (lf 1108003719927611542) (lf 2056400) (lf 1108003719927611542) (lf 1108003719927611542)) (lf 3375389)) (node (node (lf 1224988445433233416) (lf 116553870327824) (lf 1224988445433233416) (lf 1224988445433233416)) (node (lf 135801968320663) (lf 810743598894448686) (lf 135801968320663) (lf 135801968320663)) (node (lf 1585320401457348696) (lf 747672308692598792) (lf 1585320401457348696) (lf 1585320401457348696)) (lf 3277145)) (node (node (lf 5973155849) (lf 7379517370382741323804) (lf 5973155849) (lf 5973155849)) (node (lf 56630151012359) (lf 900819989354315830) (lf 56630151012359) (lf 56630151012359)) (node (lf 15638257865) (lf 114359142121492) (lf 15638257865) (lf 15638257865)) (lf 107214061027344)) (node (node (lf 88859811120685952352403462) (lf 7379517371482252951582) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 130305886822541) (lf 1130494775062216712) (lf 130305886822541) (lf 130305886822541)) (node (lf 68727329169461) (lf 129757942218856) (lf 68727329169461) (lf 68727329169461)) (lf 107214061436974)))) (node (node (node (node (lf 1335429) (lf 109964250038344) (lf 1335429) (lf 1335429)) (node (lf 57727112241161) (lf 963857188119035934) (lf 57727112241161) (lf 57727112241161)) (node (lf 5839167571) (lf 1130511268139532302) (lf 5839167571) (lf 5839167571)) (node (lf 16577781975) (lf 1107999870696734788) (lf 16577781975) (lf 16577781975))) (node (node (lf 9597722763) (lf 92367298560016) (lf 9597722763) (lf 9597722763)) (node (lf 12148170899) (lf 7379508371979579588652) (lf 12148170899) (lf 12148170899)) (node (lf 778267) (lf 107762542116932) (lf 778267) (lf 778267)) (lf 3457321)) (node (node (lf 29139004465157) (lf 7822131141761518780444) (lf 29139004465157) (lf 29139004465157)) (node (lf 1400987) (lf 963865983540903982) (lf 1400987) (lf 1400987)) (node (lf 1876069) (lf 891787498916200456) (lf 1876069) (lf 1876069)) (lf 3260777)) (node (node (lf 1302559) (lf 954848891231698972) (lf 1302559) (lf 1302559)) (node (lf 48933166948361) (lf 954873078608461896) (lf 48933166948361) (lf 48933166948361)) (node (lf 8389500973) (lf 107763145932836) (lf 8389500973) (lf 8389500973)) (lf 107212853477404))) (node (node (node (lf 4630683653) (lf 8322138179) (lf 4630683653) (lf 4630683653)) (node (lf 127554691563656) (lf 6641611585233067819048) (lf 127554691563656) (lf 127554691563656)) (node (lf 117112149942421) (lf 1130511268676403222) (lf 117112149942421) (lf 117112149942421)) (lf 14020088513050675216444)) (node (node (lf 112711552835723) (lf 95662746484752) (lf 112711552835723) (lf 112711552835723)) (node (lf 93091568025196665124454420) (lf 900814491930394668) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 6510321741) (lf 16846028888) (lf 6510321741) (lf 6510321741)) (lf 3359035)) (node (node (lf 2080563207) (lf 6715389547731715719196) (lf 2080563207) (lf 2080563207)) (node (lf 1597507) (lf 819754096549871668) (lf 1597507) (lf 1597507)) (node (lf 15906676901) (lf 130851279847436) (lf 15906676901) (lf 15906676901)) (lf 3277175)) (node (node (lf 1368227) (lf 756691607272882206) (lf 1368227) (lf 1368227)) (node (lf 936859236700815496) (lf 112158508318796) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 7449927759) (lf 127554489745446) (lf 7449927759) (lf 7449927759)) (lf 86869874860062))) (node (node (node (lf 2617368583) (lf 13087244384) (lf 2617368583) (lf 2617368583)) (node (lf 11068532865973856059428) (lf 819747497601056808) (lf 11068532865973856059428) (lf 11068532865973856059428)) (node (lf 65426781003847) (lf 1130537657895387172) (lf 65426781003847) (lf 65426781003847)) (lf 3482023)) (node (node (lf 43433863553039) (lf 100063880069136) (lf 43433863553039) (lf 43433863553039)) (node (lf 65424767508503) (lf 963864886713696300) (lf 65424767508503) (lf 65424767508503)) (node (lf 8523620447) (lf 666607515399782408) (lf 8523620447) (lf 8523620447)) (lf 3457357)) (node (node (lf 963870385950048390) (lf 783712103512260636) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 112713432342661) (lf 954862083492184116) (lf 112713432342661) (lf 112713432342661)) (node (lf 15638257863) (lf 675621313871790100) (lf 15638257863) (lf 15638257863)) (lf 3473791)) (node (node (lf 6641602578041397330052) (lf 783713201815928862) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 12249052438445024641036) (lf 117656066457686) (lf 12249052438445024641036) (lf 12249052438445024641036)) (node (lf 7852679251) (lf 130855037943876) (lf 7852679251) (lf 7852679251)) (lf 900827139401121836))) (node (node (node (lf 1140924423) (lf 774706000279355408) (lf 1140924423) (lf 1140924423)) (node (lf 11142328850567594852390) (lf 954855488435683368) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 48934106603593) (lf 16846258284) (lf 48934106603593) (lf 48934106603593)) (lf 3490077)) (node (node (lf 10134659219) (lf 8456355856) (lf 10134659219) (lf 10134659219)) (node (lf 135252212498582) (lf 7822239238048180518958) (lf 135252212498582) (lf 135252212498582)) (node (lf 942181) (lf 108860778528776) (lf 942181) (lf 942181)) (lf 3318163)) (node (node (lf 1261056277933637640) (lf 819740900531290140) (lf 1261056277933637640) (lf 1261056277933637640)) (node (lf 127008023060679) (lf 918834387998048310) (lf 127008023060679) (lf 127008023060679)) (node (lf 15638241449) (lf 10066788374) (lf 15638241449) (lf 15638241449)) (lf 6442999824)) (node (node (lf 100616656707719) (lf 819742002056183838) (lf 100616656707719) (lf 100616656707719)) (node (lf 8707854109071898132620) (lf 1130512367248523272) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 16443662517) (lf 135255903092846) (lf 16443662517) (lf 16443662517)) (lf 954870335466537012)))) (node (node (node (node (lf 1335431) (lf 112161125564492) (lf 1335431) (lf 1335431)) (node (lf 57728185999369) (lf 86869875097630) (lf 57728185999369) (lf 57728185999369)) (node (lf 14295916691) (lf 1130493676355878932) (lf 14295916691) (lf 14295916691)) (node (lf 1112522164304265398) (lf 114362497564742) (lf 1112522164304265398) (lf 1112522164304265398))) (node (node (lf 7453250302387237781643) (lf 819749693805658128) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 16308920467) (lf 7896017206044386557996) (lf 16308920467) (lf 16308920467)) (node (lf 1810635) (lf 1130537660042870852) (lf 1810635) (lf 1810635)) (lf 3457325)) (node (node (lf 117110136283283) (lf 6346436651858344083484) (lf 117110136283283) (lf 117110136283283)) (node (lf 4094074925) (lf 954858784957300782) (lf 4094074925) (lf 4094074925)) (node (lf 7047258149) (lf 114358336815112) (lf 7047258149) (lf 7047258149)) (lf 3285391)) (node (node (lf 10551960982613777399822) (lf 963856090620674076) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 12101532535098123517960) (lf 963880279876485192) (lf 12101532535098123517960) (lf 12101532535098123517960)) (node (lf 130307900154029) (lf 127554355527716) (lf 130307900154029) (lf 130307900154029)) (lf 756694358199435294))) (node (node (node (lf 11074084997) (lf 963886881576763476) (lf 11074084997) (lf 11074084997)) (node (lf 7181033515) (lf 783718700582027304) (lf 7181033515) (lf 7181033515)) (node (lf 1098999269653364932) (lf 1130533258909286422) (lf 1098999269653364932) (lf 1098999269653364932)) (lf 14093884496544902529086)) (node (node (lf 112711552966797) (lf 95665833492496) (lf 112711552966797) (lf 112711552966797)) (node (lf 134702322573461) (lf 918828890305691692) (lf 134702322573461) (lf 134702322573461)) (node (lf 8389369941) (lf 138004682096728) (lf 8389369941) (lf 8389369941)) (lf 3547567)) (node (node (lf 5838921751) (lf 7822194192156302082076) (lf 5838921751) (lf 5838921751)) (node (lf 680003) (lf 7896107282434980642868) (lf 680003) (lf 680003)) (node (lf 9003074085041038983332) (lf 9529917454) (lf 9003074085041038983332) (lf 9003074085041038983332)) (lf 3219847)) (node (node (lf 29140078370853) (lf 7379472335485979164702) (lf 29140078370853) (lf 29140078370853)) (node (lf 1044949476249731208) (lf 116556554731598) (lf 1044949476249731208) (lf 1044949476249731208)) (node (lf 69826438324303) (lf 936856485773213734) (lf 69826438324303) (lf 69826438324303)) (lf 783718705078321192))) (node (node (node (lf 4765048839) (lf 13087260796) (lf 4765048839) (lf 4765048839)) (node (lf 95119232770189) (lf 7896107275837910876200) (lf 95119232770189) (lf 95119232770189)) (node (lf 103366625961301253300994070) (lf 1130511269750145062) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (lf 3244301)) (node (node (lf 96217938911367) (lf 963880277192015888) (lf 96217938911367) (lf 96217938911367)) (node (lf 65424633159703) (lf 6715425586424339398702) (lf 65424633159703) (lf 65424633159703)) (node (lf 6376054815) (lf 675614714654539784) (lf 6376054815) (lf 6376054815)) (lf 3457359)) (node (node (lf 3825393685) (lf 7379508363183486566428) (lf 3825393685) (lf 3825393685)) (node (lf 117111747289221) (lf 963869284625989684) (lf 117111747289221) (lf 117111747289221)) (node (lf 16040911015) (lf 13959856148) (lf 16040911015) (lf 16040911015)) (lf 116561319460899)) (node (node (lf 8412526040113556504708) (lf 783713204902936606) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 114912724082885) (lf 137998641618964) (lf 114912724082885) (lf 114912724082885)) (node (lf 16577880243) (lf 1704024) (lf 16577880243) (lf 16577880243)) (lf 94564442800163))) (node (node (node (lf 4899282953) (lf 918821190502694928) (lf 4899282953) (lf 4899282953)) (node (lf 96218744414351) (lf 92367433236520) (lf 96218744414351) (lf 96218744414351)) (node (lf 5973401673) (lf 138001863180344) (lf 5973401673) (lf 5973401673)) (lf 3440927)) (node (node (lf 14161207443) (lf 117654187327504) (lf 14161207443) (lf 14161207443)) (node (lf 3825639465) (lf 819750798149206062) (lf 3825639465) (lf 3825639465)) (node (lf 1990885) (lf 129751499767816) (lf 1990885) (lf 1990885)) (lf 3473761)) (node (node (lf 1286299) (lf 900805693824106524) (lf 1286299) (lf 1286299)) (node (lf 963880284776317062) (lf 954863183003811894) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 16040960235) (lf 127553416003606) (lf 16040960235) (lf 16040960235)) (lf 711654507528044572)) (node (node (lf 127005338427527) (lf 900806795349000222) (lf 127005338427527) (lf 127005338427527)) (node (lf 43435743043599) (lf 137997836812296) (lf 43435743043599) (lf 43435743043599)) (node (lf 134705544077493) (lf 114362497417272) (lf 134705544077493) (lf 134705544077493)) (lf 98966986260532)))) (node (node (node (node (lf 1597587) (lf 112158642372675) (lf 1597587) (lf 1597587)) (node (lf 128104447402149) (lf 7379472340983537303592) (lf 128104447402149) (lf 128104447402149)) (node (lf 64327135158341) (lf 1130512368053829652) (lf 64327135158341) (lf 64327135158341)) (node (lf 16510779624) (lf 1044943972181147718) (lf 16510779624) (lf 16510779624))) (node (node (lf 24740152582149) (lf 963864884028997648) (lf 24740152582149) (lf 24740152582149)) (node (lf 64324987412517) (lf 7527091331768779194412) (lf 64324987412517) (lf 64324987412517)) (node (lf 2056415) (lf 108857557303323) (lf 2056415) (lf 2056415)) (lf 3457327)) (node (node (lf 117110136283269) (lf 7379454319987958022172) (lf 117110136283269) (lf 117110136283269)) (node (lf 8389107757) (lf 963865986091106350) (lf 8389107757) (lf 8389107757)) (node (lf 7852564517) (lf 1062924286098604040) (lf 7852564517) (lf 7852564517)) (lf 3482023)) (node (node (lf 999886538786652302) (lf 6346436652957855711262) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 128107132035271) (lf 112156629123148) (lf 128107132035271) (lf 128107132035271)) (node (lf 1067481769849749676) (lf 90165859516452) (lf 1067481769849749676) (lf 1067481769849749676)) (lf 107212987547678))) (node (node (node (lf 13221601413) (lf 116561319805012) (lf 13221601413) (lf 13221601413)) (node (lf 15772000427) (lf 7379508369780556333096) (lf 15772000427) (lf 15772000427)) (node (lf 9003002017000365523092) (lf 16845668388) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 3187075)) (node (node (lf 918828892453707914) (lf 98961281417232) (lf 918828892453707914) (lf 918828892453707914)) (node (lf 134152566751380) (lf 94566322126892) (lf 134152566751380) (lf 134152566751380)) (node (lf 8389369885) (lf 1130537662727225452) (lf 8389369885) (lf 8389369885)) (lf 3342661)) (node (node (lf 118209782145171) (lf 774704906270769180) (lf 118209782145171) (lf 118209782145171)) (node (lf 1728707) (lf 7896125296833490157620) (lf 1728707) (lf 1728707)) (node (lf 7047274567) (lf 130851414065166) (lf 7047274567) (lf 7047274567)) (lf 3441021)) (node (node (lf 99517413531813) (lf 7895981169550786134046) (lf 99517413531813) (lf 99517413531813)) (node (lf 7181295691) (lf 117656200593486) (lf 7181295691) (lf 7181295691)) (node (lf 16040935598) (lf 13288128568) (lf 16040935598) (lf 16040935598)) (lf 963877533915988008))) (node (node (node (lf 13355786375) (lf 810733698323546128) (lf 13355786375) (lf 13355786375)) (node (lf 95119165653132) (lf 918826689403387944) (lf 95119165653132) (lf 95119165653132)) (node (lf 135804116066455) (lf 1130538757541249062) (lf 135804116066455) (lf 135804116066455)) (lf 3522833)) (node (node (lf 95668115988618) (lf 112155421147152) (lf 95668115988618) (lf 95668115988618)) (node (lf 93696104730989123407757334) (lf 7822230230848925761582) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 14967038111) (lf 90169080578056) (lf 14967038111) (lf 14967038111)) (lf 3359063)) (node (node (lf 5973155863) (lf 7896017197248293535772) (lf 5973155863) (lf 5973155863)) (node (lf 8412670172895966150788) (lf 98964503232564) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 9076870068535266164902) (lf 81369766494228) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 86865915133968)) (node (node (lf 56628540203047) (lf 7896017198347805163550) (lf 56628540203047) (lf 56628540203047)) (node (lf 130306155323589) (lf 1130481580922486792) (lf 130306155323589) (lf 130306155323589)) (node (lf 68727329415221) (lf 15570108504) (lf 68727329415221) (lf 68727329415221)) (lf 107213927448620))) (node (node (node (lf 92368171745412) (lf 86869740339216) (lf 92368171745412) (lf 92368171745412)) (node (lf 130853629149350) (lf 7527055302971760164908) (lf 130853629149350) (lf 130853629149350)) (node (lf 6510288969) (lf 138004547862584) (lf 6510288969) (lf 6510288969)) (lf 3195173)) (node (node (lf 1946329107) (lf 8456503312) (lf 1946329107) (lf 1946329107)) (node (lf 499739) (lf 900815591307804718) (lf 499739) (lf 499739)) (node (lf 1990887) (lf 114358336552968) (lf 1990887) (lf 1990887)) (lf 3162467)) (node (node (lf 1286173) (lf 918820092333621276) (lf 1286173) (lf 1286173)) (node (lf 1646665) (lf 100063880413238) (lf 1646665) (lf 1646665)) (node (lf 9224444023324234301610) (lf 114359276077078) (lf 9224444023324234301610) (lf 9224444023324234301610)) (lf 819740898585133084)) (node (node (lf 8486322021408760414342) (lf 918821193858514974) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 12322920488879339945998) (lf 1130537656016338952) (lf 12322920488879339945998) (lf 12322920488879339945998)) (node (lf 65428660084791) (lf 891820484265033796) (lf 65428660084791) (lf 65428660084791)) (lf 100062001020963))))))
set_option maxRecDepth 524288 in
private def p26208 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x82c02585490e013b762678edc8e6f15342b947158e6e1c527b7c51d084e17aa7b6c03501093dae0cd814a8d5f1d2435783089ed315bc2864f678a8a0fe41b54f65806a02027b1c57101013a360d78e8c8e033c042e686090e021a32220c61305dd10f621e849508813d86309846686bb0ce41ae4f5f806a01fa7aec4a1093a11827adc03300fd3d6601980809eaf0b2c0f24f55867200fc7aa4f01834e3c027aac3e706b53d4e0ce80da9ea301347a247018d6a1cc235ec7370e0213c20ffc1af03fd191632286bc9e9f069c0258f018a923c027a6c331004e0d2a7a5c24306293d260d3854b03c93d0e3618f4303c53d1e0c4803b01813d16199854708920db27a1c6ef0d153d0628885649e7f154c30b85050b853cf62b286c10e1511a6198851d08420d2a233c467093611a2751c06b1d453cee20984648ba31744298850c9e73108c1a5468786721a1a79bc03b03123c1a796c2d71e593cd62a3845306d9195637786549e67016c0424ee9834a3ba2796c1a71e593cc6006800902913cbe004814a9e5b150402981e486eb0cec1ba437980ca0de2795c1c5023e0b0a746c06b1d19181e26f846482a313c430387010e6e1caa0a6c151002a0532794c1ad007a073a793c0cd019e26822d2c0ef024116862d284f50b413c9631184bb014a3b842c982531e471d0434bc71f0d2d1a6e35b869a9e4314fc2b24f1f8a6a075a78ec2e7044d10be21784a89e3716c43374f19811e02e278bc0ef0295351e06785b51a8d391613986251c8906ee052897e80530694014824b03753c5607781269e27047415f4dd99bb637742e28dd89e2306bc100c55b04013c3e06e823d011e09923a9c7530d670c2435b86b29e1b0b6c785c74d0d571ccc3554f0984c2099c11e80ba9e0f023c05d417d82fa05dc05d4415882a176a782c08f01b53c0e0d8823d00413c0616681e49dff005c286436b86660daa77ec33300ae0db277dc6810e4f1c5c3934ef9851a0c5277bc04302453bd60d785570a193ad600a8eb49de708ec13e4c2599060a8c61246dd8e661b7271ec6231c79175628686270baa12a239dc73b0c97192c37984e69de312c4315434986620d22360c7350d813bbe0d281ba8c5b188c3164eed80b60202775c623063618b2774c2a30a2e00b40de4ee78a2a0e342b240c181de048a05fc0bf00160302772c175064a04c40ca4ee382ea0ca406881969dc30c7c2c9863087ab08ec14043d187a2121c1ea4edf895a11e427141298976163471e412588b2193433b4089824a00340944087811200240434edd89d218ec76dce330de13b6637a86658e66199276bc529043e15ca218c517037510b621684310951024e049827701b113be30484ef0ac93b560cd814b1d6b006c06d40038006000475a4ed3852a0c52768c5f50c3d3b3e14682ea9d97066c76580d89d9b010c0934ecb8036052a0c6c17703193b26077814e8d5b1c5c3564ec7867206b402280209d8b104c25447299d861592322c6450e513b0e33f870c9d8314d4022835a9d7f066c0a48ebd8036036233fc7370cfd3aee0cd80de9d730e7c75bc54f1d65390e07883148d0b066c72146498c921a1204bc17d012d3ad628a85651d020d2a373c7170dcd1b8e04a80da8ce71b8c3394def8a7614f46f7437786760dda759c33b06f13ac62aa855d04fd3a8e19d8ea29d5f0ad429985d30bf13ab60e080209d5712fc2598ad09d373a6c3394ea98b4e0a021fec3fd1d4f193c33c46538ca619ca315c6230c55390e06d801b02911b5e72186d69d4b15dc2dd4ea38aba0de2750c1af04013a7e07a81489d3b03bc0a446d38da63a6e3a486f09d33046c08a80209d2f130421c4e878916121c18382fb1d0d3a5674284e886fb0cec2ae837c9d2706bc2ae82009d23169c2e346578e5a195a747c7490da51aee39b86ba9d1b15740ff46df8e921b7a745c6690de5193e32786d68d2b1cf434a46538ca63a2637884e89d0f13a43188e859c761bca371c7490e711b8637d86e28c9b193437046838d7a1bbc3414e838ae20eda372c6bb0e6e1b92740c6bb0e6e1c3273fc5770b39399e73385c69cfb1a9c399873e9cf7154c2dd4e79855a1d1e3a387490d4539de11d827e9ceb08ec2cc81c304c139ce27f85050b7539c627984f50b7539be2fd8e5e9cdb19443a14e6b8132160472c4e698b92399e3a387490e31279e19689e69ccb047c1ab84409cc739342c787410b8e1c76327871c9c9b0c747264e619c661ce272fc62509b216c431a4e5d85e20c2c1424e5b836206cc18a4e598476098a37fc6230dfd395e327865d01d119a639e86689cab06fc12f46a58e7a1a92729c33d067e12a2728c40f08b1393e2c782529c9b12fc2c786309c970a34724c23b0629391e0b984bf030919be311831f0b1e171c38c871b0ca6192c369873b0c62120c33746ff897e18ba343c53106b9170639a86868b7f16fc27e85c081c3033471b40df81be004c070463f8c7e1bfc2784e459c8218ea721c71f0e9d39063a7869f8e3e1a7a34ec7490d3938fe209843a9c7b171c318871b1c771cf439d4e378c4a38da71cc7490ce538de26d81750b620cb431d81971c6b1d4433dc6fb0cf538ce3a487469c630264131466f890e0ffa328c6510cdd38be0b980a1030e38b60748e2b8cd21cf432d4e29899a13a2276c3c307d113ae276848309d5) (q (ReplayFast.packedGroup 6 0x9ce350827283a314bc0e846a18cf61a8281ac1e904fd40ce1198252a06338cc805502f89761bb2816c3bb07a540ae2d884d91ccd40a636e842aa04f04ac22c502583e60ba2805c4d92015408e18d85e70c5d1b8637084589feb399c2e3848b1fea1c6a810c1bf051e0aea80fc4db065a402a80ec5b30c75406e0df8224a0330a3415f50178c9e0ffa80ac49d07dd404e296835c8d6b07bc17443cd8d6a0f32808c2db1e173c2c31c4e7d863639f4317500f8aae07ea806ce330c75402e2d8863aa013097c803c52f03a9401619084bf0b0218c2801c1bf0579400620984629fff3bac39f86a7055d3ff62ee82be9ff70eec1ff4ff980c600827fbc5b31ccf399c31d4ff58d9a0f4a7f9c32d0c7238d40cb4ff18b7218ea7f7c107030939f673e82ac9fdb18ec36b83fe9fd70c2c1304fe98c0618e21e7cfe9079d198e33181689fd31b3c33646e18dc21d427c4c5591f111ad635a87429fcf14cc0e84fe58e821b3c1e946638cd2198a7f1c25f1fc308fc2cd4fcf80823f3a7efc5050b353f7602081ce9fb704ac2fd82ec9fb307a413e4fd78a5207427eac1d1039e13cc00481fc9fa7197433c437b87460dea7e8c0311f761a0c23440f381e600820f1c54b03c53af6078829882a7066c0308ebd02a53dae0308f6a9f9f03cc0904fcd80ca3e0a389c4270e253f2e2a08ee69f8714d47e14fc9843e07527e3c3150ba7174c14c4f998a6a01147cc4fc5808214cc15c81d480f314d4022835e8047008c02480789f8701141ae43d787ae12a2343c0430d0d1bee01f86fa9f37087c7cd4fb18a4e3ec27e0c1891e313eee1528fba9f7f01a475b4fbd8a420d227dac54f1f693eee28f81bc9f730f0c2bf4fb780ca3ada7dac39f06f13ece2a785729f630e6c1ad4faf8aba07f27abcf570101124636e84909d8700c41c181bd1d863c827d6c28d05d93eae24984649f5313cc7594fa7806e02127d2c4f303a5192601885211f4a0a8c35f864903793e96211834a9f4700dc7bf4fa18e223c827cfc03701013e762908eef0d060d2a7cdc5510a523e660ff81fd03aa392c0e94f978a6a07527cac53503a53e4e01b81ce8e533ba428b87289f1f00dc03f43f38a82083c0f143ed87da125c1f94f878aae3a82219c05508653df602e8f5e9e87139c79ec6910de53cd62ad81fc9e4b0a5420a4ee184861432765c4fd0b353afe2fa84369ccb0d340914e6380b63c5a029c0531e85393e29f836b0a2a3cf2726c5130ac91c4e28e834a8cb319643894e2f8442021a623c0390a4e0d6a622c28f01f51cbe3978d8c86b30d6c1ac853108751a1e21a86868e93017c1bb437b80be0dea39ec3c5012d1cd66228c4709511cce3a587319c761ada397cd97041a36221bdc54f06f504a631181288e5b188c731471f863a38ba38bc03b1f0d15162a287308e130c7c792470780c23afa382c0611d951a1603086848e070c7c72746fb86723e3a37cc0671ef9152616685488ba30ce42e846ef86663cd2218c1a508611bb63118ee08dd71304732418582e606120c8c1750321065e0ba81968c67188c31941b9834a06e20dec1a50379061e0b98186830305cc0c0418382e6060a1a2c33106890d1e1988346833305d40cc419582ea06520c9c1750325079e0d381e686db0ccc1b641e3834e078a0f0c1a703c118de31286368c73189431c46358c4a18d235bc6231c9918be311862e8c63188c318463b8c4a18ea338c6b70ce1197e35b865e8da31bec37c46b58df61b42323c6b50c8d196635a86588c831bbc32046438dde190a361c6ef0d851b3e38f86ce8d8b1c7c362468f8e3e1a3a32ec71f0cb91a9e39986a68d231cf434843098e7a0c22366c73d0d991ac63a486b08d531d2435444118e2e1042374c7170e5d0f0639683c084731cb411c463d8e6a18f2278c70909e11b6638384f08d931c1427846c78e0613c2248c6ed09211ac637484908d231bac24844118db210421e0c6c70781190636483c086131ac418442398d2208e2003c641000d18f631e80068c87190c00346478c8e001a7c8c5050b393d9e0288f669ea3016c7ad4f4980ae3d2278fc3891ea10de619d83788a3706b478f44158c4e1052014c51b00513b8e26d8ee29dd3084c7744ed78aa23b5a049c063012503ee0bd80fa8bb7189c2ed4245836209120fec1af03f907ee0d781fa878f0cf41e341d7835a075a0eac1ad03a907460d681d083a706b40e941f9835e07e21acc33906b10d7e19c835e8aff18a42bf437b86760dea14cc1b30531073e0d681ce833f05e40cf46ff86421bfa1adc33906b53dc62ac8f709d2701ac7494ec186723b027c7c3e106b53e3618582ea9f1707a406f43698a7e0ccc79e83689e730e3479c4f8980be3aca7c3c1890242006c05c4f8580be3e0e2aa8eb29f0315dc2cd4f558a5a3d527bfc05b00fd3df60778f7c9e8708347a14f7d85ce053a7bdc0351dd93dde03f8f578016037279cc02f1dce3a0479c4ed580b63b5236dc73d0db53ce619885151e7110ce1998f76885f10cc21744ef8a7a13ba1a5c331069507960d381e49e87069c2a08f568e63069c7b3826b1e8501e607180788403019c0d782e7040113be389873109dd3de60c481209eef112c1b64f75812212a2325c64b0db53dce2bc84a886fb01ac1be468d8d1a13c435a87089ee30cec034845f06f51c06260843a8a93) (ReplayFast.packedGroup 6 0x3fc28cdc1e905d54666881896ea1c70c2c8715197a19e465671a81949fb7433c7ed8194a327125425083f0a32306cc8a44ea9a0763aa4854518f813246363188e6d215939ae71d8669097e42b47358630a02b124c80a518b8c5208fc18a5189839617cc15e42d182ea38e434e82d10d5d44ae26e912a85a70b4c137518780b2020a8c2ca872206253a8c1c58f0466093a8a1c0b72285460618a82bb03923c0a8bfc1cb0be60b0a72bce570cf145f65439107129d45ee1948196a2f305ec1478e48a2ef12fc19091710309455e06b9156a2eb046482d51739a6e40a46d3510f81960ca488751719cda1bfa8b7c6970cd943e612b90f8a2db019c0fe516b898e12a28b4c113023200828b3c493031945965048bb516ee136c7725163861609fa8b0c5810c59457e2bf850ca2bb0c2c159825ea27b0764767509f857e0af484f8314a23740e455a911b2279456e1188314861f0c2c1878ee0a2b30c2c15e515781aa00828aacb7b026627aa8a3c5dd0bea451a8a9c4b70c61454614885daa28f18b4317858f096e2b12322c56d228d00be322802ea29f0af415f804103a545363ec87dd0a19452e2ee85f50c5e1bfc25b898ca2930a3c01051478be6187a8a2ce491cb60a4428642739dc60ca413942d184da0b440c85143898a06328a0c241004144fe0f580d7050544f65d3902f158944ee13f913305013b8672d8ee1062944e65b880cd13d544de5b880cf15e544d603283b2a267018c0ff513180e203aa897c291062944b625d8816a257032c0cb42c1a1fe0b02894c3151cb608fc2865127a24e2c4406689d4a24f032c0678a029e4f3c9c53151259e1e449403283b4a24b01647875123807e0d7a890c05d03f1447e06684db032d44760e48266a23712dc2c78630a23304740c65117814a03a288ac23f1f71444e07e85dd2209444637f80fd0bba10f2887c4d7032d443605b8262a217047405b818ca073163481c5109823a4412883c4bf20a944161a6843ca2071adc25f8e6d20a9440628690fb03ea0baa87fc30b04c943f615d81b504a143ee30686110a1943e60c482baa1ef06fc117505f814a41ba7fbc32b1fed3b763128edc86030e0c1804f99843a3e62761c4cd20bd14862908ec29c9f0e0c72750ef8bea43ba80ec32b2039435626590d4a0db1364836508b89ae422a7f9c4dd1fe53fbe18c8fee9f9708347e54f9d80623e72208c337082108e60d4823887830cd41e04641866a1902876c31d2111433e26e90ec9fd30c9c7f450ad8642433a811c05f21593ef60188fbc83c7015c0f14713896e408a017c02f0e253f262948fc88ddf015437750c98a5e4322863c2b7218d3e560228f94988f0ea4623451b808a146a87ad01f1db638a2879c4af09d1422625e9088a1e3046c0c650ef851a3c4a876c32d0c713ff619084bf0cd238ec0c28ffd0dfd43ae25b810906420612874c1e905d13fa626a8fe8a1cf12e482a50cd897a43326b9cdd702ba35ca872c5f50875438e1478ff8980f132c25984e6891f302460384a8824b04940ca42d39c6618ec31b848f05a61aba870c1971fa603aa86fc4d70266065286ec47509d5436e268862509d23b7437885a71c720f54061819693cf0c9c4f350d989ce435e76d8638a1ab11b472850d3861606fc1304ff984fe0a040478ff89fd73fac15e50d1837e3fac80150cf897e061a217c043085e404a866c0a3030d432e15d81131e05432601e825d03ad0c0629f85151e42009c386870b0d761b041a582df88e2428216ec2df06020b72863c0f10ba50fce02583f2a15b0e848564ec980b63b227ccc05d0ab63e62862c5550b75430e1ef859a8d07148401886828a8b015c2a24eef8062148477750c180c63c1277fc0191dfd1a0e1a486831ddd42fe2cd80b50b3942f6086810910bd42ee28a8348a1730e6485a50b79d2a18c285ac3df1d8142c601e90b0a167019c0a546458c8a3dba858c52f04ba074a857c61b05d942b60198082a15700cc05d50a989ba065a853c4bf064218c27d7c06b1f5d424e0e08080994314b401c83a72125323e1ce8fcc990f321c1c48385191d321e643838f194141d60209074a14b154c75250a380861692850c04d06d9427e0bd81770082048a84ec5771de9426e0bb909982f2068a84bc33906760eca29ec53d0ac942560e4825ea1270f7c1ad50918a461672847c2cd1479415e2689056a11b15440fe508b8266064a844c0a7030d421e19f833b08c54216296852b086d420e26f8613028a11922bec6290afa12a2840c4b31fdd41fe08f907d8bea10f283dc13d0286008283cc4cf0c4a05cc2598690a0ef104c21c50758572412a839c241050141c619c833d07d141be03880eca0db08cc067832b0b723912835c4b320a941a6259905520cf3a2c2735065899a418e259905520c33a2c274505f819a065c82ece9b09d51bf627580e90cbf197c37e505b8166063282cc4a1093a119282bc19704ab3a6c273425184aa0bf41285055863a02840c3505388120fb2828c1ef05dd413e207847108554136295859d0a0a17e2825c53303ad1bb6257873b0dd941268208224a08f07a4177504583d2410e7c6827ea08314a40eb503f8d3a09b281ec55b03f51c26119870881f7106c07d502980c607e239fd0290e7d40ee19684dd0c753ff607e8ffca07312ec31850378bae3af2754c0c31d51))) (q (q (ReplayFast.packedGroup 6 0x7e60ec81fb207a07e4814855100ce340c51b8af313aa01c417a813119ad340e68190d1019644dc4f54d3da24e331469e8d369a672fa4630821718d5340e5278f271a6645cc1678d4099df1f94681828d19de15440fe8067215d33be3f281791a060a348c581af19de0bb42ad81fd00324742677c7e5201e06e46818faf035e019c0cd813b03fa140414681a102f233bc7c381c9057a01c48da4f8780423c0c18a84a718ce025c057840699df0a340bc829b19ea2fa47c38cef23020c5478181c90086337c67682130a41403e02e91f49a0707640fd900f207a44840fc90290aa2019c0cf84df23d628dc5798b25163a01c417a86031a0547ae8f990d1019e2f0c03885b319f1434666291731a7b085c69e47e58fca06fc113914b21a2068a8c7c1bf0642463c80182bb0bba03f437f8e6d1c8d463e25f83210616434c72a8581231d452e8a591c98c3a400a8a5c1bf061639540c4861d058543463f28ce7837e089411381a1237e06fc2b885690ade1874040900321a245640098019002e0a4472a91c901751f96673828d05d60ba48a591c70fce1f941468179231647428a5cce7051a0ba417581b92296471a8f4cc6118a6082c5f451c7851a462430886130c1a186415f8f1703463bfc0bb918aa2970a341748179034205148c5828d05d617ec30c82bd238e06b48e84ce7a3de339c8fc4d6d897e0c8433387391c8e42b48a5863101fa026415f85810616098a673cd6d23d635b467391e89adb35b48fcca3715e644de0388db185ea33aa6b6cd6d1b6244dc69b4db1a26e33140b38d3a9adb066c6b68a4f00e233ac6bdccd502be33ca6b6cd7b03b633946d38d6d042e0b3c6d7861b1b6135ee53b85b31af547de16182bf039245226bdc5bf23e637241658d7aa3df47dc8fa805b23de28dc57989d505ea04c46b751efa3d247ac8f791f8a3ef47d402d8059033e137c8fb8a3715e62c7417a81371add47de8fb9137a26e033c53181db23f30bd46d351f79a6e34cc0af8d3aa3eb3d7c7ad807f03920aec185825ea37f06fc01a8033237d442e261910aa3a30a348e851f3946e293c53b8a63064639028f8d1eb15e503968568e2b01c947be0ed91eaa3db2bcc58e8b2513aa04e626b832d1fd204e48ca51eb93d62e048e9c32923a547a651b8a4f135629dc19191d2a38f214c420878f065613548e351e78f861f0487d51e58b6a2f0a331c3210cc6391a8edc2b30629339e0388ce6a36b249419085f5229629ac3a1865121d539068da8e411fe147468c490faa38f18e47fe874aa33f072408c82ba9eef01647bb4ce783b60bd46734dd38162374a871c05b029d37be019825e837306e4427884b21c637bc8cf8313234d467e84d8e4a9bdf285459183291bdd438e0dc8a1521c62f548cf83d5018638dc5e050bf8392098485f825ea33f2dfc0dc8a15064a2f542d3903b0ea219ec8cf519d847609f473b80c30b4e474485450e396fe0c945918defa3a62f526f4c05b00b2067a0dcc1790372213c4258def234e29d40388179051a462c427884b16462f548c490fb05da0bac2d9814103fa155c6388de919f13e1e1468ceb18c237a417482ed00ba3cd26f4c28d02f2050409d8de89bdf06e453a884f10962dfc03882f51bde08ec6758c6122f23e1c84ac28104fa155c7f5c05d03fd3e1e11d80d722ae3d6c84a4defa33a33aa6f4cf5f230106e6427884b037228545ea832d23a62c8c11d8e55037e37bc6f491c69bdf06fc11d82612136089c73b856f0ad215dc8ed8627228937a611d8e55006606fc02e81a31ba706240559149057506e6427884b02f2473c0dc4dcf9a5633cc0718d3a9b37378c6ef85c51bc106e60d081bf109e212c0dc8225045e15442b7861d200645641618feb05220a3c72a803b23b614347fc85971d42004c05d41b9909e212c8718b7f17aa0c9c0d08999037e091c14d8b230b6606e430e915905863fac72a80fd0b02171c73380990e36120c33481828373080c1138e9300ba3e1c8ee8dd31bd2366c6f785210a2e373c0dc80390cfe020438691e386fe15928e7c28d200646242f791cea3c308ec72a81bf21c6471e117861d20060b0c148828f0076476c7fc50e38476395401990e30ae208848e38080a1c708ec72a81bf04c205e411381ed1d4a3fe487191792312462c313850ca3bf08bc11391dd80ba3c428edc1bf0ade15a430e850d0aee3faa7c3c05d1f0d47667b282c2a3af00d416151d597aa28548e9c5b32256474671a903aa39f462c28690fb03e20baa35ac1410d6947368058bc0a33b46748908da6a397135480e51c98b2e143223ec47d02e1471e06b827ca38b02c412f4e51825611c472851b58b7246d28e1c6132383051417651bf9caa46f618582baa233130c88c51bb89ba3b928dcd03d1d2607e48dbc06708cd46d60678274a34f0a348c48e4b0c4e469a8d9cefb0bd546c614780ef057546768ce8b7ea35f087413e51ada016280a87cc17721f20c528d5d0cd20aa2ad28d4c93b20da261a8d3c28d1c9618a488050e7a1ce2f2234cc0a102e61a6412681b505760b0c14385f50d5e2f2433390e68d3305cc34986990d5e194414390e7057e17d45e451a58aa6185a87fd0ff057512362f981c705850b4671c80cb05a212340cb50278bf6409a8d1c1c5057546860da82bca33f447c5e0519d94ea076c5914ff189b2) (ReplayFast.packedGroup 6 0x2c5c39c9152a07f2754049900f1646163c18f81dd23da44f485786750bba40fa89ec9d5164a46ec579426d819609b27edc4dd065a38e47198fdaa26f0aec29982be84e708cc1395127857a0c540da8231049d049626b84710249432e35086231c661a74126863704de47c42fd913ca07f38ec31884ab096e2c5c319c11d1c7d064618f80cb0466065c0c884830256163c34f863303b240fc39c50af96462c9418f84dd065a163c31687391c7238cc8dd8195219e2bcc81ec12b0bf63eb2807d0af150d1a6633b866502d11936113822f00ba3a822e7d15b046d07760ee9137129d13c60e382bc8647449c31842db8b1e0b4e38c85c6849b0cac34e82d2846f0c7415e82bf036a03f481e41dda296403c04981dd051a0af415f81b501fa08dc5688ff5063a45fa11bc3210346391c333866d1c661a5c11b80a10466093211bcad3065616cc8e5863722e62b2a0eed14b201e077411990cb16fe0c8c0ef862517a9077e050831d02e61a6407e81810cce19b43578697050e468412641dd8126452c5688eab15a6024c55383230642403c0ee82c301fa465472341dd81262a9c19183210c461f5c3ed8173201e463c14382b3232e391c8568e412356041407f809b158a13048c0874b0e9a38ec18486ab0c9a18c437f82370b1238fc56584d50c0604dc16d82e102ca077c0ee84590c8e173c2785197954e0c8c8cac6671c6646028c7c323012646367fe91858e9646068058abca2ff08cc81ed03d030145f602c807ea2e717ec8e0514b8126452a8b8c4df033d452e8c28b22a1cf441c87351398cca05aa87cc06d02d5403e80790f9226f266c04991a8a24f120c31d512189be05140cf50f9a01e43e42ee908717aa41b45e050f981262b44569832b0126177437f87391c663fc455e42738b6a09ca168ce3905a244ac5c050d18ca21d42865c2330142441c33686970e0542fe39c858f0c5942be56991d3138109b667d912b03b209b2843d171220d40f68b7824ca01f1774049900ea06346645535029842636ba072c0a101c9403e591894f22e245f2350c3290656285a136c6a104d93fd656880a113313fce251849908713fb619f8339087d3e1e11d82609e4f0cac2d98ff49e1315841154e4189723902752c4d91fd9390608481849ba7016402e827c9b630c2c15a82609adb038c675421980e208626a1c109209d350628085070b7534f60e48dee9a633d7c01a80150245340e26f8143033d33ee26e832d051a0bac34f85fb0256465a673c0a30305337619090cc998f169c81d46738642391a32dc4190c1617bc8a8446b8c0604dc66e4125881e04920e5c32d09ba465481d419d8cf219740ce41b98756021a0cec0cd01d5024e0ce81af012608ec0dc81cb037e39540f582610346374c05b84f90a0e166a0e5c1b9012606740d781a3201e05dc3398093047606e40d181cb033a403c235801900c60a04739909d221a101c32d8a77198e2e0232dc7e50cb6331e03882f519fd196e4d580e114c511ae049819d0372068c746823b039605dc80781ff09fa156c2ab855107aa030c3428f051cb2166c8a1915d1c92128c24f846b1a66196a0e5c1cb22fe062412f47e593d62dc489c8e368cb729dc4d58a4f14e2180c7f941b98126067432d81a10372463c3c781af23c1196e049819d201e06840bc81af047606e43f282810cb619ce8d38e4b0f8601c45f4465b8aae08ec0ff8019198e39cc84e8e59013219cc0388db112de0c84735865b01d9332619390308ce719cc52747e581260674807817903361f9414682ed1c9646248c5861b1a66479a3f2c09301aa067403180c3201e06840d7823b0372332489985010aa219cc3f280211a6645e23f2c4fd09e642fa339ca77064e19ca0cec19d0fca06fc113914b03451f96049819d0fc9331e00480130396098412f859901751f9611d827d198e339c3f28a77226e2e023f2c7e500e233ac17a89eb19df0cb48ce4ce780b247d2663c28d05d6471c34f47e59356293c192919c833b339c049823b04fa066c0ce869f851a0ba20cec093037208ec13e80d723ea066c0ce81a101aa05e40618e770d3e332466387e514ed3326527896f00e20c840758e6b0cb5331e19386730fcb01c46758ce5059a33ea34fce730aa6186430b85bb1d4a421c284918b04c20acc8fb467394c624948188d6c83f30c8425f918c812706e43f28093037e07e434f828d03de400c15d85dd034605dc8cf8189023a062c0898e5504ce0c4478185810c321f9c3d48e5310720bb406584c9096e04ac0c986730c551a7e0df869f045e47240df869f045e1544750806303460c2c72a80b70312449c2038d431a620584663469f837e06bc02e91bf1d4214040d18dd31caa0c2c86541f98372024c8c787e5034207e48c781a1035e05e43c791ce83f3266c0ec81f883f7166c78441f9929e25bc1918e41130d024e3f281af19de403c0d1817703f20a348c580930aa2340c0fe409399de1f940d18177201e07e4146918b035e07ec3f38a371a6643e418a869f22322c5c0498a3700e21f9c146919f03fa156c1768f03027e2c742389127199107ee0d18177201e07e4146918b035e07ec681c0190d3f019c8e882ec83f7068c80781f9051a05dc0fe855b05da07ec6998315012634f20fdc12b034605dc0ec8f2713560ca40c886790d3e037c606915b04d9)) (q (ReplayFast.packedGroup 6 0xaea235c241015a1cf2169c09905a50b5609b8131141d0b4e07e818c859f104c164c34d1d2d09b60a09024846f163c63741cd8a5616720c8c119039a0b0a049c07108d5001e0038093046d03fe0f48226813f06c40d7827e812706440038177013e0a3411a81a1012643bc13682bf057a046408981ad059203fc7398e71220103fe049819105920a3415e81ad046a03fc2c782cf00420904897909f22020b462978c6e859f07cc812806105050b2614684f90f52214c3eb914e84db0a342f985ef0c32167417682eb035e07d40f48239229a00443e1858f1efe01c467b409f813e001c11bc1a1142a0b545ea4215863e163c3818f230c59077e14090c104fd06ee10a8cea823b0aec89b81d2813f064400381a103be0c7c04f85a70b1e06ec169409f800e027c0ef831f03220684049823703660c2c1868291051e0a0413f80c300c63a7c2c7826d22760b2408e82cf096e18c439c81bb9c7206ec5c08a170c6e2f0a0ddce330fca0c9c0dd91ac859f28245e58e3717690b262c781910502030c18f8093058612340da81c5059e1d0431882c9095644647f68ff8859f197434b911704a202640c68493092e131416885a122bd0b2688d8631098a12dc0c688391ff109b627984fd0ab616746f68dc71af20b3c5c089eb02b60cb426e90e0846f001c04f81df032206840bb809304da08d415e8237058f14bc2ce42378b1e0c7c63791270d261a5c71c87410c6212dc8b2409f800e077c18f81910c46068404985f30c3218748a387410e8a197434b871d0b1e027c15a8e9106160644049828104fe030c0318e9f046e08bc03680ea846f44ec27e859d1bc2371c0af8d78813f05dc14d8f13046a16746368c6f1a5a371c6f68de7062a027c118824f0426145c0de86810d5a0be416382c90d65077e0d080ff8126452c4e040498b4e18d2003c1910126001c02481a301fe3fd44cc81df0b4e0a340bc8235063a213c42591c304722f545e782bf046e135407e83030302434431d41df8322012414681a302f208d407f8999109e212c003809303be08e614685f30bde440211ac6291e9503fe07f81a302f2012414680070322024c8e18235057e0af402091030f1e163c67d90e90d6a071c0608e7f18de1d3211ac0930bba17cc2fa90871cfe26342c7899308e2378207fc007063e068c0bc8049051a064404980ff03be266c2c789870b6231c42e3900f0d361c820efc2bf057a010405085cf0622300c78c828081ff012414681a32386001c0c885dd0be617bc2fa8619210e263417682eb0f1e264c238819b03ea31a41878280813b09dc1744049800e34a44cc831d01263fd45bf884d109206445ea8625064e02742d38eab03be08d411c82031782402c26c874b0e9e399c334865d0c9e1c742c59055030203b407485c9090e041407f804900e60fec3218fa084732dfc67c8a74813b2dfc0c88bd5064e26640498ff51d562f042d88d2f04720272755c5f521ce199c71991cc9a53001c04990312206266c193858f2056261a11cd15b047133e604e82f51a4d331e20987db89820d3421b47d9819a395c31b42d581c22f020ddce33198e189419281751c7238cc85482d5018606ec35742399e32454c14041bb84620a0204ed15b2279001e0c8809315a2001c3ec80931a5224ec1468ffd0e9645cc56982bf057a453c0208e71157a16c472f8cf90bf63dfc176408b828204ec0104007812624ec7558ad10346024c553893b064205cc311819122e62b4c19381bb0fb6169c7958287157a402c094874b156a19a418481870472022c04e8acb0c06001a795c32723191f6e19391748377024c5538ad3064e24ec8b98a291a520bd467590fd010e349c0dd87db19f60a4455e900b1b821d2c1d586690c3e08e48d24cfb9ce2453a3edcdc90b622af23ecc28d15a224ec7fe874b0fb21f7414681e905d617ec87486130c32186c5698acb057e0af411684d5008203bc02d8e630c6a00848ab85a720e51f5e0f48cfa8e9b396c15f8315022e450231bc325223d08e6190818521d603f45628135898238fa003c32102e60c9c31187d90fae1f6c3ee82690c6e1d2c3a686691c763ff4355818521d618c4143830b051e03fc562858306123cac11c9157000e09f409a81d905c145d68c287d90fba19a47fe90eb06160a3c56282811e56455a8b9c3210bea451c56287430ca2390216ac32709ba433c16a8194a25f189c897515b807600f416151538616090405c803b2345452e56980e1157907fe0ff8280a27b3c6405c8013048241cc0ffc27d0aae07fa762c4c11d8906ee0dd893b01462ad287ecf5b0066004c05c4d2980e228a2071ccf11a72038c69441bb814206ea865c4c522e942be7af8f5b031940fe167816aa01f0a348934f138132062487e48178cee0776332816c832307740d081908c67177407e904e85b7205c40c802085a305dc72984c5103109b62fa8f12849b17d4261863283230774049900f207e1a84168831f049a0a34877826d142e2f2c2c784b70c621ce43a08e390d2e06448c185dd234109b6126831f04661a841368a090b1e16cc25b90cb0e7218c2126c1dd049a47c2168c6a123a9093611986a1063e093450b82d10b1e1a4c39c90330c62026425b91191795093618f8623046616cc12682daa07f024c80781dd16462754592831f0b1e40fc14690ef1fb6) (ReplayFast.packedGroup 6 0x3c82927c54d0aae08a2926c4210a3a17aa925c4490a8e1822924c2b31d79491e153802e9fdb0c2c7f652458b663b72921c0cb247d09ce0688272a4830c7c2c7907ea47f134425891ea9dfb04243398e8b247d205e0988ee505e6205a77dc05b1ed9152e2a58efc9be33bec0de4cfd9bf237c41c78cfca47f11b4603523d80be021291dc1b705ee363224bc4a1092e10da6ccc2111b31435e26790d6a473130421b52378c263a323f2c0150fc9419e83381828c9712b4265864b209d4216098832523dd0b060df82c09d0b12fc2718e850dfd3dce842859b0c523dca087c289021d48d62d88e292297171c38e86f68ea73b6c27542338c4a08cc3a9901c8e7f1c4c2f3873e83330cb40cc4ce78656436225ec4bd19cd44262fa9108a1b7133c8a54ff186563fc2840c319210142de19690da9ff3027c7fc507f896242da14bc17b052d403619587989d7f133c80684e681e717d467d907f1d7e03cc21e4de38d0e0aea69dcd3b1b5b378c6d65233863e18ba918c4b109661e42917c31d030d36ae26784d1135d36a62398479106d33c667882071b5533b66768da9041636f2916c66921d548ae77288d0a3cf032c8f35229899e1344440522780ce157a912c0671e2d38c63348ffd215a0c2c718517b819645ea911c6f309d148860098009017106560ca84e8a43f1574286521d9fb61ce290dc47f155d448e1f3912291ab11fc46a521988f6222a679cddf19e6085c6e150d7a1ae13a2806d00d0de1485e25884b310d5485625884b312f1484e185828d22750476006828f022e0472908c07302dd48360bc8ef89c3f12cc38f4e11a41a38441c28e1ea41f483468483831a1d48361c583911bfd482e25884ad107547968f2886e9e1733c41058daa8a4b149429482bc85c33c2c170520988f626425e3c47b08ea2f1a903ce850c5d436626790d8a2d3464415f82bd035a45a21f4c4c507d147de0d691f6a40b13443298192a40712c4259892684ab134412a8192a40333e405d45f78bee0af28ffc4b1096612bc4c051fd896212bc47140d98016002406c51fb896212cc256898ea3f319a40c351f7835e08928fac66921d947ce70b8e250716345a891c52d224547c602f8fa6832b3a6c0ca51ef89a209540ca4dafa3de369c6d7821719c947be8f78cf5041a33aa8f7c20f041637128f6c4b1095e27f28a4ce5b22920c526f1c26b1bc534ae695824b1b2947ae2748e9b032d479e1949056a3cb40bc43f4ba9896212bc2568ba89ab3349c67981611ab1478636884ea9a4f370c67581631aa9235623d88d4872b11fc03983948bdb17b46935033814e164481942e582f20b940cf51978cf646ea8aac5dd232d0b5616a9154a3ab07a47c68fd8a3a314bc0eb51cf80ce3a82172c2e5062947160e091c4a383130c21c42e585ca47028e6c0331e0d427e005909ea393002c00480daa38f0a6418a51c181ea175e2eb8298a28f05147b050f1898602c487850e181964382895c32b22553f9e08391469d4f3a9c7fd46b389be3cea0e8cfe703a23ca428d8fdd0b9d092618b8249054a0a7435951bf9ebe00d400a81268d331a640ca51b58082097a8d5c713176946a614990e8a34b069c34681e0a34717e48d0c60b083211822eac5590ba9467e01b8eeca33b0c941968b80a33313cc297864ca32f03f4156429f9c7618b434a8309053e093a8bac1c122e9025604a85f0a30b0f0c2f8c4c107e246141f74537838617c429b519584be15dc8c7c52f0b35463600d801501b946161a68408a3070c540da82870d4f0c6408386a71fdd46060e1859904cd399e1908e66a2ff00ec0905175816a097a8b9c5d908360a62818c289206145be14a82eaa2cb07a4677515f83d239da8a9c2271ec73d8c11242978c4e0a5c18a514d8036003405d4e9f9c7238cc74f4e7d8bce12dc0868e7ca297135426c8bbaa0630bcc1554e479c8e1bfc07e9030a28f04344c65141863640e2754cea91cda1c4a89ec1ad035e089a88fd11f23ca2c92893c1c1016a099a88fc5b30b622c42087c137021d446e14982eca22f19a47f74f0980da06d47844ff5844e3fd411650e7819a422a860c5b10c69153e2a7850ca15316d41ff509f80120372844ce33203940ce819916f2111421e2b8822ca08707a4843867b0ea2433c81d85fb0b4e410a843c32d09ba1a6c0ca80c30256403e8078fd8a063177471f500f861643a20eec1dd0cd535b61908d6c9feb00dc825426f83b209ba786c1e91f1a411c0cd8fd8821f0c9c3018f0d1fd1040e081810f0c8d1ace35987450c593cae0db8f2a9fdb0b8c13e4fa1807a3e5e29481d4882b17b420a4f4b9c7238cc7ed830b1d3d09d611d8e6b0e9619d474f427184ea0c0c1384f2b99d63e4c6c6453786aa14da791c4091b253c4e6978d549d5712fc7f74ea9863212e408881849cd70c847354e9f865a3aa2748c0350241399e66e8e6d2071379e193900a808b01147cb46a78cd61a9c1554d6d8cd238ec72382a70dfd34be7af8035002a0482694c00d002a01fa693c5f10a1933ee19f8339086d33e601e803b0575212e12886950e36171a424cd271ada34da3f2c00902451f5e060811c8e9b0afc02082bc8e430c9c8154703803a004405c46b589ba0cb40ca469b865a42a2349c07301d5190e1ab811f1d2d173e26083f1094210fa2c5c8530b6220b2246c11d006e)))) (q (q (ReplayFast.packedGroup 6 0x314c1078be9074247c2015cc63005614540548c710a761592015c0a9009a1c3435d8c6f2162300c01590bb079203ca001c00318cd069e015834881e718a48c740038152013463483f5084614fc0018fc501e60c047738f390e162f8436080370a7e0d12079c00318d201347e28c1d01e6056461740f3800631a40268fc5183a3e8c0b18bec8007108c29f83f518d203cc1b080a90a26000c2b2870b0d8210cc61781a708560b7c5f641a78946126421b80a9009a069c52a434588663dfc60a400388460fd463483010a7e02a4001842117fe10ac7738c390e161b0421940038846144c63484a3093210dc1fa80f306c202a40268a55076610ac5378a6d0a7e0d84310849f0946118c53484490896111c2228c3917b23934001870d1c9e1aec1a284bb07761a443a58e5e88470fd463480f306c202a4026849f0932128c6498423086e32f42108a55076610ac2318c35089629a2211c0f319260fd46348361015201347e28ff31846108c52a83b3006e11a2299c6c317f112d60b38c7c87eb03cc1fa8d3288d331f47bf815f18690fd663480f307ea11a42158c3488d3057c63e43f587ea11a463484b509a7083463044b582be3152234cc2b085700dc0268f7e87eb017401b804d00fd0c4e1fa86b085e303bc7b541e594b629542f38a3e834f3e8c1d940f3834e079424f8361094617ec2308529009a18a43138499035a159c2868eff003a00447cb80f318c631a422488370846108460c8fc518e5079630d8c748373082c7a741a7834e06e402685290e6e01b405483111dae09fc8f48a5d0b6628c20dcc04d0a521cdc0d383610152127c251861b1982118465b844914ae01c446b41a7809a06e40d38ca117fe2fb42948361015218a4313849f0932128c0d685fb086e2fdc230842108922e3441b85670a19069e0268fc517c22fdc0b28bea8153069c1bf81e51d8202a40f041e5834e02a41bf81e51f8607820f2c1a70152078417881e5009a010429481d3034e02a41bf8311062642d41f08262862732745f88389195d0bc60d380a9009a0bc402281e085e3126425190e483cb07940d380a917f232941c4846883cb02a40d381e516d22fba0f2c0a90716152a0d3c37f009a021a054c37f01520bc402691f08153069c1b58c6a800b1c8c392863f0cae001405441a7834e0e4c6318c970aaa32dc29a85c503c90bc60d38bed06fe2fc40268f950a6a0c4485c81e78df6098a0d3c33b0c520c4425386270626127c24c830d035a0cc42158515072212d402785d50a1a14e42aa84d3008e01a4032805f06e62f8c178828517be2f9c6008bfd05ae09ac0d38af115da2bdc0f385b70bfa1a32269c42b07220dfc5f4804d1f4d12d6215838d07220dfc7d4805f17ed12460268084885701341b58b6117f20dfc8f8436b835a14a42a7404d809a31940d6868b009e14bc2ae821f18d631bc31485c50b7631c20a9c5cd248d013e31486270676487a026c04f17d21a2c10f8c6b040614fc1c5804d0a6a054c15ccf4103cb18a463790c318cd054e345804d192e156c0f881ed0c52189c29a83391dea0e2c29f870b0d8242842218c7518e21bbc7b38c2b02a63032026cc6106d60e2c29f804d040618842a0802706020ae45ed816103c90ae6101853305720c04013838b0a7e0134310816117ae07969288e4f0e1a1c2c35d86c103ca42ec85084b5081e10ac1dd84d3092114ce29986270bf210749288e8103c915060b38c9087e7189c2ad82e70c2d0dae1c5853f009a1a2c10183f31c9a1c2c36090a106d6110c63b862902c2056c60e8c2f0df2019c0778f17029e3dac78681f1181e170c1fc8c9487e7080c1808c6883cb14541c88f4c8097303438586c10a6a0ce42a0804b03ca0b141f982690c52129c189849f093206b43838c2b1e5a04dc63a90a10baa3192345c68b18be3b54361c6c318c11ff675a8f6a8d87059c659468b8ad206b4294854f1daa31843148627192e1434632849f061a128c34583850c360bac63a8571101e1ff43018461100d1a2e345861b19311a2e62b82031e9e1a2c3618f1f19213b560278be89943186c600454f8c52189c19d854e991f059c0b08c20991705945f04c5f809e15841164c3b8b8a32021a4c3cb069130c631490c496d30e1c5fb4b61871e32ca2a5c393194511a6659838b17ed078e3018c8518be0b2c61d41e183c22fdc6518385192107860f08bed071232220f0c381071e2fba027c04f06fe07840f18f8908d115162a58cae88d31514632443598f60e1c63c41e383c60784027822308d20dfc1c185451f8631e46188157183e10d430f454b871a322a2a2c38718d10e0e2a28383070e32422a2cca3071a3222234c04f00be0dfc7cf41e3809e0dfc8cf404f809e07861118c6a809f496410e82030b820c346298c610a82014c6158ca10e1a1aec0f182eb18ea0b347808f4903c2013c6328c0d18d211a4631839d191e2da463885b916c111a600080371e72000c2348c19083a31cc15c8f1483c71704630805318561b040f18c651ee20e8463341e398c2014c61581e31e92152c13482c508863cfc63885451daa303292cc21d0446080c3858c6b18a63184650cc690a823f2c6318f4118de32846334c978c52189c0d683390a6a1432289c5150a26325a92bc05d006e087404152558b1a41fa929c5910b1e238a928c5150706) (q (ReplayFast.packedGroup 6 0x162c2dd8e0283331734101838f07120cec19c847308f215246da821f1b42009428f8fbb054a46ca0a8ce1107120e4c1c78e00811b0e041c38d0a810b10dc261812080ef0cec19c8077010a483c30e8d1c810b01dc168833b07020e3430e8d1080ef0b4428384f9067602142218077070211cc1e585151032166c427858d1a2501de19d8d0f010a02341b180770a2a209203bc37f080601da046cd2305a2109c19c833b241e34740428d0f06c6186c692845308a220b476f91390de90216192808d108e141c28088290b760212046c3490a020c9419d80771a46343c5f98bf505a2141c19f836707920f3c692846108ce132426f812b0b7634842c5808d104a16c441f408d8b9a151c28e841f084a0cbc046875902a216ac41a408d865e16c42d48edf0eaa1e7c36c86f11c721ac40cc808d0c810f3e19283390676483c30d8d1c869313e419283390676483c68e8507067e145421b84930b36347c1e78348864b0b4428384f906760e0419283cb0a2a166c1a48d12864b0cec1688381071a344468a8339067e0c9421b8493079f186c230432585a2108419243cb9b5221042378838869320542c68842864b11fc41c42d186fe0ce46848409069106563ba858f0ec902162d88d2080ef345c19d83391c120e1470b404d89a20c940ca402f805e013403b808507960d2419d8339040637f41c68e19044637dc6c9833b067237f41c68e190c3a186c70d8e1d054a173416843cb805e0d2419c820307020e1c70582211be636dc02b861d0c36383470785cd1e020b3434486e924950d261a4833b06720f2a042c085009a00bc19d8e17070a0d2c68b4085809a0ce47044077805e0dfc00c8011010a0134017833b067201dc68b83cb9a0e0e661c08d0c80ef013401783cb00ee1bcc2758349871e0d2203bc02f067219a471d8399215a429c04c858107da01dc3dd43cb805e01dc3e14399805e0ce41e583491c1101361cc804d0022007c00e8019088e0b6a026c399096a013441c43cd884619ca1a5c37f06950e6625a8399079a1bcc33490ad013238ec85385810ce603f419c86ff0bba173c334876d220e1f4c71d90a70b02134a1e6c4bf09d2133c026883e873300bc1b3c37f08090d2e00c80110101083e1949242813712fc1e690a6805f00bc04d88391d521112081c0cd0d35026e04d802f088a0a6c3b8817f003e00640088339003a130416d8cdd0ce21d1437f85dd024210f2064c28d1ff9026e19c833f0731013619c833f1d2e0dac28a402f897e146421583cf06960cbc19c86f10de61bdc34e8e8f0cd238ec1fa865d0e3a19cc85686ff214e03f404c804d0bba160435c86bf0b9e1d5c3b688252206160c04d84cd0fa600bc2ef87ef05821ef406480cf0b6a09c4075820f0b9103263e98e6b0fc500be28e802f0c7e040c2d780c906ce1002215c34b08561bcc1e5c6691c7642b41e590a6885712fc28c43cf897e0f3c1a583390de60fd42158812879f13a4267882086970c8425f801f0032004419c801d069611a421586f30a3220b416d87710776433405183ce88d30d2c25a8321097e20e4409846909d21bcc33490cd0ed90d2e25a834b097e0cfc28986ff0e861944368867301fa0b2441c851988d213a2289c4b50bba145441c832108d241fc2c084bf104a38a4379876d2206144a28ac4c119f5144e3e984d38cd212fc7f78e310fdd12d625f8ea9088a11a42748491a45a1bca234c4cd099e20d2214c66b0dba10a2223ce670ee111163b880070fe910ae3348e3b222219ca1a5c809097e0d2c27484cf101d0d2e19083390de619a471d86730dfe03f42ee843d06950e661cc8436884739b485343f58cd238ec33984270dfd0e6621c836b8bba03f48bb434b9c8220121a4c33b06720e246fe43459bca114c6ba42f18aee15ec14042df831200e491080b90102006c73242d18a3e00c46f8924c85730434083892284d7290c084891a83cf358c0b08df4834f0c7c2c784b10c61013628c81a680970f7c201402380620d2a001cc670006079c025804d00463f146478c8a83cf012c02680231f8a306c0f38003809a000c1d3808683cf058c5f5404b8046013400180450bea0134001802318f63f147e183a7191e2fda011c00300963f0c1d383a50a66000c0258fc3074e008c5f440a98ab6187a011c04d0006012c03c83e107be3f0c1cc83a5008a0c3415f8c970a7202a40f3821704d632e46518c091c9a1c2c38886c10caa056c85080231866110c1788c1284d7000c64b804b1f860e9403c83df02ce079e63f82d10c3d012e00181e7074a31ac00181e7074e0e946998c9704d6156c2a983990a7214d40548be90572319438586c10b82000c0548c7118a63d9c025426b8006079c1d2826a85a3154c61d41e7809a000c7ca90b5062214d40f3426b809a3b4402240f386de1182041c4d318a5013e65384491bd900ae6328c75089231a2001c00318ce00ac0798083194a013c5fc4083809a14a41b58bef07561cdc0418ca881e709ac015836b19660dac25a402b8056319c079826b009e30c45fe40f381e609ae0018c6481e700ac6188cb702ce3202015c02b18cd020e01b85a701520134188849f24ae461c0418c5918220a1402d826b15f222ac0cf80cd1395013e01b805f07421242015c5c5000631941b58c6b0c5243140d6802b01e60b4402740f3809a) (ReplayFast.packedGroup 6 0x9aa19cc0110a5e4272192c00d1e5d0c4e7f88e351dc506661468fda832b1354312840f095a138c3788e330dbe18e431a8455060a0c4a017ce950c5d007e2fd90d4803b133c27590890de1006630990468023004400c81a107d10066008801f0332350400c801d0ec21dac06d83d50ece16ac194923f0ee90046008801f1a82006400e8195005d01de19690df08ea4172017c199002201dc2588324802300440d084508023007c0d08199099e350427c801124620ce427483d504761bc437980c3033638cc7478669079e43048058de70b620ffc2fd802f0f221e0474390471f5a160428c402f805e42044008fad0ff10ce60cc923108a2074c21143258f5a215c8e987e880ef06641e584e90de238e47198076843f133c80e41d3865649120cac0db07a90136098804c80ef007c6a08019003a036c1ea832500ee20d43f58ee30f6101de03b879f22561f8203bc1031fe21e62027c4cf09d1007e00f8199009e00bc3bd9241099e1e52027c3e90f221f7c8328830804f0bec805401f8332141c27c859d06ce482c02780271a820cec19e833909c213141a583f10992102410f81a1031201dc27486f10de638cc71d81df05060c2c0ca857103d20ecc00f821d0bf60aec29a90cf0c720c9c3cd419586ce0664270802706960cf419c84c50a0e13e42ce83f103420264264920b09d21bdc32e80190022074c03f83f90a0241bc0ca421f89c20d9c0cc802706960cf419c84c50a0e13e42ce83f10132132490581a109d21bc437b8e391c66197419280e9043e151c2c5821e8a03371c6cc8cf686cf0d9c270c407009d111619690de86cf130c28384f9067a0ce42ce83f103120d9a00fc33b003e00640a4846709c110ae6cb8cf50422371220fc72f0a92081481443f98f6a36ac92087c684670cac11943e9883e1d72027c04f0a0e13e419e8339085616741f4433f83d20a0a0f3c31d1c81013e28384f90b3e079c6ed4027804e126428384f90b3a41c42d14027804e06641fc8407067a0ce428384f90b3a12641f88099009e066419f90970a2601b428081a103120f2c21c8445095a13a437886f71c72197407683248a0314041888d410501140628384f90b3a12642ea840687f31f3c40585fd101d06e619585b9019e3a92027c50709f21674637804f0c4206e41888d410a0200642b8828103f90a1600185408373141c27c859d0932079c2898d4100060c441868199050a187430d857119f6453c32085c30372068462683f9181515066248c430842313a0dcc30d05d60cfc19d849f08c215042368cbb18b606e463d46419076163c3e9404f8a0e13e42ce86210006127c24c830d06760cfc30e861b0ae2453c23085d503ce312c65a804f0a81175600c801d0ba9188601387cf1016203c0cc85fd899e49022eac0db0342144a2e1c33b18c916de71d81a68b5f1cec31845a38a0e13e42d181e7196116ae2d58767019a1e622d5c0d1019e1d822c5c5b30b621f821fcc3f90f3e1f84065876a8abb33c46c9454b896e103c086873e8a93369c1048dc48a8f40ec806863a8a831efc3f881b70fa914d642b87fb0e2620fa28fc3271db914761a4908085a311ec168451983aa098228ac4cd09c9079e0f387df0b22206a289c011067a0ce400e80b907e1111622287a28a17166c7c344d3a29613aa25ad1f90de511e61968ebe88df03f404c818288d30bec81c4453863a40ca228c857005e1e52223c00306220982222c7e30eda083c41d442b8a0e13e419c87030b3a0fb2213c1611a9d0e162598384884b12c484244238efa00bc3f4441f805e1dd2202c475026647ba1fad1f50de50f3e3c2802f10610f2e26684d10f3d0e260868816870b13941c0ce8b21010d2e0bb84c51ca50b6e19490e083330664427831b088906663b883810fba141c27c801f0032004400e859d109e06642c782db017a0294696419983321e3c26283810fba13e4283833d0672167442783f10b1e06643c7834b0312356a1c0c771088a0a6c0cc878f02ee13e400f80110a16214c42781a10f52474c3f3823b1d3e1ce481c8819016e097c00181d5062a459414c434b869603f4222810d10720d9e19c833f23810d2e0cc878e86933a2c27543458186064a197c32b1d7d0c963b0876b1dc61d9a17cc6f31c761c4a168c10920cd0b3676d84e2837308140dc421f8f62032c3f541e78b1a163c3e841e1868a37420dcc2cd0f710666017884e80ef006400e8f52804f0d2c1bf850109f20cec19c807702a2009c2b94085a3c21d0a013c339067601dc0a8861b0c3a0b441018199003e006400881e1004e0e147118e210a3a17340428dbb043e36947dd82a50d021ab43938f6f0bd6359420e82f90246056c162832f0649021619d81b9059a05843448d650d5a021414d82f8810b007c0088339067e02120f0c339067601dc0a8861b0c3a0b440cc8c8703c2007c00c8011067e37fc70a8e1303ce368c7cd8db90a92058422184531ac6360c0a78ecf010b021409341e783320ce419d807702a2186c70a861d1c261734168801f003200440128fbb0a3e0a9434086ad0e4e17ac20e82f902b6079c1628d8302460cbe0d08148864b066403b833b067236141c28d8285a3066403b833b067237e41c28df483330ce419d807702a20dfc28084f907120e3c2b98cfd0c3618747038e050332141c280833b0672))) (q (q (ReplayFast.packedGroup 6 0xb4029855b0a1a174428784e11e42010c38586c108660db4614804700a2080417380ef1816455c74e40538006310430f868702ca305a016c02518d2000425184a70006127c24c8735005200ac011804b0ac20c3401685fb08c22cdc6f1861e805b00440128c690002128c2538003093e126439a8029005614fc1998023009606bc0ec86290c4e0c34628855b0a1a1744287852d057a3c841b48c4b0fda2cec59e8b370e1613642318613025608045948f87064e2a3c1708587051618fa014c003088611242258c5107e630a2000c01100560094011804b035e000c3148627093e0c342518517005214c4343850d057614e42ad856508c21c3433f8001147e2cf459b81bd03e200b45948603184d0006008802b0a2e009402586270c5206bc01180290a62143429c85650e1e1b9c38586c10e1a19fc001830d0d0e0aec2fc841d0946127c2ad84610bba31a402980831e8a11240008a57172e2e541b48481086207b4258923315f61ce47198ff0810731e41518c1e80a70f3c6424029802200ac0128023035e15843148627005214b4054850c805300ac28b802518d2012c2b0802918fe329c65f853f1e420a94386870b0cfe1b0430f81bd0866000461b836d08860fca014c003061a0af40158517004a31a4011804b00a60b5c270853f1e42010c386870b0cfe1b0401484330106301461680ef1ef1020e1528167187207945ff405380060c3415e804b00a6111c54740538096163c59d402380960094015805319223a8c0018c4918f6084c28b862719461484790829b07f21c3435d867f00463ef4777841d0bf214ac2c88cb480a7012c012802b00a6020c28b811118ee3224109853f1e421c34385867f0d823ba42198167183a30bc5f6803503cb019c040411198c2145c1098fd1022208241808cab03ca00c428b86270d7619fc0118fbd1dde06f420e829b0bf214ac2c88ca68413145c313849f09462fbc5ff85211e420a6c38686bb0cfe008c7de8eef083a17e4295861917f61184600859308922e520f2c70d0a7a1864656411180ba084c3248f651831020e0018c3e80a73a8c012404b8056009463483871d463192012c02b0ac2000c188830d0106044411581e506ce014c1048025050a2f945fb8bff071a2fb4298868700961bec15d8be117f62f74132820c850b000c18884a7093e126418684a307260e446248cb9192214c4343804b0df60aec6108cb504ca123c106c2a30496286a104cc7b07262faa029cbe70726316a012c003061a177415e85610456020c0128be517ee0a941c383cb17de3dc41748be3059628f2012c003061a177415e808307260e2c6248ca3004a0fe47dd84230cfa3dc42e08053186507960158561000604441158083061a0b7c01585610006044411580830bba297452d8a59096207940d38ef1143e160422341e5899e3a520f1c1e3041231020f1c0030426083461e411180561584001830d0106089c08881e5050a078c30c82df857a13e451f428580720c3408882e9000615841138083093e128c142861905be48f423142df80060c3415e803906960ba42b08227010618a431384990946185c279835d06b6167421d82df07c2115427c8a1a85bf129c24c82df07dd0a162b0861f0946127c23280390696000c314830d0d0e073415d83590e9210d4142845507c2319a142ca1d145a289c50d8603079d0796015811100061584113808303ca18640f18c63071a31a20f1ca5d061a0ba4526849f094611940f18a5683cb0c34015811105d2000c2b082270106126425182bd086e0a1452681e5190631741658c38850b000c0158561044e020c18883830a8a017c8118c3104be09fc7b68003061a0af424c84e1031a292c5248a1b145e108448d411180061584113808309320c342518efb05760cf421c811109c228fc52183831ee20a12088cefb0946126419e843900060c3415d8311094e189c2fc852b04c23ccc019845507e2063450d8a251442287c48b834302223072210c5b30e590826109820918a90fe663d82a519710b5e65582a518f10a1618682eb00060af414283f9084610846418c5d05ae330a211c30d05d631ec62d82d719750fe618682eb18ee315c16b8c98879730040018be517d60c345f382eb05af0814847402b87960b5c1fc861d0932128c0158527086e31a463984f917d2318c210838f166900ae3138629084600ac28185728057004431386290846186c1fc861d093e128c2a7850d08c2154427c802b23d22912211c01123ee108a27cc00318c230fc1528c7289c3000c2708c41189e0a9c60b44e1984a0a941548c1a88ab000c61f8c03049631ba16bc3cb1c5e0b5c18684550c360baa22ac05b093e128c30d8fbf08c2053c006808085af186c18682ed05ae11462a882211fd50b5e24f84a308ca0b5c01a8081002e18a431380870022108e2b48f6887f3000c18683e98c3a0af216bc00305ae0fa46168c29054630521f4c00318c2057c61082a318910f3e0018c510546309a16bc003061a0aec17483cf190a31ec62a8c2d089a0b5c59543cf879e055c0af8c20879f30540b28c32879714cc1e58c7d1dda00d4611816519650f2e61a8c7d02be32ca1b3cbf1072632ba1acc49909460d621a5c0030622097c7aa8446867b00e4799433b80ce0bb20c1c10903050ae6008826304c2023c756426b8572) (ReplayFast.packedGroup 6 0x6c4130858108661f142a3809903f206843bc44338f2e1f140d881ad0366151c04c82610b0210cc0fc8778886706cc0d887c90a8e026405b87c10ec614f402784330de23a7c3db4547836206b412f81b28a8b134492045418962163c71e453d896244b229cc4b11c510c2614483088a6b104c79d923708c514ce7d8843c8a63130c0258e3e80eb158c03a83968a2744342c0907e8a1f035c06a8021011646a2286c22d006e089a284c2e30629141e0d680210482011c7d281fc81f70a4c07d450384261ca2280c60d052a0bb227dc413210512d60068009029d10864898713121d0e66210908082ab357c0aa8d0085d3189c174430188da0c0212cc00304b1060e25c8182871f0e3c1cc410f85e6043a247c0031f310f6e01a8f7e8717137c1c54387801a0e1a170c3db05c111f62cb911484970e847c242498496092222bc52323310836188820c88ab417486f443b896229e4258843b135a223c0708a64887712c425981a1124d10e60678e1e886b0c64866443386ee032c72b44318b66072a0eec10703b9108633486f307050fe60408d1687d31344772430f899e18ea132c0a1030108de23d830e83c70c7c92a41b383660fcc28484fb0b3a09940f1913d07f208dc3e242658a1213ec2ce861d07d213e41328c6e87d313e43e641b3836606b41f483f303c644f43e283f90a1213ec2ce823683c706bc0d681e318d50fe60d781ad07f10fce0d881b307e50f9e0d7800f002e06b47b1913c855b177415643e5851239f21e7c5710c3d0ec6039847c874b118423185fb02564042132c58f0fed085e759846683cb134426e84db1785061e11d828102ee0c541498295067202ac058802082a30294051893e8153494c44c858d1145024e2038409074a0fc2012d09b004a45e411d8e5b225e3924725828701520264132815104c2434c01e81e50b4e085c05b80af0596024c0c383b110da24544b987d913150ec60c383b10962485c4c480e112250ec628f90b71211061e2598187099e3b7427482fb0969061e25983b10de6061c7358b82876313a42688e29140d061e37886f31c7239ac50c89010c6e2f12049c23b1ba6169c142827d03b2155c033819f0992137c30b8093096613a437886f30d5219a4735818705f63b7453c8bd317060bd409b82d88127024c27486f70cba0ec428f892920de21b21d8c86120de2472049c4b1242e480c4ca899d012625c210bc23b004a392c0548e4902a2434c130803d1b62085c1d88407015600446e9816100ce1a147794161879e33646bf81611a990f3e1e78cd102b635721e7c15702aa33fa0dec281037a09f2132c0251c96001c46688ff04ca23ac6f381a10ea2465c43e43b19e0e0f2c0ff4265800e23f446688ff11d621a46f38e6b0e950546054823b225e009472d821722f20974161852b084202dc05780b507ce0f942cb82cb03ca09946e983cf037a153492783b11de6107c142808d02a1108610b80a904ba0b0c29580251c9208ec8bc859b09fa15dc90981e51a7a187487b41f79cd61bca054c23b04be07dc0128e59015207242978f9b1cee15dc2a682648153009411d825f1caa392c0fb81ff1c920ad421080a9226510ae00388d88843009411d825f1c920ad472c8e77214a187a0fbc23b04be009472482b51cb214bc0fb84208847450c0d1442187aa018c73b42178476009410b915d07e7426c18a4217804a08ec0c4821704c20acc84c8314879f0194035827c82a30fcc4d2408d82a247cc1cc808d1a09085e1e7823b007600948bc8e7103c906ee2158217042606ea10bccdf042e36321f9ca5d14b609d448f43cf804a426c72482b7047600ec8bc81e503ef15dc13285530a9a187a012c30d062218a40018001057a0aec012844704be14ac0c481f7224618742cd842307ca0f3a0fbc30d000617d415e4025861a000c15d82bd0c520c4431381f7004a0a0413e85f3005907de1868003057a177415d86290c3a07342f985f508aa108c21081a1023207dc0d783f283ef108c001831103ee09f420f80c3145a267c71b8a2283ef18a4313802b084607dc03f8d331446220c51680e1133d108e00186290c4e089c89e81ed0055108607e84211a6234ca210ca2b22ee245a04fc281013e0a121fcc22707e7107c3d943cf9a620eda1e5c013001202ea0eec1dd0ce50d8e1b18400878f040c74d8e288727197c075439188ea139a1c6c4cb061d0e2e20d813d08c90e1e00d801500210e0e23a8c0686ef13448bd4369899e0d9e256873b0e250ce611d827d1cb20ce412f435d8cd238ec723435b8876428c21b43598736187a092c1330249096612c8314869713f414684ff09e604421a1c06506ed0cf691f82fb20fd0c3e25684e68603103c265845685d30c3400182bb0bf10b862bc8091078d0046008916885bf004489442d780224642165c01122910a2e00885ec811700440454239802208e2142c01122ad0996008914484570044770420d80220c3a104c011234d07960088ff8837b004484e411180224402041c01121f5014e008907a8097004474c404780223c0a016c0111de900ae008850c804300440104005800a17aa014c4b1099e16ba012c03b1f81008e25b873e800300040158c610006084c61f4001804a3a8c0088c690046012c01281af005615840018629094e189c24f84990946000439a853f0052)) (q (ReplayFast.packedGroup 6 0x16044b68e331cb2111c72f80af016a0c542fd808b052610a41774219843212c449c8acf1cce133c2d583f3156612243798ac30b0219a471d9081215a19cc37f8a97013203f42ee859f0b9e0afc552835706160a3c28f85a7013d09c61dc83fe843714e406786f10d3a09c20edc33d052a053c0ed81a104350e0618d9254843712c410d899716b20e042d5421b899e13a4379866903a625348408ae0843349042679103132d076e0d084b10856144c2d586f10de61bdc71986691c763ff434790ad0ce61bfc853828d013203f42ee8581058243fc0da81db164228d457880710a3e0bd42e2821a83b7087c5398b7d05ea076c10c45ab896214e427484cf177d144e2589103159e074c542442b896225344cb842b13090cf60a7829517a6144c58f81a117a6133c19e8995096613a43798669210200945ab45138656491425981a11329136e149858a885307cc00b433d932a418c56642b9816e396214ac29505722f4214ac2b92136068c0a7842917a6284c26884b1248213a456786f10dee08ec71c865d1dca2df419e8a7300e203ac07680c301320f5472c825f06720a5412c433d847613447ec802501862d6419e831b0b1a144c5d644298572053c5e98a13041e2c8215cc14f0572283c0708bba8573136c0d1814f085208ec2d785ab1d3e1bc415c45ab8476133c15c86f31c7616ac18d802513bd16ae81c851313f110a621484b10b560ae43788e392256040c58745ab83a6274a26dc14f09b6001c5078b5523a62c742d5904316f6053416a82f31add16ae5aa8acb14e201c417b8f2a89b7053c26785c109b612c42d59241099e13a43788e3923763d2c55245c1829e16be50880e1177916ae267842909b649048e98a8489b749044df44299422474c58f43fd8bf60d667d692251d9d0cd626d85b501a23a9c771414f91f6053c26c88e8829f0cd447b40f581ea053a19ac359066a068443d43f581ea3bcc7f6814f80ce053a1acc3fd113e23ec1ac88b307ea009446143fda48223e21acc35911d10fd64339217072b41848404359a42e10aa19bc32901a248fa19ac8f711f223ec25890f511d10cce1fa90f28663063c0d141978cea1d2c867903d0d69026e2d58359032e175419883fd08ea11fc422880d0826026c40f8cc706d60b2204dc09b0ba90cc619881970baa16ac214883c866317542e08359032e12cc19b83350c4605cc7a1809b083a0cc419984eb0de61bdc71d86c50dfe0e542ee85ae8b830d640cb84b3066e0cd431181730b823d0a2d7c359099a132c2d788268137026c0cb45d58b5621521fec5ab07fa0d622e8c6131f59170e2fa8cc68b570d64267819709660cdc19a90792445167e2fa90188ac7183c305802086b3065c3b78359097e21321acc335066e2144312819702e6158c3588667032e001c1ac45638b8621421accfef0fe5065e0cb878d03421dbc3d385d110a10bfe26f804b033d065e17f879305fe1d6c17f878305fe0d6423a878908f61e1c20981970eee420c2b1877e832f0bfc19681970f05162e05680b3002d0bfe17f885505fe162a1fec47b10790bfe17f83fd03421eba1fec4d10c4612c40ba8335066e1ac4378853910650bfe0d0835908ea0bfc26784b10c460cdc19a87a502ea1ac474442ff86b211fc23d84cf0962188c19b833509d21bc437986b11c760bfc0ba862f0bba0ff42618413086e167c66384cf096213a43788335066e188c35883051dba169c17f86f31c7618c42c08333080e326c1cd8dd88b3f06843ce43fd89620cd419b8623099e13a437886b102ea06843d0435987fa167c2ea85eb0962133c3128337066a16ac7a1830521b217ec25882ff09ce1bcc71d862f0bba1bdc3628331066606843af839506b21e722f6c753203d17ae1fe859f0b1706842c545d58b3e0ff43b781a10f4e174619681971055170e26c882a8b8313343b445af9022208c66388028b3f0ff42cf88548b570cdc19a817509a23d0a2cfc8510962188c19b833503421ebc2cf817509a23cf22d1c41b027a044c622459f89d621421fec7830f1a1e4c1fe86d309d50d6664f835919190b760ed82dc8b171eac3b9832d0b15158e19385628b171eac4178197819a065a2c3c0731a2d15ce14691c28ac7402c36b83fc885312fc1988337021210a487543fd89b20ccc19a85b107f5026e19883350135065e199833509b60ff40cb455b8b1a429a04dc58d0135154e2ee8cc68a9f137c800454980e20bdc0b84547831246d4093453d835a067a21fc4c3005610fa298cbcb17aa266c7548b5c8843108448341b98856121c0dc450f87ce3a2c21a404f8976013a244c32120fd008e23d871300461d0c24486d1046d0126874904703d20c2c2fd804904fd10ce26784d1141910ae19585b91db90fce875834988f60d221f3c4af009d0d2e2158b38808b01142fa8fc2841705946664207841634041038d9e841708141058ce28423362c1088db2864701047cb42b9899e12c4274428b8e321c6c7198e3b06450a16734900a801f003c2984239801e143a0c3c00f030d0826007834a83f3003c15c41b3801e0a2a045c00f011506be0078238835b003c1424111801e0822041c00f0221014e00780828097003c029402b801e012a010c00f0055005e010800f835a080c0d7800f002e0fcc03f91e8835b0f9c0d641b1865639120d6c1ad0366) (ReplayFast.packedGroup 6 0xc0208259200e158c14380f10a8e104c05887751fb21834822904701861b8c36b85a7025612a42a684c90c3e17741579165240a064c24384b10cf2405c5e242af873a121c2588a19140a278c75283ff05f61b5435282ae873b13a437986a51c7618ac50c89e31dba0bec15740b18082077c739924880d7036c8a181a101be0e7405890f1022a1d4c35d844100d63d82058c61301be450c1ef8041006a010c3ae80b10812182c2b885508c170ecc1178fae87bf049c3a9911a873b036c2df847d0342037c8a184c5016e05dc1ce90f1022a0d5435d8069093a17c42cc876501c610241ef8cc706e218741d9439d8b7e11f4345839d0cb2186c307860b1e22158c36e872504ce00340e1807f1b5e10ec3138760873b196474e80df20b2119c749839d08120e7c1d0822d1b5e1c4421d87570ec10e761f583ef01c6010c1ce90128d171cbc346868f03a61cda1b3c60d0db9036e1b3823b034205dc06d84c321e21a2c309860d0eea002c1ea8ef3030e39c4314802c8eeb07cc0a384408d17077c2d386b109a21a2c196903b1dba1d4425884af0cf63b945b6468b89a21dd4378868b09d11dd671c8e8f0ef11ac635891ed0ee1077e11d81771cee077c12f8263031a3f2412c90c7206e187a358c9ff1432279450384cd0701036e20386b10c2608ec3ba8eb50a8e002c6e9814702c1002e11d80db1e0a002c12f8263200e14bc2cd857720891ac65d4823b0d62169c3bb84d109d21bc471c8e8f1d3e1de67728b7516de03347fd477797521dc439746b184760f540ef86851d6a1ac42a391668eeb08ec0bb860d1fb20f54779833903e606243298f5b027e05823b9c4a322e60c523b8c4cf1dba147c17d89e924aa27b21b3c36721e2068420385bf01be1d7c373876b0ece184c3b7812b05da110482c846706160a4c7518371002e194c04b476f89a213a43788e39240a1ad43b6c0cd16291dae25884af16111d9e26884e90de238e47728af7078e2bb2373c9d913ae271c37389cc8ebf1d7c6a38ddd0b66281a3afc0cb1a710d9e0d0875f0ece2ea439b847b06ce0f1c58986c315b90d9e58a8b2706ce2b9a39bc9d70d86271a215c9d913ae1cdc21589ce8ed310648b9918b00411d9e2198b1916060e0456f4765802a016c02f84670ec7158c2eb918a842f089c112861b0ae215a410b86878102016c343421780123cc410b47618e2228bc3618a388ebf2ea40d086271752074c39745519f5e15448b68f6081b304fc0238508816302c406c80e28ebb184c7c6844104be051c09f86528eb7468c30f47599d26186c2a891cf08cd1d5e3ab86c303a629e23abc1d31495195e086847b0cae1392248c491046d1d5609181608ea7051c09f86ba8e93008439fc5bf08f901a6209846100d23cea39bc9cd03a627fa255c99d043e25421b5ccc706d60b3a079c4ab09be05e48fd91ff0826331c2be835501e606ca1aac60f06a91cd601e8f068e2b1c5447a472f941a27943618a188e2b21b44648ea91201165638a85948e5b106436e43e387c612a235dc6bb015e005a394d0bd10ca041c46047278bf2187a392c26304ce0104023472389a247aa388ca331352083c53641539a32341c68d815319a11c3e2c685c68e0f232c45d8e950e251c0e43c871310e51bee23d88f48df3133447746ef892a3eaa374c8ed117e1b0c473402391ea2324086890111ea008c46446e7899e0e0236ec5990b2e008235dc6bb002d1b6625884ad11e51b5e0e180210b2e4432293c23b04bd10be1f5842f07dd0e4e1c984ea80f30d7c03c85270a5a4492369c619057d0ade0bb85f3056e462c2cd46cf8006476a025c1430096011c04b46cb9d9a00d41d946c98ace15b401046c788fe11ec5c846898d122d32361c10d00451afe2098f728cbf197c07646bd86e20eb430d84668d1f12c4256868e87b30f6407145598d66153c2ac83548afb15f423e4355882606cc2b1835524711aee023873c8d6308ec0bb85471cb2097c0c68259092a119430985d68d5b08ec8e246a79d463f3473b45db8832176a347cbb703722c62346c9d103722802329c0ab0ca51a2e25884af17651a265ba8bb907ca2f12343c05f08cd0d9e26683668d03097c13385231fc10f9617983e48cff17e42958f0e8cfb17ec7864659802a002409346579db215222b2c0a50ac919560f98e5c81eb03d413e46538162005a2b2c59107a5034e06985ad0cb21592129c0a50b22094a324c4af03a5191e26680cf0b6a3fea320ce730531013e66e8e8b009d18fe27b8f908c7b16048c9428b8516171a313c4d10ca60dda310c58d0b1e2aca306c6271da5026e04d91a48bd7026c32345d5813618f22e0c09b0d8d16be04d86bc8b57026c3644541813618fa289c23d011512ee03980ec88d338b4856442b8b1a12ec81686cb0d9e38cc3a08469201510a67e980e6867b16d4067866e852b0a4c0d641db83b62f3c14a814f17a20cf42148179097e0c84881800715962d5411d8fef0ce21d1431885811cb2111c130803d062a06d414386a705ee0bcc5388b7b04723f62214c1a113250cf60ed8bcf052a2c740d0814f132612fc0038b551fde199c71990db2039086618f854083b7076c19e8295029e068410c428f899a490210cc219051e39ac37985aa851f009411d84b102f2265c4c2895f099e16c4714831b24aa41fc28f86f112fa))))) (q (q (q (ReplayFast.packedGroup 6 0x6ca079cfbf08c1039e0318059045901ae0e08226807f01ac01f81a281b708ec8048e5880f3000c117403f807e009411d80db09be01e40f5819b01ce03cc05a81ad08360e2c14b90830c1e44ec36e8e710a3103ce11d8e590162165c2b1846708ca0dbc39640e7807e01e40f580c300d6036c0798025047615c4105806d00fa06b411c838b052e186430786dd198e396404c80e70cba1bdc2748e29099e1a22105ce75047608b4117827b03da070404f847d052e00820f5c03f00f2035406b823b00d607ac8558e590162097c2cd8f8f0aee087473b41eb80f200fc203819b03d6082c79b81608417009411d8e5904be401c020816083d701e401f80db0476035c06a8407033615c4741822f00063b1c347816080f3137c0bc803f004a0f547799121033e155c09e8e730d0e16ea01fc03f01be00fc0f5909f22fa00fc84f918d0b7e01ac03c847d0816156409181fa80f300fc84f918d00d6036c0bc81eb080e066c03c861b0a9e1d5203cc06b213e3c1c8c683b5076e0dc47d78079008e11042a7835104be1d8c367816081231bfc315858d130500fe03581a303d601ac1b991b90b7e024423e83c9007e036c1bf824709be067c0a18f5f1eb63dfc7c782cf0072097c13391bd0b32158c12b841f0eb60e8410542578c3a159c2ed420b84d6364c3418d60812300fc0f580db00d6101c0d184df033e050c7bf8f5b1f1e00e430582670ada14ac1d6845f0c3d00fe01f80db00d619040d185bf08fa05e426f819f027a050c35d834f016a0244105804103f5082e12f826706220f641f140918832116c36483b2807f101c07185bf03d6036c03583732136068c29791b909be00fc12b825d007a0bfc048857f1bb23e8432d86c8807f375c2df837f048e15746c9847b1f3a082c1da83af0c3615b401f846108260d7a105c0e308be082c1cd8dca84170edc6ec861f05c214b42cd91230c5210b20fdcd591a4e059c105403f807e0d4c30541eb81b601ac0f5840b03f601ec25286131f5a0f3c22085010a9e087433f44a583f601f403d840b0ae2151c11381bf0386426c06f918d09be011c3b1877308c907ee205857121ee08b411780630386151c30983cf0a02153c2fc41eb81b615c4035837303d601ec03e84a523ba087475085470c3e13fc27984fd03f61aec8d880ef059e17e2252c0db00d607ac03e807b06e615c41138003037e070c84d81a307bf137c0cf813d0ec6011c7e3861e83d70dcc2b8822d1d2607aa1b9d121034507ae2b883b3076a101c1a6837282a712943b940db82a600940f5800100d60f7c012823b1de6426c297850901b5054e20481528817066c0d14153881607ac0a9808700d6068c0cd85bf231a427c23e85590ea9102e0f5808702a601ac20581a30336161c1c7c38f23723ebc7b0438f9b5e157430d85291f66119a0a9c1eb00d6021c34581eb010e01ac20580e32136068c1e591212372161c6e08daf0aba187430d8eb71d823e8412b8ced0d9e375c1c7807102a5161e346847f0b0d1a3648f8a5314ba013c52d439d861608f490041eb80d60e7401283df03d51a1e14c823487bf08ec84d81a309be066c35383de8c0f08ec29383390e7a070414b80168a17174c2eb861e83d73bcc0f5823b1fb20094000909b034614bc18a877309be0b9409e82990ba6118427b85050c3e3ae41108ed70c82142a1cec60709920e722a6c0cd16250e76303839d0a9a187430d85690446176c05a86868bb7099c12f86dd0616176a2a6c607073a01ac2a68201840214be8b881a28403016c7bd80810382449c113825f0b3208048de81a309be3a8c29784130eb5181e1ce806b0d1a10ae215861b0ade15a43a484190346066c303442b8856068a347c17b1c851a361ce806b0d171024320c0e30a9b02d405784a985fe068a1b9c37303450e76035839d0ade153411184a9239a182e7f1826689530e742a68c47044615a42b7861d00d6000484d81a309be44840cf81431ef6020421e82c30066131c3b48267095215e42cd45d1837e456472a454f8346066c359454d80d6102c1ce861d0ade15a42a6861b0346066c7db84668a9b0004071909b03460f2c26f9121033e3a8411281bf03823b042d28769017610f4048916a873b01ac1ce45479d263c44233439d83460e7420990830a8e066c2a786b300ca3a4c8ef90930459151e26f819f028614bc1169093044d14be26f82011d4611821cec39d0856132602c8f568857066c26f817921ee08b403180dd1d4608f41efc4631ec21dca1cec4df2242067c0a18373010200cc0e082670c9a115c765437389be067c89090f7045e08b40e18e9304021d6a15bc20719d1036e1ea8ef301b639cc7388235005905260b18d5681b708ec0ff83d5002a1902035c06b004a196c2df80db034202dc8a190cb08fa037c089915d0d7646242b180210292102408c80e282930dcc364922708cd04661b9805b08cd036e203806b049a2ea401285bf0342037c3af80db013210ac3b787670256174206dc1a100d6009420385bf01be1d7c1268ba901b6038c08c86130ece375c23d89d08233021c12686450292063408c8f5f07b60d7c35e41499a52125424986ef08c2016c7d781491f1e1d7206dc1bf1caa099c8de82b722b102c6131852f04bd01ae0bb80db034202dc262914301fa01ac11d8e5904be16042cb8599036a) (q (ReplayFast.packedGroup 6 0x82019c2271f3e08b2011c8cf1cd62182005c033004a008c2098033047600fc055861321061dd484d81a32452183426190f10622030c782800b1cb2036c0c6825f0b021b740f4915f208e03f40da82590ad2169c09582870c3e17741578cef240a12c448040ab804600cc05580d9098208ec84d81a321e2450c05b910d03be097c739924904b103660558023006600fc91491fd09d21bc471c823b0346130c87881df0b4e1ac42a6922a8157137c0bc8023082600cc05584c10afa14a41aa8296815700cc01184df034205e4209823b080e02ac1ea8e77052e09ac34286190d7e126418a85d7206e453421e8527091e0582055ce711ce63e0411d8e59088e45348e3402380660094019823b007e1b6401186e901b202ac71440d9807e1ba4011803301b2470c0a285010c2606841f1830d0a321ca404485b11ad2101c36e82951cb1036601f802303421ca426786d901b213a428f86f30b6219a4476867310c502ae37886f31d3e38ec05540f39172220406888ee80d738ec03540f19bd2129a055c70310fd025e0df90f7012e089c02e80110156174206cc6d90e0e233a04bc035237a34f2035d0051c6100ce07884130066426c0358faf2372184c7b0908308c2019c0d1849f01b101ae079803f0066025c078817d1eee01ac0d1852f02863d441ed8f8f059e1a0420f406b81e603c42df8033007e0684261806b066a42bc0f58355023105f66d7861d198e101c10540f3a13603c4019803f010e1024000809704160e3c8dc8ebb00ce0dcc06cd0f101b1025e21d809681e300cc07981a301e23ebc8a391b881e305f407981a309be00fc01986d901e206cc7bb852f02863d447c7841f0d02186c12b41b3807e00cc36c80f10b7e36bc1058407073e11f48d086c882fb00fc01986d901e2021c46a8409041633cc0bdc551237103ce84d803f00661b6407885bf0342037c0358335098a450c05b80f302f605f47d791b91ec204fc3a990cb0d9505f66d7841f215e46fc00182b306e2196c8c482e505bd05ee30d86c904ae196c19140f38db20d4491488d509d6012c3788e391c663b8c80e88ee81e322144489219017716cc1974097910a074c448406b8e7e0cd2025c87103a62202019c0330096025c035804b07b2129204bc0df0c26066c8e182ef0a020c2c149806303e245d40be406b80d61324025406b809600cc1ec842a809700cc025806b012e01f43098352812f00cc025806b0ae2184c11781c106a501ae0258033012e01ec03e806b0096025c019807d00f61aec20d817b00360adc254800d22863a74078918b042e070c12c856308ce11941d09014812f00cc02580bb0b7e11f41af8e930eb208bc1d981c3056e0d342b180970736119a05dd087009700cc02580bb224207bc0798081034600d48a140f383e2184c1a980b5038208bc30e85da8177012c01980bb0442017404082b7006a450c10040bb80961d640258033045e070c0e08e930b7e11f42b191b700d71aec00685471d3a108a025c03300961064112822d0382186c3a982ee809700cc02580bb0ad200cc02580bb0b7e01ac040805f05c902ee05d82230c3a186c15b85da817716fc23e822700d606fc04080130952450c32c83550366187a025c22d0ad216fc11682250386186c0df8409007e00cc07992290346450c07e8337017611fc02540bb88fe02ea19bc8ab11a621d419b88da806700fc0198335a3fa0d440e983348833184c7c682ef08323bb21efc571045d0d464388339915e43d445c433591de220419a88e485cb183c2af40bb9b5a3512025c8a710e2205c4544033834200cc0cd804b0c263eb48e1844106160a4c203909f1e0e048412f821d02c1012e01981a102f2012c006909f1e0e098c12f80b11caa0ce412c404b806608f406e805900c6039c84382250c3615a42b781bf01e500ce26f8179033e448409e81430066012c05d84570b36141427e918b053206fc75091528177137c0cf8143027a011c8908179088e09840df82e48097137c0cf8143027a44840d0817908be02ec22b859b0a0a13f42bc918b1d66012c14c85711da20d4205dc4df033e116c0a1813d008e44840d08179088e098c13083150176070c0df85d3024214cc1ef40338382153c3ac8ea1045e13cc019860a8a9f0704112806b006615bc305454d9d3e1dc2296ced9242114ae4f8852b13ed0ce67ef8298852b02d411d909b056e068c14a831486230f54779833903e60c420c3cef303e6061a1f1c1f507c514ae4f3900a84d708ec135452984760f5415b819f0286181c0ff4519a242051413d82ee898f07cc77942d189660b42253cf5f1f1e0b0a21ac9ff210a2dba216c15b1b0d10660e08dee87c71854177417d8dba05f21ecc1a101bd0ede5d9843516bd0ebe0dc8a1886a71d4c1a9435f801207041af439b8342450c7988e9d1e2a019c80d435f845e08942b58ea086a70bbc176829303de1aea1a8c36f08b6193400180ba856f02d415b42e585ca1dcc23040978952068c11e809709be395425382e51eb90c4689081a305c3194c0c480fb827e03ea15bc0af016e12a20bec04703f102ee26380bb02fa3dd214bc68508c909ae72c873504c10976065854c84230844065876c8423281c06789d8801b006c006918d05fd03ce0bc84df0ed203cc232420b9e163702103c2b7040e08420f5ccc708fa) (ReplayFast.packedGroup 6 0x168406981e3041224d2069c103127901be25784cf08ea139c3788e331fd21bcc33480a301a612f40279063030603f4554859f158d011e25784e70de619a41af835d00de216c06488a280470ccc2678475095e138c3788e331fd21bcc02382e5004609ac4b88025071d09ae26784af09c61bc47198e8f0de6013c012826a85cb12bc1728337009e074c57a433783a6250a172c1d31151011e267833308ea12bc27186f11d1e38cc3798371008e0094172826b04122622135c4cf095e08241c0895a807b009411d8179088e39641358261062a0f2c8a68295007a3e3c1fa8121080e0582172c4cf095e013c28782091695011e1998371099e11d425784e30de238cc0d182e5008e0cdc255404782f20a348c4918b00a6166c7d681410276111c906839d223a011a19bc4cf08ea12bc27186f31c76074c19b42e5899e12bc27186f30cd2028c25e804f030603f4172859f03a62c62172c1d305c90dc62678475095e138c379839f004a0dc4435838110bd0e7e2678475095e138c379839f074a074c45b43a59c76156a1cfc1d310b90e3e027850f165d0dc61c28e6b118d0cfe1318267061608f40e0808b05d90cce01881da861b2bc477289d2860b06fc2e8846f0585093e1868a18841318941dd85b11cbe402c1fd844f060a1a420f5c32d080906461948404827f184c0bb8209051a196c7d68775046a008409f81af226e064400b82bd04821b3a0d9c5b1039500c60d9800b006207ac4728ab90342260c8818bb283d706cc01881a103d5080603882f502dd07ae26781eb23fe13a437986690de238cc00582012482418c4c0420181d22ac42b98de7153d07ae100924111c506ce0d9800b006227fc55c84d124822eca0d9c00b0062133c0d989b9248227f20d9c031099e06cc92081eb01c22e820f5c8df23fa43d20d9c00b0402038455841a5921a3fbc4ee412f836e093a074c39f126500660a2801881533be413b869e806302a40d080308153002c2d080bf015203a4081c0a50b2234b2074c00b0152002c018818f095e06cc1c784cf07ce1bcc33486cd01d2040c097893d08a6028c16884bd07a22b1c07e834120f904be1f386f11c66133c005804f0856379c49a410387ce1bc4719800b0b1a2aa46f3848e81d30f9c37986690de238cc267800b09be12bc0a28573009211040698535074902a605480e90206133c0a881eb1201040e0f1833310d503a642d88a3114a133c24440d399ba114a037c85b1fde2252018c031001601bc4e28881014a07ac50c406f8366002c08184af099e13a437b871d0cba1bcc366869504d204bc052905f0b22094407684bb205a0f4c07485c70b96145c03783bd01a504be00584af099e13a43788e331386495417d900b1375040e25784cf09d21bcc71d91e4806300c40d9800b020612bc268833f09d1040e26884af09d21bcc71d835480630dc425784d109d21bc471c869b018a38cc35a812d025e433c77286f70e3a197437986cd0d2a110c08180a520be16441e885cb04a212ec27781a5006217aa081c4af09a213a43788e390206002c25784d109d21bc471990cf0bf638e435a812b1dca2a847d6843b07022afa1b8c00b09a212bc27486f11c66407c1b8449983d23f6414182431f1a18542dd433f8de238e42688ee50de61b34257833f16ea10f41dd8564867f1bdc38e865d0de61b3424c80a520be164481680e90b8e299c06185a7067d126637b865d0de23a3c71c8ac1019a3fec0c985a7025644c451681e922c643a20bec59102f9123e2c68abe868b07a482382eb02560d147f6448b935a078c4cf445b9ebe123222bc9b503c627b221ec43d155510ee21d8a9c871313441c444539fde43b454d443da1ea2a8221dd0f5152510ae0f1892e88470e044b242198b6a0862166c4cf059a18d220dc1a11431106685690ed15a90e2623d838887c719a40f343a590b6245c49b865712590e6e17a82dc83670e6c3b581b307362c2c0d9839b07c60e9445643e38366002c1cd8a7f115a251c8328b00874b06844e683c716010e6e1cd84b103662ecc25891fd03722e82042c085034d0e7e7f78a90873706cc20381d30b7e2e8c2da8ddc86e72b6c7f7894685bf068444041b3895e0b7c1b981b3014a07ac2c88b27246a2c4a0f5c4af03d506ce16f800b03650dce16f800b095e110c4498a890f96399c2c6892b1516133c1f3925507021bc437982fb14f638e471d90d71dba093477885cd0b5216b454185e30b5e1cac30491bb06e50b7e257864905be189c1c787091432114c0d0899c871f002c56a89c51cce068449f42df8c92002c48088a505be49040d09228871b06848f24373834226c20d9c1b3116d0dc644d81e311d90d7627586f30cd20d721afc8970dda233a1aed0ed0dda21aa1aac901205e22921a9ca19205e27121a8c4cd099e281a19bc55b0702250219ac47f17150cbe26884af210a2e0c1c08b3086473ff448a4311943245044f2430da10a2e0a172c51d15c905460a8886d014e229216fc86d08a62292079c21101e50ade236838c855f11c42a542978016076a14ac23b1fb1095e19383a484930c841ae42218c4609220cac46d0329085e23a864a8403002c44c41b3912622b40d988b883d7078c817859309163f920efc073072506ce26781e282fb163456a4119834e2eca06cc8af0b6623ba055c65b0be6))) (q (q (ReplayFast.packedGroup 6 0xa5c2658475070641fc74286f30dee16042ee86690d8a42b4339809901fa173c1608341069a299c03a8b8a860b301c379866902fe43ac035830486bb17d40694349853e0d245e6435583b6132c5e38c0720d21bcc1f188f286a700445a1434388fe139a19bc4cf09210cce5868b19051e2a0a11ec23d0e790cbe2fa8117882e045c380431192a22a248328b128613133c37c43059592441c4c842e9933a14e44c542e5927e3fa4497429f933a2b548358900826b17d409a427584220adc1c18aff163244244a8426b96be06e45a5425592e22d9c8848b7884a7170c5c4425182564842127caef0b862ba2108c47f09d5082618d8623053d07264e081c913c103be0778ef6801300240904201a1a2379a0f1c5bf1b9107761218e7a839306dc4d541ab87da0fbc1ab83c5002d06a61858291037906960db8a4e832315bc0e1822e830f06a40d586ae82fb07a4029916e823304641ba416f9fee120c7934119868615547518282820b0dbc1d9409186360c2201ec6d121b900c60388392800b00c4008803d175a05f45b78475176612c421a81a1176612c40a886f31c76046455c86f50cca19a437886a9026e11d4265881d130602442488673215a429c0b785dd01fa041404c85810b12160c5a282c11cb2298458580a3073617fc302800482fb00c4008803d175a2ecc25881510de619a471d8119157205f44ff81a1130602443398fef0bba03f480c8b4482fb12c40a886f31c761bc471c84750266437c0c8825505f62c2c06186310b0239ac22381871305011e23a84cf064e180c023848521b103a673081a6807b00f407491fe807b00f4074c1a102f900f6018801103b605443788e331fd21bcc71d8669007a25a45b690ad0d6e429c10f8099153e160472c8aea807b0044018817d03b6054437986690de238cc01e89811fde072410f8b43004a2c2201ec01102a21bcc71d86f11c6605e4267821f034e00f406489330222251a01ece3b0022069c334803101d20dcc01e8e6b0b02256418d907e82fb0044018817d096247b45d58133039616c45d0417d82fa0ccc0f5801102a21bc4719821f139a27f43798e3b034e26e411d8fe913d21bdc32e8177099e00c4012887713ba0c6c83f8581088e061c18a80c3052644c47b58049134d05f68ff801103ba05f40f5815113fa1bc43798e330cd23fa40d280c913d107768ff84cf002200c44be8bab13f212445d281dd03c63fbc3398b3f01fa05640b2859f029a35ba0f1c4cf20c107761908479005216cc31082751609011e7f48137008d072655b905511c506fe36781838482005a0bec98303d62432069c179051a40643a682bd23164624367805301a505be17981dc82a3132c1c8413b8d1e005a081c28d037e0aec319900281a7144c7d640bf814a16442e582511e1203b204bc6ad04720a52037cf152236049a011c28d231205e48c580531f5a04ec0a0812b1d9e080c038816b01fa406415d85f505d20724283920c802300c4008806f03b6008c04b81a1095e11d426584e50de638ec34a835302fa101418182fb0c62094c56a4097804600c40ed8475099612bc39d8354804700c403781db08ea132c25784e70de61bdc71d871d0046040c01280bf02a2068425780d3049e163431585cb0bba158404b4151895e132c23a84e70dea19940518af7032206844f740bf804a00c40ed84cb08ea139c37b865d02ee0a340d091892316014c7d68ecf00ce3c5c0a59021017e08448984103834211d425784cb09ce040c3798e3b065e0c42081c1a1020612bc265847509ce1bcc71d86f11c720c44887908b0186054414a8ae707022c9a0a8ca4b070229e2081c1a100e212bc265847509ce1bd433286f31c760c44202813305f605bc17b925516bd008e257803100de076c01184cb07022402069c9af210a294205fca3b032226ba051c1370401008e46481a1004501be018806f02a2028c4cb893f0996078c4ce40a383b60e0c3798669083101be03784af052e132c23a84e50de21bcc37b8e8f0cd2197405f80250146254c323898a8147028c25e8cdd021241bc53c8bcd0bea0c1205fc6f30cd202fc211899c817f33741db406f806221b40a783830de638ec2ad8900804722040c880251171004600880228097043410b40478c061b82008c1a10096011c01881db095e133c23a84e70de238cc7f486f50cca07ac0bb845703a601bc05f828d046a06bc80c874d057a03f43678241002207cc81282eb0256014c0b581c700e2122a05fc4af09ce1bdc32e86f30d2a02fc4e189e3014a417c18b86fd0916094c06182311fb102fe0f18381136501be4d881e313ad012e0d080470062076c25784cf08ea139c3788e331fd207ac025802500de27b41c089da80df009425784cf0062076c23a84e70de23a3c71986f303d601bc1048a0480df12bc267803103b611d427386f70cba1bcc71d86f11c6607ac81c838105f618ec2d383d522be030c89889a2809700c40ed84af099e11d427386f11c663fa40f5804b03a62722025c03103b612bc267847509ce1bcc71d81eb02ee074c4eb86e70b1a0a34315918b2312177402983871f5a42cc7674047895e133c01881db08ea139c3798e3b03d60e3401881db095e07ac26781a1095e21fc0258381004a21ca011c333095e133c23a84e70de238cc7f486f31d1e008c05f804700de) (ReplayFast.packedGroup 6 0x9340cb421f8176286210bc1a71359081e25884ad02260c4c5e641fd81a2032c476419988f626f20cbc4b10966244a0bdca05075e21fa0a9c4b1095a282a09ad05d1dc5044e25884ad176d032623a80c88207103c099847b095a13440ba84e523de1bc437983071c721b7c34883012115008e011800d138e2b9c57284b121ea2b72064c13521cd008e00681130206054c23d847f08ea0014081802309a20a5c0ed80e502f6093c0cb80c903bd05ee23d847f07d219d419985f509820924663894482a7008c25884d109ce42140bd8af702a607ac14b417b8de61bc414680c91fb6254a011cb2712a212cc011410389a200140bd810308ea11ec0ed8297049a490454141038962134427390850de61bd436d866503320a5c8859143026607ac07e816b163622e457b8071020628ea0ccc4d10962139c3788e3901ca0cb486c86b50bf604ac7d6924114f905ee2688b2702f61bc411b82751632093458f417b9c720fa40cc8af482272764267800513ae12c4089890509222744260817b1c52273a0bdc4cf0922274437886f31c720324124830d008e2722089c4cf13ae05dc92089b1052e442c8a180b7008e274407e81131392085c14685dd23120af48c582590d9e014c392833b1f19054e25884d1210a139c0a98a7d0e621bca0a9c90512a210944a141359d361452072ca8b24822c9a069c4b1095a2c62011d0f516250036006802301a6004456d40d3801a008c4538ae7099e2b94258924109d229ec37986f703420a5c33486c5128211d477e804709123a1433990ad15be2b5c2c085dd01fa026488285cf15b20d040398075072e28bc2e282cd0bf60cfa011c00d000a008c45c88b70962034c449800b0342076c42e8151008e1bcc06488a881a722dc25881a7063e1d0c32886d1034221740c2815101ca03f409a814e804706840a9829708ea13ac37986f50db619940bd84b300d611d4593804715ea008c0698a390bea040c58c417b88ea254c4a880470962250c01180d3123217d4081894a82a7054c23a847f08f6076c2b981df096605ec71481fd040e170c57c4207a2062a0a0fec2531631077e4a9892b0bfa25420a9c15309d61bcc334906b151203240bdc6f10de638cc334906b151629f46f38a8082a72544042892a81cb22c419b88b880bb176414c4037851e22fa00ec963248224b2006c01d001a068414b800504d612c40a886f10de638cc3348e3b01ca017433990eb0dfe03f42ee817b0372033c5a9910502a600da0bdc1d31699054e23f84eb0de238cc0ef805c806f485401b405d843e232201bc1d31679003600e81a104d616fc002815302f600dc02e822f00fa003411381fd040e0eb41be8e9309be184c89081452106187c78c8f3b209a464a103c37f003a0d340448d931c4e37ec7128d670a76140a0fec3a709d61bc43798e330cd238ec07283f306be19cc0fe80fd1d2d039610f8964801b0074006405d896210241c1847f09d61bcc71d822f044e01740408f5900720fb42c08631214e0c7c496403783420074135815302f612c42df80050a36081c1ba838d00da00dc10e904b0c3e44142fd81fd08f636b467388c9153a03944b2438d876608b41be8e93059e470c3098eaf079d0dd628d808920ea3f3c91c42078a3610241c18207006e4744040922107d9081e0468ea30459003623d847503fa076c0068121059d07f64ae8a95168e10e4460417b803a15c4204838308fe375a0a9c01d034200140a9838d02f63f540dd808700ba43f40fe807f1ebe3cd427f84f309fa00e42ce919305921c9a0bdc41f1f2636ba0a9c1530c3605ec7d7908d03b6019c23a81e082a700740d083750c3618747eb80050b7e081c0438f7707460ea41d590fd0ada34ec1f684750b3a15ec0ed84df2242054c2304207800a081c0fd847f08ea02241c18cc703b50e364438a41123610e450d426b84d6231a1c1c8bd166606e459e438189ea09121bac887148206e45254363838e17da1afd0ad214e026431e4321810a24ba182d1fb02a204dc37886f30dbe38ec86a8865113a1adc479430187ee0c0216ec89b0d6e23b20b9c47309c500760b9801c806311ec042401d834200c416e800b003a06e4182401d800a007423f83210b8625d2190d1fb03a50b7601881db043711d400e40318062002c0d0893f10da267419e82dc806306840ed8475099621b44ce84b102a21bc437b8e8f0cba262c0678031125216d41b180eb043625ec03681d9210d0c16435885b01d303a410f42f590d6069c42d42dd8342262a0f3c6691c760b745e681e715a90b762598321092218c42c78ac882e705cc1af42c18df611d4160417382e60012160c1db08fe170c46e4173860a05cc7f887510da212cc7144173899a12cc0b989010c460c84248828f0b6a38a483f88f5114a1bc43798581052e3a3c35486691c7611d485686730c5e026407e85dd0be20b0480c83b9112223447a183fb05ea04dc22782dc860b12cc71486f70e3a19743798e3b0cd21bc474781b9019e10e41e484cd06ea0a5c23a85b522621a4c37e840107fe134c2e4809907720efc2c085111e4217c438683050b290dd62598ad50642124423486730c6218bc3498ac9013203f42c085dd155e0d342e7435f86be00121b9c5ab0b8210441e08f4286e312cc0e9435f8966074c5e288ef0642440c1f98ac11772)) (q (ReplayFast.packedGroup 6 0xa6c0518033023a17d4009830b005a00e40d6809f1ce206a201cc5f50dd500b6148830b023a00e40d6809f04fa0b04738802d2442461201cc357023e456c2e740138536028c019811d002617d48a780390432187a009c5f5049e06b417f8013058101160f68569045900ce0198004807314948a740338536028c01981a10ae60a340bc8111046a06bc80c82bd0e9a03040918003058e3eb4054900f00360c0430d8d291f2a02e41d990528067068401c803323f60a6c0518025099611d4055815101321bcc07785dd00f2011406180d70336102403d8dfb1b0e056c68b80d50101011614d80a3008a373c03e861f01aa02043f281051ba503560e291d680fb1144111827480f347ec0a886f31c76132c22182f5027a0d540f386031dfa232a022ce3b0cd20a6c0518025010e373c022403983420a6c051803901ae0354061803308ea05e427580250de601ec2b8807900fa0b5c11a80ef0bba0afc15e86cf058e09e46cd40ef9c76132c078804701de233c44b86b705e901ee23a84eb0dee19743798e3b0cd2132c1219131008b0bd40f382dd0b620c3201cc1a1006611d414d80a302f200948fd81510de238cc055809904a601142fd8619007204f46e7807d00f60b5c11a82bd043a39ec141413da3f605443798e3b060a233c0d388968073186c2218301007234c484a810586161b4a022c29b014600cc01280ab0132094c8fd81510de638ec33486f11c6611d42658179008a15c430f86450bba17bc082807d00f60b5c11a802103da0a0c2d380f1008e3afc07782fb060e0bd2078ce3b23f60d240f39233127d03be8fd81510de61b6c3348475011a41ac1c140aba3f605443798475066e0e3c04680470692024e042893e811b0c844b84045804a110c19d819f0602191402280391a624254185848c808b1274249849b0c3a159c8a8914f2426083473f81ff2442024c80a403999e60ecc1da838d07c2373a019c29b0146076c10f84df052e03c400080390c1e186c01980d703360de4055840908c60b2c24a84a101023d64135403381e200e430d86190536028c0ed821f23f60a5c8b88143027a0114019808d23b208ba046c29b014645c47b8860f0cb6071c7e1821d0ac608341788fb90b4e10240468dd70d8e11ec28f8b6280730a6c05181db043e0a5c01c80d70336119c7518eb7006602ae14d80a30812066c0618001010e090c0b0820b056606ea01cc0010536028c0ed821f0cb6137c14b817922e2050c09e80450072187c2b4856f041a008413e828107863b5c7c18409058611847a38495085d00e632d85f30c3a0a6401981ed015608341158fb9056a3e0c117846101023d6401c9192808b07fc0c182c106160a6467c9053008a03bc15d42c183fe060c185874c81e30a6c05181db02f203c42b882c101aa035c03c807d035a0b5c1c582350c3213c42b142c181e215c40ed829b0146087c26f817922e204f4160861908be1174168807d05fe048c12091af05850b4611783b3076a000c1ee83d68583076c14d80a301e215c4101821f0cb6191430f810500da01f417f824104a641cc13e80990b4e08741688dd708f647ec16042d18b4e01b414d80a3043e47ec12583a7063e11ec160c2d10582147c46542d1a3f6197c2748e29099e2ee2082c179045e0dd40018eaf045503c60ed829b0146087c26f8297020a183c30c861b01e20b4406191331b5e090e1af832304860ca483283f314550b468b88143027a117c0c1834f0765041632d821f09be05e4322838b020a030c0cd81ad08ca119c3779059069e128c1b78e8d0456484c0108e7f09da0fc47da824b013236bc1af83230486133416883288487387c51141058716191432d9171028607fc0c1830b048608341a7845b0d9204120c1c18303fd0d561aa88a286030df41808282866f38ec3349217066e0bd21c7c6f30cd21bc471984b320aa42b45548fe915a9082e06b8179062a116c13b820a871b22247f488908707350c551437583da15ac116435f924e24841478916867700940d084b50fae03d618580f480f301e41654337a15a48bc4514333878a0bfa194ca6d051e2892191c88f11160fcc42c42cb81ae03540bc822f059608b218fcddf1b9a37442908d94861b485c76e851f05f62184183ce4111950b2e13b81c505950c0613e8e731ce21554106429985e2073213ad15904f909ae01c83ea84a7090439e424f8826190a10fc5a3219606b423582fe843313dc2798616832f109c66d40a381a2008c051847506521152051c00d00460344051828d08ea110c10c859f21de0d640cb85fb02a2087c67383230de50866146800508ea110c0a98151043e1bc43798ffd1c66086412791cb1229093e146918902ee450c8c5805306b108660a886f31c7602ec0d389c4817705443788e332395028e002800d0046034410384b102a21bcc71d8475014602ec0d389c5221601ac48a420793da011c50c40a388ea054c0a8821f01761bcc37a8a0d13de1b6c71d86651dfa069c48a89c5228602dc44080fd0146413c4d785dd0ba103ce0d389bc81d3069c4da401187920042068c1db01d2008c00681a3049a081c06886270df60c4c23d88e681a30ca48f3905701a203cc06c84788333271410c8a0681d3008c0068249049e068c005824d04a602ec074819884a7283401889c4849f074c50c424982a6) (ReplayFast.packedGroup 6 0x3c142f840bb89a2003411b81990de229e471c834480fb11d427586f11c72068450c90e7178900f60bb823b0c1a450c05b8e5903fa097c05881f5000601040de81d51cee1a3c7b590a5208d008e87a88be801b008c00680bb000a05ec06c807d0732420414b81db0cd20c4437986c3042214e401e80d280fb02ec0bd89510962008c006831b129214e43798e3b0c5e17743788e330d86252c4a980050b7e077c2d88e5f1bce0a5c23e85fb128611d4792807d0812389a06cc0e5096604d42678023001a420433486f309ce11fc1cc80050176036445b814f06d622aa072c17b01762172069c0bb01a638a458640d98176008c00688b70d8622c205dc0e5017605ec08284b103a502ee0bd80e50656008c00680bb01b20a5c187874b0cd238ec84082f48177485c05d410583720dc44c440d98b720362072c023001a001407286c3063604d40bd8105052e076c0e281ed21020dac33486f3042214e45c541ed89620014174898b0de61bdc0678e3b0cba1a4c317855312f507160608990820b1b0c1cc8105132104d6011800d01ca05ec09a84b1000a0c2443683992102076c334836b0de60d0c46e4135804604d4006417b8342008a088c111052e229209ac6c311e9040e14b810281cb008c0d0800d133a12cc84086690de60392082c00509960e6423a898b09d6033c2da86f10dfa134c74780990b0207b2081cad520ca2f12072ce29178903464898399142100f61b58af8804703940118297007a133c06889b12482275a068c1d3096205ea01ec023052e03940828a1880470344002803d01ca132c081821b00460e6423a810f120a13ac4e486f30dea38ec33289d709620c6c92086311362160405b914301fa04542a489a1221a099c392830b047e070c09a410381ca040c00989e4820703940688005007a0e6423a891509d61bcc37a86a51c76199450c810309620c6c31889c50b0202dc8a180fd022a15244d7910d04ce1c94185823f036a070c09a903113dd04d60f7805305d5034601e80e501a2071401189d10d86275a068c13501a2039439741358026039409a815303a6008c4eb811313a107160e981b9095a280209aca0d13ca044c50c403da45203944388881203a1d2c71d803d052e21bc0d3887e807b039491488711102407401e875081cb039419681ff026a03841038297038a12c458941c58e4607142a28a80840f01dc072c1ff09a2081c14b80e4840f07fc09a8b270962032458a41ff826a474c09a83770cf2193c06584d10c4e083c24390a9178904d609a8339096222da09ac1350626074c25888ec826b04d414b88a504e623ba09ac475026a23ba0e2c25d038902560cf808f012900de44a8037118d07f611d8e5921360d9a0f6c5f10b6a09c20f3c0cd085218da0b9c4750a5a05ca0e3cf291fba06320b9c4cb02e507160fe88b6837f19ac33285488377125c2f8414b80b6052a0d8c5dd035506be59883e913c906ae18b81b705ee0ac20d4c4c1035505f627b817c81f3008c57140d18536034202ec0f900b9067e057823c833312b432b418383360fd20b0c5b10509050e485887520ca27c2078c0f1114904f69208b50824727d42fe89f6823f34ac6f0411d93da379c502411793c606dc4d640c7818e1752089c2f9056d0446477828f120104160cc89d88207069c50c40f592e21c4c4b540f1a1ea226a077c957117a41ac54740d7927e49044ce40d58b6606c2060cac920ca2ee2055c9651fd22552054ccc90e71028e2d882cc805b38ec05186b70059028e0d38970813f27b450c8fe9142102362c5818c80fb1b2430f4079a482263a019cec3131100c62688350805b233c8318aa88027004c14d80250145007e81f817080270014019803103b611d4016801300f212c40f5840502a2421417d86f10de61b7c71d81a70c5e177400f90ef112e0324550401f826601f480c8ac9003e0d6203ecaa302062a8203cc0330062076c23a802d02fe01e420e911921de026427586f10dee38e432e83e904aa12ec4674079826611d403c84ad09d61bc471c86b5179901e609984750536028c0bb801303d6054484286f10dbe2e0c1468235179a06bc86a83fd203100c6019802d0536028c126813f006212c40268545087900c601884ad0db22f340708112806301345c190f516e500b601990cb00260a6c0518079096200c40ed81510de21bcc71986df1c76069c01680e91fd22712016c4cb02ee0a348778235005a03ca018c4b100260a6c051824d027e00c44e289b50a3e16c44dd4031a48200c42194079a196004c14d80a300fa2844265847509d61bc436f8079142205dc14690ef046a282c016c1af203200b41c383590482005c2fd8e51204901f6009829b014604fc1248a1913da147c2d88a0480f70fa45b94079840e284201cc217133d00ce00981a2805b0a3477c80030579004e14d80a3004a00140d080330bea0a6c051832f005a00cc14d80a3065e00e403c81db002601ec046830b093a027c7388e7f0be2026423a807d09d5023601c81ad00f603d429e407d8de638ec3348475066e0e3c0468047053e069c49f407b807217d40bc8363046a0afc15e859d0d9e090405c80170be244fc24e85bb0a7a438c02240798bea05e426f85c3022e00040d683331d89004e019829b014617d408e8013005b05e4146826d20320af43a681be8027)))) (q (q (ReplayFast.packedGroup 6 0x111c00f4023801e21ac489832d0065007e01f81a2803300c42678385001e47ec01884cf09ce1bcc71d86f11c66006407a8fe9052e012c00791fb099e139c3788e331fd20a5c19390d905121bd433286f30d4a0da4435893d021a0bcc18b8549003e0ec4155892700da25e40da83de8033003c8fd8031099e139c3798669210200c4267800f00460a5c025802303b6003c8fd8031099e139c37a86650de638ec006836910d604342a48927208600642104023801e47ec0188089099e139c3798e3b0de238e4002800d0046263c222831b005218bc48785810bba138401f804b80f224da01fc1790476396418a80b5015e0a4c0d684c7002d008e221800f23f6133c27386f50cca1bc436f8e331c7200341b4840f10d6111408680d10a92008c01cc049204e3c32018c031001e1c541cc8297070a13345e286c3018100c600789910d862672011c00f1246044c493400f834200c40078013000a0034011804b099e00e4258800f002600fa025c0310962003c0098005001a2794268854509d22a74378800b1c7200f40d7403f83d60f1c14b8545152500e692089b3052e002c023803d13b5008e01884b1001e004c464802310e500c60078013007e00e4018403f801e004c463403993c603845a54031801e004c5af400f8062133c002803f09621b0c18d800f08ea11fc0ed8297034200e402584e90de638ec31785dd198e048c4db404ba48226f201cc00f08ea0a5c01f8031099e00e42589241009a10f201cc00f08ea0a5c00281db007e12c405d8031099e003401c809b1d1100e616284b1078e133c92080e4801f00fc18d86c3096202ec01884cf000a131400684e700521bc437986f50b0238cc71d8665057218bc2ee85e50bbe003c01c81db0342004407980e9198e0c9c29590d900e6007c07e8e3e8023133c27386f11c6638e4312801102ea0cb4761869b0d6a40ec8678187018a04b42a1857506e500e6007800d000a00fc18d80310052160415c84cf0962139c3798e3b0de238e40878445034203a2007c03f063612c401884cf09ce1bcc71d862f0bba003400280290b020ae4262803903b61dd403b804b198e38fc0078409022a02b40d44077806200fc00684b1099e139c7a586f0807300c401f800d000a0c6c0148581057212c426784e70de638ec31785dd0de238e40098445009601dc920803880ef0ae4262834d220a125c38b83f080730034002803f0062133c25884e70de638ec18d80290b020ae405d86f11c7211140d0862f0dea199471984c5002626dc03980d9025601240e38039010e0bdc2a482a919c1012e36181a101e500fe0258005007e11d40ed81a1052e11fc05d803100f601dc4e189ed140a27d418b82f30512027c6f34077800a038403b8b73157e2e2433a82f305120c5c35280c8813f1d1c064407b8096001401f847503b6068414b847f017600c42628013001a184c3ba80d303a242bc03d89c3135a045c17b807119c101ee070809b157e2e2453286a3059e331c07e81b0807f02ec01884eb0de238e4719803f0342047403bc0e100f500fe05d84eb0de2012c0188013000a00340d08077007e026c309877501a6027a03bc00d000a068427586f11c6600c4267801303b600f403b809f0092281472f85fb0ffa475204fc9c303a226b408b82f71b3d026e7198e39098a1a6c35a903b219e030c09585a70bf611ac32a802b01f60232025c0bb0096068423d8031176e0384505404b834203c401884eb0de238cc08e80bb09d6012c01f80f10062133c00284c5002600343ba8a0b02a628140868199135a48d424c809b0b021b8c782851b07e1026e37a86650de238cc02481e9025643e4112404b81e200c40ed810f13da02ec078803103b6043c0068005002613ac3788e33013e270c26782691416054c502810d009606540cc92350bd2178430089ad0b0a01240f4809b064a3c546a9409f807a027a078c0bb00620cb476184eb0de238e41f484cf001a2dcc5db904303322992072c4cf001a2aec55081992086288a05dc0e508ea068414b80f1096200c42fe80ba81e30014072847503b6068414b847f0062003407888db114621fc47682cf198e16c480f80fd0bba072c3a581310d4a233c0d59043111d03c6072847b11e503960188005001a039418d80290b020ae40d084cf0962139c3798e3b034e02ea072c1a1006221fc2f688ec81930b3c8aa8cc6817703c4437407d87f60d8412b403180fa0c6c36184b1000a02ec07280c903b60a5c0d08105006213a43798e3b0c5e1774663924124362aac84289c481930c6c25884cb02a21bcc71d86310b02490400680050572068406440e5817601f425888d1022211d484282de817701f418d86c30962001400680bb01ca076c14b81a1020a00c427486f31c7618bc2ee8cc7081249040028cc7098a486c5578e3f00e61dd408d83f8820b2b24219924081cb12c40098005001a110c265803d03424904064c9c501922b0206cc07302e60a9c0b540bb822212c40098005001a110c0a8803d0de616dc452407d920201f45c1841b05120bcc00284c507d20e2433a8e39179a1a94378821109d62e7423a834d052e076c83b8ad5198e03f418b82ac80fb00142628013001a01f414b81db15aa06843098775143202ec5e680d314f2071c85782f700e206dc67040d3a08a12647388e7f0dc6) (q (ReplayFast.packedGroup 6 0x1a82111c0050ffd087e00288cc843b001445a421b800a2a1a10cc00513a9085e0028b22842300145d7420f800a2662106c005173d082e00288e0840f001424041ff800a2bca0fbc00512dd07d60028b2c83df00145b541ed800a2d920f5c00516fd077e0028b8083a7001447841d1800a2e9a0e4c0051411071e0028b76838b001458b41c1800a2f220dec005179506e60028aca836300145c941af800a264a0d6c005179d06ae00289f28353001448841a7800a27ea0d2c00513d5066600289e0832b001443e4187800a2a620c1c005168105ee00288c482e700145a74171800a2d6a0b6c00516b9054e00288a082a30014553414f800a2b420a1c005138104f60028abc826b001455a412d800a2b12091c005148d04860028a36823f0014514411d800a26aa08dc005149d045e0028a74822b001449d4113800a266a088c00512ed0416002878a820700144bf40f5800a2582079c005131903c6002886881df001453b40e9800a29aa072c005124903660028a5e81af001444640d3800a2f02068c005130d03160028bb4818300145b840bb800a298a05cc00511d502d600288fc815f001458340ad800a253a055c0051621028e0028a02813f00145a4409b800a285204bc0051731024e0028a16811f00145d84089800a2f52042c00511fd020e0028b2480f700145694079800a2e6a03bc005170d01d60028b8480bb001446c4059800a2ce2027c00515f901360028aac80970c74132404780b244d2017c02f005a457a01bcdd3010100be0178097052a3c1403080e70063186c823402fa2be0a540f4823b011e0f2c8a68f07215607e40e08f810a4608a2016c23b232a3962014c005141e285c8e589d4804f00148d68a16804700144bb8ea9171d007e0028a9915a21c4c562401d800a2f048d58b48803300140e44013800a231400988fc800f001400340138e2623c2008c005034a2a9a007c00517850036309919a800b004c002400b888e00fa002c01f0046001400c801d009e133c25880110016003c006910309d2122454886f30dee16043348e3b0cba1b1433990ad0dfe03f404c85dd0b9e0d041a680ef08fe01cc03a83971436171434982cd0a3e030c2fd91d51519007e002801f0031007600280190016007c01b40058046133c00c84b10016003c006885f003a0a5c00290b709d211d402389070dee25540bc865d0051008e00c800b001e23244b29103153a007e14b8475003d0066005800f001a008c2598019099e231c1a9906309d22a6c37b8297216e197423a804713c62cbc0bc803316963bcc05180c30bf644c47868a488033002c5af40118016003400c84cf004e12c4016802f08f604f40088a94805f00b401384b10032133c005800f09ce1bcc3348673003e1ca48348491152900b601384b10032133c005800f001a257442f801d052e13a423686f10dee38cc32e80ab216e241c0bc8005005300cc7798e770186169c89882cd0cfa246a013c019099e002c011802708f623048318a9508ea0a5a013c02309660064267800b09ce1bc43798e330cd22d445a580271c81008e005800f12c50066005800f16a625941f98b5e802307dc274400b8016004426784b30729002e0028011099e002c00c831b08ea0a5c0ed800f08f6008c014847f248224c2014c4b1198e17740174023801e012a00cc00f10d611d423d847f052e076c4c78979127a0b3c66380fd0bba262418b841301c2244c841897105120bcc73c8de68023002c007800500220064754802308ea0a5c0ed81c506d6486c83283348047002c00280110032003c38a847508fe076c1b588dc8033240423a8102802300140079209133a11d423f84b10636076c4bd8cc70bba481c174400b8062133c1c28031099e0064005841d001e0134258831b0052139c2c086f30dea38ec332862f0bba17942ef802d052e076c0028413198e130471f923906b603f428d80430242006c05c80230022017419382f321b205c42fd80730d66050c498405d823e24ba016c019001600c402684b10636133c27386f31c7618bc2ee86f70cba1bc47198029001e3fa443081eb1212017401682e480bb05e40028581001a003c11d8447062a017403b87db12cd01de2c0800d1cb2026425d404d801e21ac4b88047052e076c49e831709d6003c1798289064e001426786f10de61bd471c8e330d4a19941f486390192244c2fd897904a21aca018c01900161474007897310da2674179831b00620a5c0494031896200140078151026e1bcc37a81731c7619944bd862f222605b2005c51d0015007e006829703ee301a005c019001a00c4267800b09620c6c01484e70de2007c7a58077009a13ec0ed407780160c6c00c80310052007c25884cf09ce1bcc71d802303d6013400284c10c5e177437a86650de21b7c719807703a201e417b85490552363203cc00f010a245a03bc4cf001a003c78680490bf604ac22c840d06b5013600780851205008e00782f4803f1604007800d003e0012005c0190062002c0078005001a068c0118f0d0bf613ac3788e331cbe2622011c93d124e074491d400b801e0014006800b0476007c011909b0b32165c019860d00a6020c0c182ee806708ec30681f50dba007a018c00f133a0c6c01881db0826420c0d14031801e26742588005001a132c0a886f31c7618c42c080d7003f) (ReplayFast.packedGroup 6 0x26486480ed016e096c0d3812902de169c140821881db050c037821924760bc408e909101fd01be049814320da028a033c32b00ee026c2d981a904d216342c781a70506131405b9143033e099c1318007008208fc033861100a616f40e182751b91019e185806f1f1a0bb4033802a81630cac2d98ff70516171c26a82fd06361c640ed81990d3a184c1378ece80ef40ac0514043818a03cc03b8073020e010c33181690cc238cc12a808880871304095813703b638fc21b80090086020420480b080ef0c6408380c505ee038c17981eb22ee440c73383cd1ada17742ef85e502a207bc2c0874b0e36130489380ed082638fc1b5835b00120204204807681db07ac1e68581220605442c1822303be076c8e581ff1cb2026402c85b11cbe18042a0870b01da17248f1807281e7017407a40c5818a03d402e8012818b031413581eb041e0c6472086670ce238cc3a280891bce0072062c1c101e6071c0b98eab0cce38cc1208de70189005614a801503d208e4893850d0ad21b72074c263047e014c19f40e385e60bdc08d40b58476374a02bc18900f1015607481c9208606f2028c0e3002500d601a8cdf1b2a059c6c6403d816a1b9405c40359b263c8c6ca83ab074236446c681651aa200d4224844b023236746b58f1d07b500d66ca8f230756365c6c683a71b1e0e846c8853f006a3b9c1018fcb1b1205947be8d50806b3c8c6ca83ab1b2e36340b28d51006a0e846c8853f0e161b0401e805500ae01446b58d891a6a45f475d81e90d0904666ca844308963b246b541118b6204a2084c05d014d01fe03f8f7f22fa1952078c1c51fe2031205cc37f068d02d61bf8206807b0dfc1b6400188ee0002012c02500790056282817c8013005400440b180ee094a054c1e1089611246be40979ae207842268dd480e701cc0004079812e01e40b1409782c605540ac815d199d02166bd816702b635d203bc07702ce10b203cc15702be056c66940779a2e057c66c4075829a08dc6bc406b888e460c130405d80ea01ac02e800700ee0cac0b64077800e05fc0b881a3000e05fc0b6817901f239ac733874b030600cc779840b013e39bc177407580ba001c0fa832702d901ae0038187220605c202ec00702e2001c02e80f902da001c73381830b6605fc04f900b019e40ac2348ea50e96160404c83b90cd217c4002867280bb001c02e8e6b0e9605b4805809e80bb001c8818186809f045408f8187037e053a026ceb104f204641bc8d02807f001c009c06b0342065401f81db010a004c0788613027e3eb410e812b086100fe03581a1032a04cc26b8443002603c487781d3010a0cb435a81250cea19ec2fd8e3b0ea20d6480c85dd002601ac05a80f121de074c25b901d246608740128152802703c403581a1032a05ec00984c3016a0214054821d1e961ce48a0820b017216c471b81cb018604ac099846b03b6184c3ba82ed09b600aa009c0f100d606840ca808509ba004c39c8e331e96097a015c02b031900460da803f023a001c091801105420a9408f80ef022e474c090823b1d3e098439c9160807f068401f812305460a94138403f834202c2008c123048e00fc1798010807f048c152829d01de04740ba8123062e1374119812102460c5c7a590bf022d008e8a6917e800301740848111000e08f40838097004619cc8818e67079a199c02680750b0238cc03c800103da379c03b4001800204240d184fb007e06c48e5804e825f1314825907520b504260d0805d035601e40708076800b001413280f481e3075403540d781ce07e2058c00700d502a618980b880d702a407880b102f6021414280b5004a087480e806b0e9502c6058821f01e202d475586671c66065a058c0a9034603c40428285016a035c3a5901d043a00940bd8107079a160400580b081af19a40358eab02f502a605a815301e202a410e8085050a1ccc80e40a982a6163c07880a901ae05ec08483cc81af068c0a980a90b1e03c418e808501721adc39c87411c661a5c8058e5f060617ec0978f0d01ad02a60788153043e02e404280a90169042607e81090b3e074a008c01103e909f613e8219019e028a142c4d90171066e69b819b1add0a0e0a181a10229029e0cc81a101e9029605380a50342069a13ec0cb019a02aa030c0611e2d0276185809c84f33ac475941dd84fa0774141427583320bdc08e42738332072c0b64271822e45dc07240a784e2082c05380f084e30294050810284db16cc387426b9d520f940fb4265821205ca12fd01d043909763128623011109566f380d284a735fc67f815d1bf5005e045911b002d0946179816c849f061c03d81b9021e0542126c0d10b62044a054c0a90d6d06fe08381bf0ce509260b680e1013d065e05c8de7010903b60768e2b0301058e0b1819702ce0594665416399ae36040b18d4a83ab06840ca821f026202140d980b8816302d42c6820a801b068c0ca8007033208ec0bb80b722860ae412f80b101fa026c12c81b50082075418d8287001a069417982ab0d4638cc022c2490125003604d819903460c6c11d9175016e450c01e82b903fa149c07e8613001a1dd42c08045036a0a1c04083cf0bba3ffa124c327004d016606082f3013d008e04b802300b100160028fe68487001488f4241800a14c211ec005069508de00282d4845700148ce4229800a))) (q (q (ReplayFast.packedGroup 6 0x76c003817700621c140018f1d008e00d4261802b059202f2023c1a104fa303201ac29300360c54122850509ea17e41e740038006075c1c083148063080c00381a103d2410c1138ff5011205b428d843f055e0152010c0110062068402081db006a0094023870502ee00842b880011a2e373c05b84028043064426b822f045a07c417382e3231609642de8021082a366c16d84710389011e0998cd4806b04cc0244031808e00440ed8133000e01040d08035006201260a68cd4806b076c099800719aa0c943828cc50196086c07c82170b1e020c67b844523a219d401a8e3b054a3baa018c1a103d208b41129041064a00c2023c04119d50046020804719d6011c0ed8133000e01040d08177009205341928be9009e073c01a8011015a081417b843119ca03e40f98f1703f5013e02782f702da09cc21885a701f239dc1718e48809f03bc21881210476142467740498266010466a404783b604cc00381a11a52052c02380491f2600d400882131aee0dec30d80968093001c02482f702da06cc04f404981de00442188035024202d47c74047834234a40a581db026635ba020c06d008e01dc036804f03160104042404780da011c0298041031607ea012c025005d010602081a100a201840c640479ade056c0ae8dc2808301c402080470092068408e806f01dd01261ec80488083001c024804700da068402b804f1f16089411680412081015e0368047009201cc0038057034200bc06f40578342015c05b80df06ea07f202bc4c50342015c07d818d0b1602cc031904901cd015e02b80410a3641048e880e70149015e7c582248093011c0248051031203ec03281470b16101a028c06d1b9e059c0284047808e015a032c06d00f1015e20380490d0a35ca023c073034201ac06f8eb50d0a4724003806d02ee01942858235008e08bc116800304ee0c52023c06d000e068475a80df2392131402b818d01b6049c663834d039a011c0524065898a187430d8cc708ce049c032808c80d701b40358dcf00ef06240fd406b82ce0144029c189009d01460368848809f01b40fd404980da01446eb8189029100ce0d3808f23a602ba013c027014d005e0d3800503dd005610c800503fd002e134824303c5001600580890342001401f84fb002e004c050808702e20c640d684d5002a053c02586670cda38cc32e86970e3a472c10b8f0d03d2012430d8619017e143411681410b4a08448828080802b001427d81ad002a085c8e5832b0e9619a48668181042202648c080e90b0240ac0694015802a00ba00bc11702e2004c050804e801700140d080330026063c1ae8109014201ac005804f01dd002e019800509f6076c00981a1010e399c0c7835d02123aac3338e33097e02841e68581001600f489385bf012a11f4045801700a6186c29b406b8066001427d81db002606840438e67031e0d740848eab0cce38cc25f80a1079a1604005803d09aa407403591270486025431a808b0bf6005a035c01301420484027c07105ee3c4c675403d815e472c047400b8342021c0bc823b001601ac01782f701b100ce019803d002600140d08087007e399c09a84fb03b602848bb85dd00ee061c009804f023e000403882f7220a34bc675403d834200e404340338342021c0198039a206004a019c21b00f6001427d81b909aa068404384bf203a00fc3a59117030d005e8288016803f003c337807a800b068401e817900720514220800509724484061803f0482004c0c7810906323aa472080d30cce19b433885b109b238cc747865d0e8a1c7c7fd901d2262007c1088217002a045a002c03f000a004c0e08e67220619cc0e8812d0cce00cc71980b8807300fc0d08241000a00f400981db007207047339103079a19cc0e8812d0b02199c0058e332396071201cc1a1007a063c01f801302120c6426a8ea91c82103c23886670cd638cc36f86652396152410b8039022d02e607881bc815336fc05c8d6e812f02a404b40b98896370a056c07b01de06dc0b640a181420132052cf050dc60fc2050c10700b9013600981a30142001c107808703ee044c02681150b1e1c84068404d810e07dc19380f506360a2411d80c505e6043c0d784df0826034426c900b04ae1d2c02686a51c76032481c8102814302b404381f7000e03d408985b305e6078a043c1a3007b083c05080e50026001c07a82f700e203440898105014a0f242d88dc919d6370412580871a523a441d38dbf1aaa36f46e181010216043405c8159007a1ae40cd8365018d0296009800701ea0c6c06881130222040a050c013041e034408984d9049a01dc05685bf019e0cf41958ff71a7e035408a81610b024634118856101ad01de0f48f0d03ba186c286823880df038482180ba804f0a6c0a1806f0136163c6e380771bd6179c15281c9006a146c01381ba80ef009c0a1809b0b1e371c636806f053634b405081a9025e00d413a822105e6069430e8229044e07a410c406f8286069c05285911a5a009e0a1809900de009c04d858f1095009e0a183170132026c2c78dc7054a18b410a8739060638cc013406f812616c405140198536006407681a28033160414d802d00de086417882c7212200d407f8018805b026c18d8093005a003410c822900ed00b604d81a720721d0438e826d043200b41ea40ed8b02066404d831b0126) (ReplayFast.packedGroup 5 0xf342c080c5012a16fc12180dd1b9234fc1798059019e0052007ce590476025401d813a801b022404d810f000a07aa005c3310003000c00080030342002c00381db0212069408780928017001c006800b021100360018000801701040d080070006076c04d82af0392130c005827519d634a4857814b00be02a2005c1a10126026c0bf80070016050c00780268017000c0d08093004a0864014874f0cba068404d804102fe03ac05880c30b02019a001c007001a002c26f80050006068402680a1018a104c008801d0032077c04491771cce177400d808e803b002c00280070342031420980a1009a030406991771cce1774106801b8fb6010a00cc4131bce3fc472f81eb03fe17ec8bb8e670476118403485dd002e1f6c13c40118016001400381a1018a104c0018109009a0c6405084df0e961d3c334864f1d56061404480d303d6121c24185b105e60a2403e400d801600140d0804d01420174006803900960224069820103d5003603d814f02a204f41008eaa8017068c0bf80030126026c0058143007e163c0848027001a0694007c01901863c6c051400d8006024c39080a28017000c0bf8093000e042400780b7001a086406f802d0b02019c0d282f30015003e00180070212026c04981a72282163439c87411c66197438e826d043201140d2802f0eea04741709131018600b2001c003000e09240c781a30082001c008800f23a602ac3ba904300de3d2c17b873919d6007426190ae8023063c0d181e50c26010406680e105b6020c0088193068a04ac07782ef05ee34dc67591c904f601fa008c18f034601040ce4003831e068c02080070456000c0988011011205b41f282f3037a130c00781e503ce0b4c34c4011800e038404f8003237619dc35581310396169c33a80e1045609740ba82f305120b640ec824301a609fc11880908007077c07080c0800305dc0d080010022076c09984d7000e010411590df0cea38ec00d8139000602240b68699228203f48a1808e8037076c000813303be06cc0604011829a076c0998175000e08ac12790df0cea35bc6158e3b000607d40f5858f00ea0824775863f04620a9c18a8ebd1a91000e09c825080030044020800300360004821900f0186027481a85a7003e0222000c1db0266135c0038d6f05b604cc10d80f9042e163c04184450cea19dc33d8e3b0cca1d4477590cf0bba0a9c2fd816b079e000200dc01103b604cc26b80250036020c12181ca8037010416d4003804200440ed84d7000e01040d08e6302960a4c0018025228600cc16d80f9042e020c90e9140800700840d0832500b602040088571029603dc149801b1cc6)) (q (ReplayFast.packedGroup 2 0x1cc0ff8ccd047600da004c001009a001c079800303b6002c0d18005001a3aac3338e332206093c05083cd0b02399c00480231cb200f2004c0030002068c0028007001203cc02680a103b6002c00691770bba13e4881824f079a1604062800f0002068c0028003000e01340ed80f300160034881824f0142) (ReplayFast.packedGroup 1 0x4c000800703460014062800b01e60284026800303b600348bb83cd1d56440c73385dd0b02199c1278e330012355417980e3002e077c89391052396))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok26208 : (runProg 6 (evenMask 217) (s26208,get4 s26208 0) p26208).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H1_R1_H3_R1_H4_R1_H3_R1_H1_R1.H3 := by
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
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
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
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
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
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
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
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z304 := (m.upC 6 0 [7, 4, 38] (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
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
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z759 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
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
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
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
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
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
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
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
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1171 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1318 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1332 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1364 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1367 := (m.upC 26 0 [27, 30, 58] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1386 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1427 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1435 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
  have Z1471 := (m.upC 28 0 [29, 12] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
  have Z1475 := (m.upC 28 0 [30, 12] (by decide))
  have Z1476 := (m.upC 28 0 [30, 60] (by decide))
  have Z1483 := (m.lowC 28 0 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1493 := (m.upC 28 1 [24, 20] (by decide))
  have Z1495 := (m.upC 28 1 [24, 60] (by decide))
  have Z1496 := (m.upC 28 1 [20, 12] (by decide))
  have Z1497 := (m.upC 28 1 [20, 60] (by decide))
  have Z1498 := (m.upC 28 1 [12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1567 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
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
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1784 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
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
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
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
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1964 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2153 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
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
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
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
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2304 := (m.upC 44 0 [46, 60] (by decide))
  have Z2305 := (m.upC 44 0 [46, 12] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2313 := (m.upC 44 1 [45, 46] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2316 := (m.upC 44 1 [45, 60] (by decide))
  have Z2318 := (m.upC 44 1 [46, 40] (by decide))
  have Z2319 := (m.upC 44 1 [46, 36] (by decide))
  have Z2320 := (m.upC 44 1 [46, 60] (by decide))
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
  have Z2323 := (m.upC 44 1 [40, 60] (by decide))
  have Z2324 := (m.upC 44 1 [40, 12] (by decide))
  have Z2325 := (m.upC 44 1 [36, 60] (by decide))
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
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2384 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2397 := (m.upC 46 0 [44, 38, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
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
  have Z2574 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2575 := (m.sepC 50 (by decide))
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2577 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2586 := (m.upC 50 0 [48, 54, 58] (by decide))
  have Z2587 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2589 := (m.upC 50 0 [48, 58, 34] (by decide))
  have Z2590 := (m.upC 50 0 [48, 58, 18] (by decide))
  have Z2591 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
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
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2738 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2745 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2747 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2789 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2790 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2792 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2793 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2901 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2963 := (m.upC 57 0 [61, 49, 41] (by decide))
  have Z2964 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2966 := (m.upC 57 0 [49, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3019 := (m.upC 58 0 [50, 42, 26] (by decide))
  have Z3020 := (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3034 := (m.upC 58 1 [59, 50, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3079 := (m.upC 59 1 [58, 57, 63] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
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
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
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
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3942 := (m.poolC true [38] [16, 32] 0 1 (by decide))
  have Z3946 := (m.poolC true [41] [16, 32] 0 1 (by decide))
  have Z3970 := (m.poolC true [62] [16, 32] 0 1 (by decide))
  have Z3979 := (m.poolC true [7, 13] [32] 0 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3983 := (m.poolC true [7, 14] [32] 0 0 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3986 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z4019 := (m.poolC true [7, 38] [32] 0 0 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4031 := (m.poolC true [7, 47] [32] 0 0 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4043 := (m.poolC true [7, 61] [32] 0 0 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4143 := (m.poolC true [13, 26] [32] 0 0 (by decide))
  have Z4144 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4159 := (m.poolC true [13, 38] [32] 0 0 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4163 := (m.poolC true [13, 41] [32] 0 0 (by decide))
  have Z4167 := (m.poolC true [13, 42] [32] 0 0 (by decide))
  have Z4169 := (m.poolC true [13, 47] [16] 0 0 (by decide))
  have Z4171 := (m.poolC true [13, 47] [32] 0 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4187 := (m.poolC true [13, 62] [32] 0 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4208 := (m.poolC true [14, 26] [32] 0 1 (by decide))
  have Z4215 := (m.poolC true [14, 35] [32] 0 0 (by decide))
  have Z4224 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4228 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4235 := (m.poolC true [14, 47] [32] 0 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4251 := (m.poolC true [14, 62] [32] 0 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4268 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4280 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [19, 62] [16] 1 0 (by decide))
  have Z4313 := (m.poolC true [21, 22] [16] 0 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4344 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4349 := (m.poolC true [21, 47] [16] 0 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4351 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4392 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4396 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4429 := (m.poolC true [25, 35] [16] 0 0 (by decide))
  have Z4444 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4493 := (m.poolC true [26, 47] [16] 0 0 (by decide))
  have Z4508 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4559 := (m.poolC true [35, 38] [32] 0 0 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4587 := (m.poolC true [35, 62] [32] 0 0 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4591 := (m.poolC true [37, 38] [32] 0 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4602 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4617 := (m.poolC true [37, 62] [16] 0 0 (by decide))
  have Z4619 := (m.poolC true [37, 62] [32] 0 0 (by decide))
  have Z4620 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4623 := (m.poolC true [38, 41] [32] 0 0 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4627 := (m.poolC true [38, 42] [32] 0 0 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4631 := (m.poolC true [38, 47] [32] 0 0 (by decide))
  have Z4632 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4643 := (m.poolC true [38, 61] [32] 0 0 (by decide))
  have Z4644 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4647 := (m.poolC true [38, 62] [32] 0 0 (by decide))
  have Z4648 := (m.poolC true [38, 62] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4671 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4672 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4691 := (m.poolC true [42, 62] [32] 0 0 (by decide))
  have Z4692 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4701 := (m.poolC true [47, 61] [16] 0 0 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4703 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4707 := (m.poolC true [47, 62] [32] 0 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4731 := (m.poolC true [61, 62] [32] 0 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 62] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 62] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [19, 25, 38] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [19, 38, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 35, 38] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5886 := (m.poolC false [9] [12, 60] 0 1 (by decide))
  have Z5890 := (m.poolC false [10] [12, 60] 0 1 (by decide))
  have Z5942 := (m.poolC false [57] [12, 60] 0 1 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 6] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6001 := (m.poolC false [3, 43] [12] 0 0 (by decide))
  have Z6003 := (m.poolC false [3, 43] [60] 0 0 (by decide))
  have Z6004 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 53] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 43] [12] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 43] [60] 0 1 (by decide))
  have Z6116 := (m.poolC false [6, 17] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [6, 23] [60] 0 1 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6144 := (m.poolC false [6, 43] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6196 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 58] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [10, 53] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6364 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6376 := (m.poolC false [17, 43] [60] 0 1 (by decide))
  have Z6384 := (m.poolC false [17, 53] [60] 0 1 (by decide))
  have Z6388 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 58] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6473 := (m.poolC false [23, 53] [12] 0 0 (by decide))
  have Z6476 := (m.poolC false [23, 53] [60] 0 1 (by decide))
  have Z6480 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [23, 57] [60] 0 1 (by decide))
  have Z6488 := (m.poolC false [23, 58] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6541 := (m.poolC false [33, 43] [12] 0 0 (by decide))
  have Z6542 := (m.poolC false [33, 43] [12] 1 0 (by decide))
  have Z6544 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6569 := (m.poolC false [34, 39] [12] 0 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6573 := (m.poolC false [34, 43] [12] 0 0 (by decide))
  have Z6574 := (m.poolC false [34, 43] [12] 1 0 (by decide))
  have Z6576 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6604 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6640 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [43, 57] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [43, 58] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 43] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 10, 58] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 58] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 27, 58] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 58] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 43, 58] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 58] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [10, 23, 53] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [10, 23, 54] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 23, 58] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 58] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 58] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 34, 58] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 43, 58] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 53, 58] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 54, 58] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 58] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 43, 58] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 58] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 43, 58] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  intro h12 h24 h40 h56 h64 h72 h76 h80 h96 h103 h108 h124 h128
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u40 := negOk (f:=f) (i:=40) (fun eq => h40 ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u16 := (R u80 Z777 80)
  have u29 := Z1466
  have u93 := Z1467
  have u32 := (R u96 Z1606 96)
  have u95 := (R u128 (R u96 (R u80 Z1642 80) 96) 128)
  have u94 := (R u128 (R u96 (R u80 Z1648 80) 96) 128)
  have u92 := (R u128 (R u96 (R u80 Z1651 80) 96) 128)
  have u88 := (R u128 (R u96 (R u80 Z1652 80) 96) 128)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u120 := (R u56 Z2840 56)
  have u60 := (R u124 Z3052 124)
  have u127 := (R u128 (R u124 (R u96 Z3297 96) 124) 128)
  have u126 := (R u128 (R u124 (R u96 Z3303 96) 124) 128)
  have u112 := (R u128 (R u124 (R u96 Z3309 96) 124) 128)
  have good : Claims4 f s26208 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R Z4508 u126 126),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z988,(R Z5285 u103 103),Z988,Z988⟩,⟨(R Z2002 u40 40),Z6024,(R Z2002 u40 40),(R Z2002 u40 40)⟩,⟨Z3016,Z7735,Z3016,Z3016⟩⟩,⟨⟨(R (R Z189 u72 72) u76 76),(R (R Z4783 u72 72) u127 127),(R (R Z189 u72 72) u76 76),(R (R Z189 u72 72) u76 76)⟩,⟨(R (R Z1198 u88 88) u95 95),(R Z5423 u103 103),(R (R Z1198 u88 88) u95 95),(R (R Z1198 u88 88) u95 95)⟩,⟨(R Z2263 u60 60),(R Z6520 u92 92),(R Z2263 u60 60),(R Z2263 u60 60)⟩,Z3493⟩,⟨⟨(R u12 Z462 12),(R (R (R Z4903 u72 72) u126 126) u127 127),(R u12 Z462 12),(R u12 Z462 12)⟩,⟨(R u29 Z1473 29),(R Z5551 u103 103),(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u113 Z2513 113),(R (R Z6832 u92 92) u108 108),(R u113 Z2513 113),(R u113 Z2513 113)⟩,Z3767⟩,⟨⟨(R Z692 u16 16),(R Z5163 u126 126),(R Z692 u16 16),(R Z692 u16 16)⟩,⟨Z1820,(R (R Z5701 u112 112) u127 127),Z1820,Z1820⟩,⟨Z2734,(R (R Z7346 u92 92) u108 108),Z2734,Z2734⟩,Z4144⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z4620 u127 127),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1025,Z5318,Z1025,Z1025⟩,⟨Z2150,(R Z6208 u108 108),Z2150,Z2150⟩,⟨Z3105,(R Z7779 u108 108),Z3105,Z3105⟩⟩,⟨⟨Z261,(R (R Z4808 u72 72) u112 112),Z261,Z261⟩,⟨Z1318,(R Z5446 u103 103),Z1318,Z1318⟩,⟨(R u109 Z2322 109),(R Z6574 u108 108),(R u109 Z2322 109),(R u109 Z2322 109)⟩,Z3542⟩,⟨⟨(R Z506 u76 76),(R Z5080 u103 103),(R Z506 u76 76),(R Z506 u76 76)⟩,⟨(R u29 Z1510 29),(R Z5576 u127 127),(R u29 Z1510 29),(R u29 Z1510 29)⟩,⟨(R u49 Z2532 49),(R Z6865 u108 108),(R u49 Z2532 49),(R u49 Z2532 49)⟩,Z3832⟩,⟨⟨(R u96 (R u80 Z806 80) 96),Z5194,(R u96 (R u80 Z806 80) 96),(R u96 (R u80 Z806 80) 96)⟩,⟨Z1851,(R (R Z5794 u103 103) u126 126),Z1851,Z1851⟩,⟨(R (R Z2784 u120 120) u126 126),Z7522,(R (R Z2784 u120 120) u126 126),(R (R Z2784 u120 120) u126 126)⟩,Z4227⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4676 u112 112),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u93 Z1082 93),(R Z5344 u103 103),(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨(R Z2188 u108 108),(R Z6360 u92 92),(R Z2188 u108 108),(R Z2188 u108 108)⟩,Z3321⟩,⟨⟨(R Z299 u72 72),(R Z4831 u72 72),(R Z299 u72 72),(R Z299 u72 72)⟩,⟨(R Z1358 u94 94),(R (R Z5487 u103 103) u127 127),(R Z1358 u94 94),(R Z1358 u94 94)⟩,⟨(R u109 Z2360 109),Z6696,(R u109 Z2360 109),(R u109 Z2360 109)⟩,Z3642⟩,⟨⟨Z555,Z5102,Z555,Z555⟩,⟨Z1712,(R Z5620 u112 112),Z1712,Z1712⟩,⟨(R u49 Z2579 49),(R (R Z7116 u24 24) u88 88),(R u49 Z2579 49),(R u49 Z2579 49)⟩,Z3877⟩,⟨⟨Z921,(R Z5217 u112 112),Z921,Z921⟩,⟨Z1894,(R (R (R Z5830 u103 103) u112 112) u126 126),Z1894,Z1894⟩,⟨(R (R (R Z2838 u103 103) u120 120) u127 127),(R (R (R (R Z7635 u24 24) u40 40) u88 88) u92 92),(R (R (R Z2838 u103 103) u120 120) u127 127),(R (R (R Z2838 u103 103) u120 120) u127 127)⟩,(R Z4294 u112 112)⟩⟩,⟨⟨⟨(R u65 Z125 65),(R Z4756 u72 72),(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R (R Z1143 u88 88) u94 94),(R Z5389 u127 127),(R (R Z1143 u88 88) u94 94),(R (R Z1143 u88 88) u94 94)⟩,⟨(R Z2236 u108 108),(R (R (R Z6452 u24 24) u88 88) u92 92),(R Z2236 u108 108),(R Z2236 u108 108)⟩,Z3432⟩,⟨⟨(R (R Z351 u72 72) u103 103),(R (R Z4871 u72 72) u112 112),(R (R Z351 u72 72) u103 103),(R (R Z351 u72 72) u103 103)⟩,⟨Z1386,Z5515,Z1386,Z1386⟩,⟨(R (R (R Z2433 u103 103) u112 112) u127 127),(R Z6795 u92 92),(R (R (R Z2433 u103 103) u112 112) u127 127),(R (R (R Z2433 u103 103) u112 112) u127 127)⟩,Z3719⟩,⟨⟨(R u12 Z579 12),(R Z5122 u112 112),(R u12 Z579 12),(R u12 Z579 12)⟩,⟨Z1765,(R Z5664 u103 103),Z1765,Z1765⟩,⟨Z2628,(R Z7249 u40 40),Z2628,Z2628⟩,(R Z3984 u72 72)⟩,⟨⟨Z958,(R Z5242 u112 112),Z958,Z958⟩,⟨Z1963,Z5964,Z1963,Z1963⟩,⟨Z2956,(R (R (R Z7668 u24 24) u88 88) u108 108),Z2956,Z2956⟩,(R Z4392 u103 103)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z4572 u112 112),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z993,(R Z5293 u112 112),Z993,Z993⟩,⟨(R (R (R (R Z2081 u72 72) u103 103) u112 112) u120 120),(R Z6076 u108 108),(R (R (R (R Z2081 u72 72) u103 103) u112 112) u120 120),(R (R (R (R Z2081 u72 72) u103 103) u112 112) u120 120)⟩,⟨(R Z3023 u60 60),(R (R Z7741 u40 40) u108 108),(R Z3023 u60 60),(R Z3023 u60 60)⟩⟩,⟨⟨(R (R Z193 u72 72) u76 76),(R Z4787 u72 72),(R (R Z193 u72 72) u76 76),(R (R Z193 u72 72) u76 76)⟩,⟨(R u29 Z1255 29),(R Z5429 u126 126),(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨(R u45 Z2302 45),Z6536,(R u45 Z2302 45),(R u45 Z2302 45)⟩,Z3503⟩,⟨⟨(R u12 Z472 12),Z5061,(R u12 Z472 12),(R u12 Z472 12)⟩,⟨(R u29 Z1483 29),(R Z5557 u126 126),(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨(R u113 Z2517 113),(R Z6841 u108 108),(R u113 Z2517 113),(R u113 Z2517 113)⟩,Z3774⟩,⟨⟨(R u80 Z708 80),(R (R Z5170 u103 103) u126 126),(R u80 Z708 80),(R u80 Z708 80)⟩,⟨Z1827,(R (R Z5766 u103 103) u126 126),Z1827,Z1827⟩,⟨(R u56 Z2745 56),(R (R Z7489 u24 24) u88 88),(R u56 Z2745 56),(R u56 Z2745 56)⟩,Z4167⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4628 u103 103),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R Z1038 u88 88),(R Z5322 u112 112),(R Z1038 u88 88),(R Z1038 u88 88)⟩,⟨Z2158,Z6240,Z2158,Z2158⟩,(R u109 (R u93 Z3151 93) 109)⟩,⟨⟨Z270,(R Z4814 u72 72),Z270,Z270⟩,⟨Z1327,(R Z5452 u126 126),Z1327,Z1327⟩,⟨(R u109 Z2328 109),Z6588,(R u109 Z2328 109),(R u109 Z2328 109)⟩,Z3572⟩,⟨⟨(R Z511 u76 76),(R Z5087 u127 127),(R Z511 u76 76),(R Z511 u76 76)⟩,⟨(R u29 Z1567 29),Z5588,(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u113 Z2552 113),(R (R (R Z6974 u24 24) u40 40) u88 88),(R u113 Z2552 113),(R u113 Z2552 113)⟩,Z3848⟩,⟨⟨(R u49 (R u1 Z849 1) 49),Z5201,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1860,(R Z5800 u126 126),Z1860,Z1860⟩,⟨(R u56 Z2789 56),(R (R Z7568 u24 24) u88 88),(R u56 Z2789 56),(R u56 Z2789 56)⟩,(R Z4236 u112 112)⟩⟩,⟨⟨⟨(R u1 Z89 1),(R (R Z4701 u112 112) u126 126),(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1101,(R Z5350 u126 126),Z1101,Z1101⟩,⟨Z2197,(R Z6376 u108 108),Z2197,Z2197⟩,Z3328⟩,⟨⟨Z307,(R (R Z4837 u72 72) u127 127),Z307,Z307⟩,⟨Z1367,(R Z5493 u127 127),Z1367,Z1367⟩,⟨Z2382,(R Z6741 u108 108),Z2382,Z2382⟩,Z3668⟩,⟨⟨(R Z559 u76 76),(R Z5107 u103 103),(R Z559 u76 76),(R Z559 u76 76)⟩,⟨Z1735,(R (R Z5627 u103 103) u112 112),Z1735,Z1735⟩,⟨(R u49 Z2590 49),(R (R Z7176 u24 24) u88 88),(R u49 Z2590 49),(R u49 Z2590 49)⟩,Z3881⟩,⟨⟨Z926,Z5223,Z926,Z926⟩,⟨Z1924,(R (R Z5845 u112 112) u126 126),Z1924,Z1924⟩,⟨(R (R u56 (R (R Z2865 u24 24) u40 40) 56) u64 64),(R (R (R Z7639 u24 24) u88 88) u92 92),(R (R u56 (R (R Z2865 u24 24) u40 40) 56) u64 64),(R (R u56 (R (R Z2865 u24 24) u40 40) 56) u64 64)⟩,(R Z4310 u127 127)⟩⟩,⟨⟨⟨(R u65 Z129 65),(R (R Z4763 u72 72) u112 112),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1148,Z5397,Z1148,Z1148⟩,⟨(R Z2240 u108 108),(R (R (R Z6468 u24 24) u88 88) u108 108),(R Z2240 u108 108),(R Z2240 u108 108)⟩,Z3452⟩,⟨⟨(R (R (R Z377 u16 16) u24 24) u40 40),(R (R Z4877 u72 72) u103 103),(R (R (R Z377 u16 16) u24 24) u40 40),(R (R (R Z377 u16 16) u24 24) u40 40)⟩,⟨(R (R Z1407 u92 92) u95 95),Z5522,(R (R Z1407 u92 92) u95 95),(R (R Z1407 u92 92) u95 95)⟩,⟨(R (R (R Z2459 u16 16) u40 40) u64 64),(R Z6811 u108 108),(R (R (R Z2459 u16 16) u40 40) u64 64),(R (R (R Z2459 u16 16) u40 40) u64 64)⟩,Z3733⟩,⟨⟨(R (R u12 Z586 12) u16 16),Z5129,(R (R u12 Z586 12) u16 16),(R (R u12 Z586 12) u16 16)⟩,⟨Z1786,(R Z5671 u127 127),Z1786,Z1786⟩,⟨(R u124 Z2663 124),(R Z7268 u40 40),(R u124 Z2663 124),(R u124 Z2663 124)⟩,(R (R Z4019 u72 72) u103 103)⟩,⟨⟨Z967,Z5249,Z967,Z967⟩,⟨Z1971,(R (R Z5984 u24 24) u88 88),Z1971,Z1971⟩,⟨Z2966,(R (R Z7674 u24 24) u88 88),Z2966,Z2966⟩,(R Z4416 u126 126)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4591 u103 103),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1003,(R Z5301 u126 126),Z1003,Z1003⟩,⟨Z2107,Z6136,Z2107,Z2107⟩,⟨(R u124 Z3034 124),(R Z7748 u108 108),(R u124 Z3034 124),(R u124 Z3034 124)⟩⟩,⟨⟨(R u65 Z227 65),(R (R Z4798 u72 72) u127 127),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R u93 Z1287 93),Z5434,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R u45 Z2312 45),(R Z6544 u108 108),(R u45 Z2312 45),(R u45 Z2312 45)⟩,Z3521⟩,⟨⟨Z478,(R Z5068 u112 112),Z478,Z478⟩,⟨(R u93 Z1497 93),(R (R Z5561 u103 103) u112 112),(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u49 Z2523 49),Z6850,(R u49 Z2523 49),(R u49 Z2523 49)⟩,Z3799⟩,⟨⟨(R Z745 u16 16),(R Z5177 u127 127),(R Z745 u16 16),(R Z745 u16 16)⟩,⟨Z1834,(R Z5773 u127 127),Z1834,Z1834⟩,⟨(R u56 Z2750 56),(R (R Z7503 u24 24) u88 88),(R u56 Z2750 56),(R u56 Z2750 56)⟩,(R Z4184 u126 126)⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R Z4644 u103 103) u126 126),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1042,Z5330,Z1042,Z1042⟩,⟨Z2179,Z6260,Z2179,Z2179⟩,(R Z3182 u64 64)⟩,⟨⟨Z290,(R Z4819 u72 72),Z290,Z290⟩,⟨Z1333,(R Z5473 u103 103),Z1333,Z1333⟩,⟨(R u45 Z2332 45),(R Z6612 u40 40),(R u45 Z2332 45),(R u45 Z2332 45)⟩,Z3591⟩,⟨⟨(R u12 Z518 12),Z5092,(R u12 Z518 12),(R u12 Z518 12)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z5597 u127 127),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2556 113),(R Z7045 u40 40),(R u113 Z2556 113),(R u113 Z2556 113)⟩,Z3857⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z5208,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1867,(R (R Z5810 u112 112) u127 127),Z1867,Z1867⟩,⟨(R u56 Z2795 56),(R (R Z7576 u24 24) u88 88),(R u56 Z2795 56),(R u56 Z2795 56)⟩,(R Z4252 u127 127)⟩⟩,⟨⟨⟨(R u1 Z101 1),(R (R Z4707 u112 112) u127 127),(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R Z1118 u24 24),(R Z5362 u127 127),(R Z1118 u24 24),(R Z1118 u24 24)⟩,⟨Z2206,Z6396,Z2206,Z2206⟩,Z3337⟩,⟨⟨Z320,(R (R Z4848 u72 72) u127 127),Z320,Z320⟩,⟨Z1374,(R (R Z5501 u112 112) u126 126),Z1374,Z1374⟩,⟨(R u45 Z2386 45),(R Z6756 u40 40),(R u45 Z2386 45),(R u45 Z2386 45)⟩,Z3677⟩,⟨⟨(R Z563 u76 76),(R Z5113 u126 126),(R Z563 u76 76),(R Z563 u76 76)⟩,⟨Z1752,(R Z5636 u126 126),Z1752,Z1752⟩,⟨(R u113 Z2605 113),(R (R Z7203 u24 24) u88 88),(R u113 Z2605 113),(R u113 Z2605 113)⟩,Z3885⟩,⟨⟨Z931,Z5228,Z931,Z931⟩,⟨(R Z1947 u40 40),(R (R Z5856 u112 112) u127 127),(R Z1947 u40 40),(R Z1947 u40 40)⟩,⟨(R u113 Z2921 113),(R (R (R Z7653 u24 24) u88 88) u108 108),(R u113 Z2921 113),(R u113 Z2921 113)⟩,Z4336⟩⟩,⟨⟨⟨(R u12 Z158 12),(R Z4770 u72 72),(R u12 Z158 12),(R u12 Z158 12)⟩,⟨(R Z1171 u24 24),(R Z5403 u112 112),(R Z1171 u24 24),(R Z1171 u24 24)⟩,⟨(R u12 Z2246 12),(R (R Z6480 u24 24) u88 88),(R u12 Z2246 12),(R u12 Z2246 12)⟩,Z3458⟩,⟨⟨(R u65 Z440 65),(R (R Z4884 u72 72) u112 112),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R Z1412 u95 95),Z5526,(R Z1412 u95 95),(R Z1412 u95 95)⟩,⟨(R u49 Z2505 49),(R (R (R Z6821 u24 24) u40 40) u88 88),(R u49 Z2505 49),(R u49 Z2505 49)⟩,Z3758⟩,⟨⟨(R (R u12 Z591 12) u16 16),(R Z5136 u126 126),(R (R u12 Z591 12) u16 16),(R (R u12 Z591 12) u16 16)⟩,⟨Z1800,(R (R Z5682 u103 103) u112 112),Z1800,Z1800⟩,⟨(R u124 Z2674 124),(R (R Z7334 u24 24) u88 88),(R u124 Z2674 124),(R u124 Z2674 124)⟩,(R (R Z4032 u72 72) u112 112)⟩,⟨⟨Z971,(R Z5269 u103 103),Z971,Z971⟩,⟨Z1975,(R Z6000 u40 40),Z1975,Z1975⟩,⟨(R u124 Z2986 124),(R Z7688 u92 92),(R u124 Z2986 124),(R u124 Z2986 124)⟩,Z4448⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z4604 u112 112),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R Z1010 u24 24),(R (R Z5312 u126 126) u127 127),(R Z1010 u24 24),(R Z1010 u24 24)⟩,⟨(R u109 Z2121 109),(R (R Z6188 u24 24) u88 88),(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨(R u128 (R u124 Z3079 124) 128),(R Z7770 u40 40),(R u128 (R u124 Z3079 124) 128),(R u128 (R u124 Z3079 124) 128)⟩⟩,⟨⟨Z247,(R Z4804 u72 72),Z247,Z247⟩,⟨Z1304,(R Z5438 u112 112),Z1304,Z1304⟩,⟨(R u109 Z2316 109),Z6564,(R u109 Z2316 109),(R u109 Z2316 109)⟩,Z3533⟩,⟨⟨Z502,Z5074,Z502,Z502⟩,⟨(R u29 Z1506 29),(R Z5570 u126 126),(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u49 Z2528 49),(R Z6860 u40 40),(R u49 Z2528 49),(R u49 Z2528 49)⟩,Z3826⟩,⟨⟨Z750,(R (R Z5185 u112 112) u126 126),Z750,Z750⟩,⟨Z1845,(R (R Z5781 u112 112) u126 126),Z1845,Z1845⟩,⟨Z2779,(R (R Z7507 u24 24) u88 88),Z2779,Z2779⟩,Z4200⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4656 u112 112),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1065,(R Z5338 u126 126),Z1065,Z1065⟩,⟨(R Z2184 u108 108),Z6284,(R Z2184 u108 108),(R Z2184 u108 108)⟩,(R Z3234 u64 64)⟩,⟨⟨(R Z294 u72 72),(R (R Z4825 u72 72) u127 127),(R Z294 u72 72),(R Z294 u72 72)⟩,⟨Z1353,(R Z5480 u127 127),Z1353,Z1353⟩,⟨(R u45 Z2336 45),(R Z6644 u108 108),(R u45 Z2336 45),(R u45 Z2336 45)⟩,Z3632⟩,⟨⟨Z531,Z5096,Z531,Z531⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z5612 u112 112),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨Z2575,(R (R (R Z7110 u24 24) u40 40) u88 88),Z2575,Z2575⟩,Z3873⟩,⟨⟨Z905,Z5213,Z905,Z905⟩,⟨Z1871,(R (R Z5822 u103 103) u127 127),Z1871,Z1871⟩,⟨Z2807,(R Z7590 u108 108),Z2807,Z2807⟩,Z4268⟩⟩,⟨⟨⟨(R u65 Z115 65),(R Z4752 u72 72),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1128,(R Z5377 u112 112),Z1128,Z1128⟩,⟨Z2212,Z6416,Z2212,Z2212⟩,Z3390⟩,⟨⟨(R Z347 u72 72),(R (R Z4863 u72 72) u112 112),(R Z347 u72 72),(R Z347 u72 72)⟩,⟨Z1381,Z5511,Z1381,Z1381⟩,⟨(R u45 Z2396 45),(R Z6771 u40 40),(R u45 Z2396 45),(R u45 Z2396 45)⟩,Z3703⟩,⟨⟨(R u12 Z569 12),Z5118,(R u12 Z569 12),(R u12 Z569 12)⟩,⟨Z1760,(R Z5642 u127 127),Z1760,Z1760⟩,⟨(R u113 Z2615 113),(R (R (R Z7231 u24 24) u88 88) u108 108),(R u113 Z2615 113),(R u113 Z2615 113)⟩,(R Z3970 u127 127)⟩,⟨⟨Z936,(R Z5234 u127 127),Z936,Z936⟩,⟨Z1953,Z5890,Z1953,Z1953⟩,⟨(R u113 Z2939 113),(R (R (R Z7661 u24 24) u40 40) u88 88),(R u113 Z2939 113),(R u113 Z2939 113)⟩,(R Z4350 u112 112)⟩⟩,⟨⟨⟨Z164,(R Z4777 u72 72),Z164,Z164⟩,⟨Z1190,(R (R Z5417 u126 126) u127 127),Z1190,Z1190⟩,⟨Z2253,(R Z6500 u92 92),Z2253,Z2253⟩,Z3464⟩,⟨⟨(R u65 Z452 65),(R (R Z4892 u72 72) u126 126),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨(R (R Z1435 u32 32) u60 60),(R Z5543 u103 103),(R (R Z1435 u32 32) u60 60),(R (R Z1435 u32 32) u60 60)⟩,⟨(R u113 Z2509 113),(R (R Z6825 u24 24) u88 88),(R u113 Z2509 113),(R u113 Z2509 113)⟩,Z3762⟩,⟨⟨(R u109 (R u93 Z660 93) 109),(R Z5155 u126 126),(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R Z1814 u103 103),(R Z5691 u126 126),(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨(R u113 Z2713 113),(R (R Z7338 u24 24) u88 88),(R u113 Z2713 113),(R u113 Z2713 113)⟩,Z4126⟩,⟨⟨Z983,Z5279,Z983,Z983⟩,⟨Z1996,Z6008,Z1996,Z1996⟩,⟨(R Z2997 u126 126),(R (R Z7698 u92 92) u108 108),(R Z2997 u126 126),(R Z2997 u126 126)⟩,(R Z4464 u126 126)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),(R Z4559 u103 103),(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z989,(R (R Z5287 u103 103) u112 112),Z989,Z989⟩,⟨(R (R (R Z2077 u103 103) u112 112) u120 120),(R (R Z6056 u24 24) u88 88),(R (R (R Z2077 u103 103) u112 112) u120 120),(R (R (R Z2077 u103 103) u112 112) u120 120)⟩,⟨Z3018,Z7737,Z3018,Z3018⟩⟩,⟨⟨(R Z190 u72 72),(R Z4784 u72 72),(R Z190 u72 72),(R Z190 u72 72)⟩,⟨(R (R Z1199 u88 88) u95 95),Z5424,(R (R Z1199 u88 88) u95 95),(R (R Z1199 u88 88) u95 95)⟩,⟨(R u45 Z2297 45),(R Z6524 u92 92),(R u45 Z2297 45),(R u45 Z2297 45)⟩,Z3495⟩,⟨⟨Z465,Z5058,Z465,Z465⟩,⟨(R u29 Z1474 29),Z5552,(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R u113 Z2514 113),(R Z6837 u92 92),(R u113 Z2514 113),(R u113 Z2514 113)⟩,Z3769⟩,⟨⟨(R Z693 u16 16),(R Z5164 u127 127),(R Z693 u16 16),(R Z693 u16 16)⟩,⟨Z1821,(R (R Z5707 u126 126) u127 127),Z1821,Z1821⟩,⟨(R u56 Z2736 56),(R Z7355 u108 108),(R u56 Z2736 56),(R u56 Z2736 56)⟩,(R Z4159 u103 103)⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z4623 u103 103),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1031,(R Z5319 u103 103),Z1031,Z1031⟩,⟨Z2151,Z6212,Z2151,Z2151⟩,⟨(R u45 (R u29 Z3115 29) 45),(R Z7780 u108 108),(R u45 (R u29 Z3115 29) 45),(R u45 (R u29 Z3115 29) 45)⟩⟩,⟨⟨Z262,(R (R Z4811 u72 72) u126 126),Z262,Z262⟩,⟨Z1321,Z5447,Z1321,Z1321⟩,⟨(R u109 Z2323 109),(R Z6576 u108 108),(R u109 Z2323 109),(R u109 Z2323 109)⟩,Z3563⟩,⟨⟨(R Z507 u76 76),Z5081,(R Z507 u76 76),(R Z507 u76 76)⟩,⟨(R u29 Z1564 29),(R (R Z5579 u112 112) u126 126),(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u113 Z2549 113),(R Z6866 u108 108),(R u113 Z2549 113),(R u113 Z2549 113)⟩,Z3842⟩,⟨⟨(R (R u80 (R (R Z825 u72 72) u76 76) 80) u112 112),Z5195,(R (R u80 (R (R Z825 u72 72) u76 76) 80) u112 112),(R (R u80 (R (R Z825 u72 72) u76 76) 80) u112 112)⟩,⟨Z1854,(R (R Z5795 u103 103) u127 127),Z1854,Z1854⟩,⟨(R Z2785 u126 126),(R Z7524 u108 108),(R Z2785 u126 126),(R Z2785 u126 126)⟩,Z4228⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4688 u126 126),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u93 Z1083 93),Z5345,(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z2189,Z6364,Z2189,Z2189⟩,Z3325⟩,⟨⟨Z300,(R Z4832 u72 72),Z300,Z300⟩,⟨(R (R Z1359 u92 92) u94 94),Z5488,(R (R Z1359 u92 92) u94 94),(R (R Z1359 u92 92) u94 94)⟩,⟨(R u109 Z2362 109),Z6704,(R u109 Z2362 109),(R u109 Z2362 109)⟩,Z3649⟩,⟨⟨Z556,Z5103,Z556,Z556⟩,⟨Z1723,(R Z5623 u126 126),Z1723,Z1723⟩,⟨(R u49 Z2586 49),(R (R Z7120 u40 40) u92 92),(R u49 Z2586 49),(R u49 Z2586 49)⟩,Z3878⟩,⟨⟨Z922,(R Z5220 u126 126),Z922,Z922⟩,⟨(R u109 Z1905 109),(R (R (R Z5831 u103 103) u112 112) u127 127),(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨(R (R Z2839 u103 103) u127 127),(R (R (R (R Z7636 u24 24) u88 88) u92 92) u108 108),(R (R Z2839 u103 103) u127 127),(R (R Z2839 u103 103) u127 127)⟩,(R Z4296 u112 112)⟩⟩,⟨⟨⟨(R u65 Z126 65),(R (R Z4760 u72 72) u103 103),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R (R Z1145 u88 88) u94 94),(R (R Z5392 u103 103) u112 112),(R (R Z1145 u88 88) u94 94),(R (R Z1145 u88 88) u94 94)⟩,⟨(R Z2237 u108 108),(R (R Z6456 u24 24) u88 88),(R Z2237 u108 108),(R Z2237 u108 108)⟩,Z3433⟩,⟨⟨Z354,(R (R Z4874 u72 72) u126 126),Z354,Z354⟩,⟨Z1400,(R Z5516 u112 112),Z1400,Z1400⟩,⟨(R (R Z2456 u40 40) u64 64),(R Z6799 u108 108),(R (R Z2456 u40 40) u64 64),(R (R Z2456 u40 40) u64 64)⟩,Z3722⟩,⟨⟨(R u12 Z580 12),(R Z5125 u126 126),(R u12 Z580 12),(R u12 Z580 12)⟩,⟨Z1770,Z5665,Z1770,Z1770⟩,⟨(R u56 Z2647 56),(R Z7250 u108 108),(R u56 Z2647 56),(R u56 Z2647 56)⟩,(R Z3986 u72 72)⟩,⟨⟨Z959,(R Z5245 u126 126),Z959,Z959⟩,⟨Z1964,Z5968,Z1964,Z1964⟩,⟨Z2963,(R (R (R Z7669 u24 24) u88 88) u108 108),Z2963,Z2963⟩,Z4396⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z4584 u126 126),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z997,(R Z5296 u126 126),Z997,Z997⟩,⟨(R (R (R Z2082 u72 72) u112 112) u120 120),Z6116,(R (R (R Z2082 u72 72) u112 112) u120 120),(R (R (R Z2082 u72 72) u112 112) u120 120)⟩,⟨(R u124 Z3028 124),(R Z7742 u40 40),(R u124 Z3028 124),(R u124 Z3028 124)⟩⟩,⟨⟨(R u1 Z200 1),(R Z4792 u72 72),(R u1 Z200 1),(R u1 Z200 1)⟩,⟨(R u29 Z1267 29),(R Z5430 u127 127),(R u29 Z1267 29),(R u29 Z1267 29)⟩,⟨(R u45 Z2303 45),(R Z6540 u40 40),(R u45 Z2303 45),(R u45 Z2303 45)⟩,Z3505⟩,⟨⟨(R u12 Z473 12),Z5063,(R u12 Z473 12),(R u12 Z473 12)⟩,⟨(R u93 Z1493 93),(R Z5558 u127 127),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u113 Z2518 113),Z6842,(R u113 Z2518 113),(R u113 Z2518 113)⟩,Z3793⟩,⟨⟨(R u80 Z710 80),(R (R Z5171 u103 103) u127 127),(R u80 Z710 80),(R u80 Z710 80)⟩,⟨Z1828,(R (R Z5767 u103 103) u127 127),Z1828,Z1828⟩,⟨(R u56 Z2747 56),(R Z7494 u108 108),(R u56 Z2747 56),(R u56 Z2747 56)⟩,(R Z4169 u112 112)⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R Z4631 u103 103) u112 112),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R Z1039 u92 92),(R Z5325 u126 126),(R Z1039 u92 92),(R Z1039 u92 92)⟩,⟨Z2159,(R (R Z6248 u24 24) u88 88),Z2159,Z2159⟩,(R Z3179 u64 64)⟩,⟨⟨Z281,(R Z4816 u72 72),Z281,Z281⟩,⟨Z1328,(R Z5453 u127 127),Z1328,Z1328⟩,⟨Z2329,Z6592,Z2329,Z2329⟩,Z3575⟩,⟨⟨Z512,Z5088,Z512,Z512⟩,⟨(R u29 Z1568 29),Z5592,(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R u113 Z2553 113),(R (R (R Z6975 u24 24) u88 88) u108 108),(R u113 Z2553 113),(R u113 Z2553 113)⟩,Z3852⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R Z5203 u112 112),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1863,(R Z5805 u126 126),Z1863,Z1863⟩,⟨(R u56 Z2790 56),(R (R (R Z7570 u24 24) u40 40) u88 88),(R u56 Z2790 56),(R u56 Z2790 56)⟩,(R Z4247 u126 126)⟩⟩,⟨⟨⟨(R u1 Z91 1),(R (R Z4702 u112 112) u126 126),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1114,(R Z5351 u127 127),Z1114,Z1114⟩,⟨Z2198,Z6384,Z2198,Z2198⟩,Z3331⟩,⟨⟨Z308,(R Z4842 u72 72),Z308,Z308⟩,⟨Z1368,(R Z5494 u112 112),Z1368,Z1368⟩,⟨(R u45 Z2383 45),Z6748,(R u45 Z2383 45),(R u45 Z2383 45)⟩,Z3671⟩,⟨⟨(R Z560 u76 76),Z5108,(R Z560 u76 76),(R Z560 u76 76)⟩,⟨Z1736,(R (R Z5630 u103 103) u126 126),Z1736,Z1736⟩,⟨(R u49 Z2591 49),(R Z7177 u92 92),(R u49 Z2591 49),(R u49 Z2591 49)⟩,Z3882⟩,⟨⟨Z927,Z5225,Z927,Z927⟩,⟨Z1943,(R (R Z5846 u112 112) u127 127),Z1943,Z1943⟩,⟨(R (R u56 (R (R Z2866 u24 24) u40 40) 56) u64 64),(R (R (R Z7644 u24 24) u40 40) u88 88),(R (R u56 (R (R Z2866 u24 24) u40 40) 56) u64 64),(R (R u56 (R (R Z2866 u24 24) u40 40) 56) u64 64)⟩,Z4313⟩⟩,⟨⟨⟨(R u65 Z130 65),(R (R Z4766 u72 72) u126 126),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1167,(R Z5398 u112 112),Z1167,Z1167⟩,⟨Z2241,(R (R Z6472 u24 24) u88 88),Z2241,Z2241⟩,Z3454⟩,⟨⟨(R (R (R Z378 u16 16) u24 24) u40 40),(R (R (R Z4878 u72 72) u103 103) u112 112),(R (R (R Z378 u16 16) u24 24) u40 40),(R (R (R Z378 u16 16) u24 24) u40 40)⟩,⟨(R (R Z1408 u92 92) u95 95),Z5523,(R (R Z1408 u92 92) u95 95),(R (R Z1408 u92 92) u95 95)⟩,⟨(R (R (R Z2460 u16 16) u40 40) u64 64),(R (R (R Z6818 u24 24) u88 88) u92 92),(R (R (R Z2460 u16 16) u40 40) u64 64),(R (R (R Z2460 u16 16) u40 40) u64 64)⟩,Z3735⟩,⟨⟨(R (R u12 Z587 12) u16 16),Z5131,(R (R u12 Z587 12) u16 16),(R (R u12 Z587 12) u16 16)⟩,⟨Z1788,(R Z5675 u112 112),Z1788,Z1788⟩,⟨Z2664,(R (R Z7308 u24 24) u88 88),Z2664,Z2664⟩,(R (R Z4020 u72 72) u103 103)⟩,⟨⟨Z968,(R Z5253 u112 112),Z968,Z968⟩,⟨Z1972,(R Z5988 u92 92),Z1972,Z1972⟩,⟨(R Z2970 u60 60),(R (R Z7679 u24 24) u88 88),(R Z2970 u60 60),(R Z2970 u60 60)⟩,(R Z4420 u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z4596,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1004,(R Z5302 u127 127),Z1004,Z1004⟩,⟨(R u109 Z2110 109),(R Z6144 u108 108),(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨(R u124 Z3035 124),(R Z7751 u108 108),(R u124 Z3035 124),(R u124 Z3035 124)⟩⟩,⟨⟨(R u65 Z232 65),(R Z4799 u72 72),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R u93 Z1292 93),(R Z5435 u103 103),(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨(R u109 Z2313 109),Z6548,(R u109 Z2313 109),(R u109 Z2313 109)⟩,Z3527⟩,⟨⟨Z491,(R Z5071 u126 126),Z491,Z491⟩,⟨(R u93 Z1498 93),(R (R Z5564 u103 103) u126 126),(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u49 Z2524 49),Z6851,(R u49 Z2524 49),(R u49 Z2524 49)⟩,Z3800⟩,⟨⟨(R Z746 u16 16),(R Z5178 u112 112),(R Z746 u16 16),(R Z746 u16 16)⟩,⟨Z1838,(R Z5774 u112 112),Z1838,Z1838⟩,⟨Z2754,(R (R (R Z7504 u24 24) u40 40) u88 88),Z2754,Z2754⟩,(R Z4187 u127 127)⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R Z4647 u103 103) u127 127),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u29 Z1044 29),Z5333,(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z2180,(R Z6268 u108 108),Z2180,Z2180⟩,Z3183⟩,⟨⟨Z291,(R Z4820 u72 72),Z291,Z291⟩,⟨Z1341,Z5475,Z1341,Z1341⟩,⟨(R u45 Z2333 45),(R Z6632 u108 108),(R u45 Z2333 45),(R u45 Z2333 45)⟩,Z3596⟩,⟨⟨(R u12 Z519 12),Z5093,(R u12 Z519 12),(R u12 Z519 12)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z5609 u103 103),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2557 113),(R (R Z7056 u24 24) u88 88),(R u113 Z2557 113),(R u113 Z2557 113)⟩,Z3861⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z5209,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R Z1868 u108 108),(R (R Z5816 u126 126) u127 127),(R Z1868 u108 108),(R Z1868 u108 108)⟩,⟨(R u56 Z2796 56),(R (R Z7581 u92 92) u108 108),(R u56 Z2796 56),(R u56 Z2796 56)⟩,Z4254⟩⟩,⟨⟨⟨(R u1 Z102 1),(R (R Z4708 u112 112) u127 127),(R u1 Z102 1),(R u1 Z102 1)⟩,⟨(R Z1119 u24 24),Z5373,(R Z1119 u24 24),(R Z1119 u24 24)⟩,⟨Z2209,(R (R Z6404 u24 24) u88 88),Z2209,Z2209⟩,Z3341⟩,⟨⟨Z326,(R (R Z4860 u72 72) u103 103),Z326,Z326⟩,⟨Z1375,(R (R Z5502 u112 112) u127 127),Z1375,Z1375⟩,⟨(R u45 Z2393 45),(R Z6757 u108 108),(R u45 Z2393 45),(R u45 Z2393 45)⟩,Z3680⟩,⟨⟨Z564,(R Z5114 u127 127),Z564,Z564⟩,⟨Z1754,(R Z5637 u127 127),Z1754,Z1754⟩,⟨(R u113 Z2612 113),(R (R Z7215 u24 24) u88 88),(R u113 Z2612 113),(R u113 Z2612 113)⟩,Z3886⟩,⟨⟨Z932,Z5229,Z932,Z932⟩,⟨(R Z1948 u40 40),(R (R Z5862 u126 126) u127 127),(R Z1948 u40 40),(R Z1948 u40 40)⟩,⟨(R u113 Z2928 113),(R (R Z7656 u24 24) u88 88),(R u113 Z2928 113),(R u113 Z2928 113)⟩,Z4344⟩⟩,⟨⟨⟨(R u12 Z159 12),(R Z4771 u72 72),(R u12 Z159 12),(R u12 Z159 12)⟩,⟨(R Z1172 u24 24),(R Z5407 u127 127),(R Z1172 u24 24),(R Z1172 u24 24)⟩,⟨Z2247,(R (R Z6484 u24 24) u88 88),Z2247,Z2247⟩,Z3460⟩,⟨⟨(R u65 Z441 65),(R (R Z4887 u72 72) u126 126),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u12 Z1416 12),(R Z5527 u112 112),(R u12 Z1416 12),(R u12 Z1416 12)⟩,⟨(R u113 Z2506 113),(R (R (R Z6822 u24 24) u88 88) u108 108),(R u113 Z2506 113),(R u113 Z2506 113)⟩,Z3759⟩,⟨⟨(R u45 (R u29 Z628 29) 45),(R Z5137 u127 127),(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨Z1811,(R (R Z5685 u103 103) u126 126),Z1811,Z1811⟩,⟨(R Z2677 u120 120),(R (R (R Z7335 u24 24) u40 40) u88 88),(R Z2677 u120 120),(R Z2677 u120 120)⟩,(R (R Z4043 u72 72) u126 126)⟩,⟨⟨Z979,(R Z5272 u112 112),Z979,Z979⟩,⟨Z1976,(R Z6001 u108 108),Z1976,Z1976⟩,⟨(R u124 Z2987 124),(R (R Z7689 u40 40) u92 92),(R u124 Z2987 124),(R u124 Z2987 124)⟩,(R Z4451 u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z4616 u126 126),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R Z1015 u24 24),Z5314,(R Z1015 u24 24),(R Z1015 u24 24)⟩,⟨(R u109 Z2122 109),(R Z6192 u92 92),(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨(R u128 (R u124 Z3083 124) 128),(R Z7773 u40 40),(R u128 (R u124 Z3083 124) 128),(R u128 (R u124 Z3083 124) 128)⟩⟩,⟨⟨Z249,(R (R Z4805 u72 72) u103 103),Z249,Z249⟩,⟨Z1307,(R Z5441 u126 126),Z1307,Z1307⟩,⟨(R u109 Z2318 109),(R Z6569 u40 40),(R u109 Z2318 109),(R u109 Z2318 109)⟩,Z3534⟩,⟨⟨Z503,Z5075,Z503,Z503⟩,⟨(R u29 Z1507 29),(R Z5571 u127 127),(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u49 Z2529 49),(R Z6861 u40 40),(R u49 Z2529 49),(R u49 Z2529 49)⟩,Z3827⟩,⟨⟨(R u80 Z755 80),(R (R Z5186 u112 112) u127 127),(R u80 Z755 80),(R u80 Z755 80)⟩,⟨Z1847,(R (R Z5782 u112 112) u127 127),Z1847,Z1847⟩,⟨(R (R Z2781 u120 120) u126 126),(R (R Z7508 u24 24) u88 88),(R (R Z2781 u120 120) u126 126),(R (R Z2781 u120 120) u126 126)⟩,Z4208⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4668 u126 126),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u93 Z1070 93),(R Z5339 u127 127),(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨(R Z2185 u108 108),Z6288,(R Z2185 u108 108),(R Z2185 u108 108)⟩,(R Z3235 u64 64)⟩,⟨⟨(R Z295 u72 72),(R Z4826 u72 72),(R Z295 u72 72),(R Z295 u72 72)⟩,⟨(R (R Z1354 u92 92) u94 94),(R Z5481 u103 103),(R (R Z1354 u92 92) u94 94),(R (R Z1354 u92 92) u94 94)⟩,⟨(R u45 Z2337 45),(R Z6648 u108 108),(R u45 Z2337 45),(R u45 Z2337 45)⟩,Z3633⟩,⟨⟨Z550,(R Z5097 u112 112),Z550,Z550⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z5615 u126 126),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u49 Z2576 49),(R (R (R Z7111 u24 24) u88 88) u108 108),(R u49 Z2576 49),(R u49 Z2576 49)⟩,Z3874⟩,⟨⟨Z906,(R Z5214 u103 103),Z906,Z906⟩,⟨(R u45 Z1873 45),(R (R Z5823 u103 103) u112 112),(R u45 Z1873 45),(R u45 Z1873 45)⟩,⟨(R (R (R Z2834 u103 103) u120 120) u127 127),(R Z7598 u108 108),(R (R (R Z2834 u103 103) u120 120) u127 127),(R (R (R Z2834 u103 103) u120 120) u127 127)⟩,Z4280⟩⟩,⟨⟨⟨(R u65 Z116 65),(R Z4753 u72 72),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1131,(R Z5380 u126 126),Z1131,Z1131⟩,⟨Z2230,(R Z6424 u108 108),Z2230,Z2230⟩,Z3393⟩,⟨⟨(R (R Z348 u72 72) u103 103),(R (R Z4866 u72 72) u126 126),(R (R Z348 u72 72) u103 103),(R (R Z348 u72 72) u103 103)⟩,⟨Z1383,Z5512,Z1383,Z1383⟩,⟨(R u45 Z2397 45),(R Z6772 u108 108),(R u45 Z2397 45),(R u45 Z2397 45)⟩,Z3708⟩,⟨⟨(R u12 Z573 12),(R Z5119 u103 103),(R u12 Z573 12),(R u12 Z573 12)⟩,⟨Z1761,(R (R Z5645 u112 112) u126 126),Z1761,Z1761⟩,⟨(R u113 Z2616 113),(R (R Z7233 u24 24) u88 88),(R u113 Z2616 113),(R u113 Z2616 113)⟩,(R Z3979 u72 72)⟩,⟨⟨Z941,Z5235,Z941,Z941⟩,⟨Z1960,Z5942,Z1960,Z1960⟩,⟨Z2942,(R (R (R Z7662 u24 24) u40 40) u88 88),Z2942,Z2942⟩,(R Z4351 u112 112)⟩⟩,⟨⟨⟨Z177,(R Z4778 u72 72),Z177,Z177⟩,⟨Z1193,Z5418,Z1193,Z1193⟩,⟨(R u12 Z2255 12),(R (R Z6508 u92 92) u108 108),(R u12 Z2255 12),(R u12 Z2255 12)⟩,Z3465⟩,⟨⟨Z455,(R (R Z4893 u72 72) u127 127),Z455,Z455⟩,⟨(R u29 Z1468 29),Z5545,(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u113 Z2510 113),(R (R Z6827 u24 24) u88 88),(R u113 Z2510 113),(R u113 Z2510 113)⟩,Z3763⟩,⟨⟨(R u109 (R u93 Z663 93) 109),(R Z5156 u127 127),(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨Z1815,(R Z5693 u112 112),Z1815,Z1815⟩,⟨(R u113 Z2714 113),(R (R Z7339 u24 24) u88 88),(R u113 Z2714 113),(R u113 Z2714 113)⟩,Z4132⟩,⟨⟨Z984,(R Z5280 u112 112),Z984,Z984⟩,⟨(R Z1998 u40 40),Z6012,(R Z1998 u40 40),(R Z1998 u40 40)⟩,⟨Z2999,(R (R (R Z7705 u40 40) u92 92) u108 108),Z2999,Z2999⟩,(R Z4468 u127 127)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z14 1),Z4564,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z991,(R (R Z5290 u103 103) u126 126),Z991,Z991⟩,⟨(R (R (R Z2078 u72 72) u103 103) u112 112),(R Z6060 u92 92),(R (R (R Z2078 u72 72) u103 103) u112 112),(R (R (R Z2078 u72 72) u103 103) u112 112)⟩,⟨Z3019,Z7738,Z3019,Z3019⟩⟩,⟨⟨(R Z191 u76 76),(R Z4785 u72 72),(R Z191 u76 76),(R Z191 u76 76)⟩,⟨(R Z1200 u95 95),Z5425,(R Z1200 u95 95),(R Z1200 u95 95)⟩,⟨(R u45 Z2298 45),(R Z6528 u92 92),(R u45 Z2298 45),(R u45 Z2298 45)⟩,Z3496⟩,⟨⟨(R u12 Z470 12),Z5059,(R u12 Z470 12),(R u12 Z470 12)⟩,⟨(R u29 Z1475 29),Z5553,(R u29 Z1475 29),(R u29 Z1475 29)⟩,⟨(R u113 Z2515 113),Z6839,(R u113 Z2515 113),(R u113 Z2515 113)⟩,Z3771⟩,⟨⟨(R Z694 u16 16),(R Z5166 u103 103),(R Z694 u16 16),(R Z694 u16 16)⟩,⟨Z1822,(R Z5756 u112 112),Z1822,Z1822⟩,⟨(R u56 Z2738 56),(R Z7363 u108 108),(R u56 Z2738 56),(R u56 Z2738 56)⟩,(R Z4160 u103 103)⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z4624 u103 103),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R (R Z1036 u88 88) u92 92),Z5320,(R (R Z1036 u88 88) u92 92),(R (R Z1036 u88 88) u92 92)⟩,⟨Z2153,Z6224,Z2153,Z2153⟩,⟨(R u45 (R u29 Z3121 29) 45),(R (R Z7797 u40 40) u108 108),(R u45 (R u29 Z3121 29) 45),(R u45 (R u29 Z3121 29) 45)⟩⟩,⟨⟨Z263,(R (R Z4812 u72 72) u127 127),Z263,Z263⟩,⟨Z1322,Z5448,Z1322,Z1322⟩,⟨(R u109 Z2324 109),Z6580,(R u109 Z2324 109),(R u109 Z2324 109)⟩,Z3564⟩,⟨⟨(R Z508 u76 76),(R Z5083 u112 112),(R Z508 u76 76),(R Z508 u76 76)⟩,⟨(R u29 Z1565 29),(R (R Z5580 u112 112) u127 127),(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u113 Z2550 113),(R Z6867 u108 108),(R u113 Z2550 113),(R u113 Z2550 113)⟩,Z3845⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z5198,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1856,Z5796,Z1856,Z1856⟩,⟨(R (R Z2786 u120 120) u126 126),(R Z7532 u108 108),(R (R Z2786 u120 120) u126 126),(R (R Z2786 u120 120) u126 126)⟩,Z4231⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4691 u127 127),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1091,Z5346,Z1091,Z1091⟩,⟨Z2191,Z6366,Z2191,Z2191⟩,Z3326⟩,⟨⟨Z302,(R (R Z4833 u72 72) u112 112),Z302,Z302⟩,⟨Z1360,(R Z5489 u112 112),Z1360,Z1360⟩,⟨(R u109 Z2364 109),(R (R Z6736 u24 24) u88 88),(R u109 Z2364 109),(R u109 Z2364 109)⟩,Z3656⟩,⟨⟨Z557,Z5105,Z557,Z557⟩,⟨Z1733,(R Z5624 u127 127),Z1733,Z1733⟩,⟨(R u49 Z2587 49),(R (R Z7145 u40 40) u108 108),(R u49 Z2587 49),(R u49 Z2587 49)⟩,Z3879⟩,⟨⟨Z923,(R Z5221 u127 127),Z923,Z923⟩,⟨(R u109 Z1906 109),(R (R (R Z5837 u103 103) u126 126) u127 127),(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨(R u56 Z2841 56),(R (R (R Z7637 u24 24) u88 88) u92 92),(R u56 Z2841 56),(R u56 Z2841 56)⟩,(R Z4306 u126 126)⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z4761 u72 72),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R Z1146 u94 94),(R (R Z5395 u103 103) u126 126),(R Z1146 u94 94),(R Z1146 u94 94)⟩,⟨(R Z2238 u108 108),(R (R Z6460 u24 24) u88 88),(R Z2238 u108 108),(R Z2238 u108 108)⟩,Z3434⟩,⟨⟨(R (R Z374 u16 16) u24 24),(R (R Z4875 u72 72) u127 127),(R (R Z374 u16 16) u24 24),(R (R Z374 u16 16) u24 24)⟩,⟨Z1402,(R Z5519 u126 126),Z1402,Z1402⟩,⟨(R (R Z2457 u16 16) u40 40),(R (R Z6806 u24 24) u88 88),(R (R Z2457 u16 16) u40 40),(R (R Z2457 u16 16) u40 40)⟩,Z3726⟩,⟨⟨(R u12 Z581 12),(R Z5126 u127 127),(R u12 Z581 12),(R u12 Z581 12)⟩,⟨Z1783,(R Z5667 u112 112),Z1783,Z1783⟩,⟨(R Z2652 u60 60),(R Z7258 u108 108),(R Z2652 u60 60),(R Z2652 u60 60)⟩,(R Z3992 u72 72)⟩,⟨⟨Z960,(R Z5246 u127 127),Z960,Z960⟩,⟨Z1966,Z5976,Z1966,Z1966⟩,⟨Z2964,(R (R (R Z7671 u24 24) u88 88) u108 108),Z2964,Z2964⟩,(R Z4402 u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4587 u127 127),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z998,(R Z5297 u127 127),Z998,Z998⟩,⟨Z2083,(R (R Z6124 u24 24) u88 88),Z2083,Z2083⟩,⟨(R u124 Z3029 124),(R Z7745 u40 40),(R u124 Z3029 124),(R u124 Z3029 124)⟩⟩,⟨⟨(R u1 Z207 1),(R (R Z4794 u72 72) u112 112),(R u1 Z207 1),(R u1 Z207 1)⟩,⟨(R u93 Z1281 93),Z5431,(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨(R u45 Z2304 45),(R Z6541 u108 108),(R u45 Z2304 45),(R u45 Z2304 45)⟩,Z3506⟩,⟨⟨(R u12 Z475 12),Z5064,(R u12 Z475 12),(R u12 Z475 12)⟩,⟨(R u93 Z1495 93),(R Z5559 u103 103),(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u113 Z2521 113),(R Z6848 u40 40),(R u113 Z2521 113),(R u113 Z2521 113)⟩,Z3794⟩,⟨⟨(R Z722 u94 94),(R Z5173 u112 112),(R Z722 u94 94),(R Z722 u94 94)⟩,⟨Z1832,Z5768,Z1832,Z1832⟩,⟨(R u56 Z2748 56),(R (R (R Z7501 u24 24) u88 88) u92 92),(R u56 Z2748 56),(R u56 Z2748 56)⟩,(R Z4171 u112 112)⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R Z4632 u103 103) u112 112),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R (R Z1040 u88 88) u92 92),(R Z5326 u127 127),(R (R Z1040 u88 88) u92 92),(R (R Z1040 u88 88) u92 92)⟩,⟨Z2170,(R Z6252 u92 92),Z2170,Z2170⟩,(R Z3180 u64 64)⟩,⟨⟨Z282,(R Z4817 u72 72),Z282,Z282⟩,⟨Z1330,(R Z5468 u112 112),Z1330,Z1330⟩,⟨(R u45 Z2330 45),Z6596,(R u45 Z2330 45),(R u45 Z2330 45)⟩,Z3585⟩,⟨⟨(R u12 Z513 12),Z5089,(R u12 Z513 12),(R u12 Z513 12)⟩,⟨(R u29 Z1569 29),(R Z5593 u112 112),(R u29 Z1569 29),(R u29 Z1569 29)⟩,⟨(R u113 Z2554 113),(R (R Z6977 u24 24) u88 88),(R u113 Z2554 113),(R u113 Z2554 113)⟩,Z3854⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R Z5206 u126 126),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R Z1865 u108 108),(R Z5806 u127 127),(R Z1865 u108 108),(R Z1865 u108 108)⟩,⟨(R u56 Z2792 56),(R (R (R Z7571 u24 24) u88 88) u108 108),(R u56 Z2792 56),(R u56 Z2792 56)⟩,(R Z4248 u126 126)⟩⟩,⟨⟨⟨(R u1 Z92 1),(R (R Z4703 u112 112) u126 126),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R Z1116 u24 24),Z5353,(R Z1116 u24 24),(R Z1116 u24 24)⟩,⟨Z2199,Z6388,Z2199,Z2199⟩,Z3333⟩,⟨⟨Z309,(R (R Z4844 u72 72) u112 112),Z309,Z309⟩,⟨Z1369,(R Z5497 u126 126),Z1369,Z1369⟩,⟨(R u45 Z2384 45),(R (R Z6752 u24 24) u88 88),(R u45 Z2384 45),(R u45 Z2384 45)⟩,Z3672⟩,⟨⟨(R Z561 u76 76),Z5109,(R Z561 u76 76),(R Z561 u76 76)⟩,⟨Z1749,(R (R Z5631 u103 103) u127 127),Z1749,Z1749⟩,⟨(R u113 Z2602 113),(R Z7180 u40 40),(R u113 Z2602 113),(R u113 Z2602 113)⟩,Z3883⟩,⟨⟨Z929,Z5226,Z929,Z929⟩,⟨(R Z1945 u40 40),(R (R Z5852 u126 126) u127 127),(R Z1945 u40 40),(R Z1945 u40 40)⟩,⟨(R u49 Z2895 49),(R (R (R Z7645 u24 24) u88 88) u108 108),(R u49 Z2895 49),(R u49 Z2895 49)⟩,Z4318⟩⟩,⟨⟨⟨Z141,(R (R Z4767 u72 72) u127 127),Z141,Z141⟩,⟨(R Z1169 u24 24),(R Z5401 u126 126),(R Z1169 u24 24),(R Z1169 u24 24)⟩,⟨Z2243,(R (R Z6473 u24 24) u88 88),Z2243,Z2243⟩,Z3455⟩,⟨⟨(R (R (R Z379 u16 16) u24 24) u40 40),(R (R (R Z4881 u72 72) u103 103) u126 126),(R (R (R Z379 u16 16) u24 24) u40 40),(R (R (R Z379 u16 16) u24 24) u40 40)⟩,⟨(R (R Z1409 u92 92) u95 95),(R Z5524 u103 103),(R (R Z1409 u92 92) u95 95),(R (R Z1409 u92 92) u95 95)⟩,⟨(R (R (R Z2461 u16 16) u40 40) u64 64),(R (R Z6819 u24 24) u88 88),(R (R (R Z2461 u16 16) u40 40) u64 64),(R (R (R Z2461 u16 16) u40 40) u64 64)⟩,Z3737⟩,⟨⟨(R (R u12 Z588 12) u16 16),Z5132,(R (R u12 Z588 12) u16 16),(R (R u12 Z588 12) u16 16)⟩,⟨Z1789,(R Z5678 u126 126),Z1789,Z1789⟩,⟨(R u124 Z2668 124),(R (R Z7320 u24 24) u88 88),(R u124 Z2668 124),(R u124 Z2668 124)⟩,(R Z4024 u72 72)⟩,⟨⟨Z969,(R Z5256 u126 126),Z969,Z969⟩,⟨Z1973,Z5992,Z1973,Z1973⟩,⟨(R u124 Z2975 124),(R (R Z7680 u24 24) u88 88),(R u124 Z2975 124),(R u124 Z2975 124)⟩,Z4429⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4600,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1005,(R (R Z5305 u112 112) u126 126),Z1005,Z1005⟩,⟨(R u109 Z2115 109),Z6172,(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨Z3045,(R Z7752 u108 108),Z3045,Z3045⟩⟩,⟨⟨(R u65 Z233 65),(R Z4800 u72 72),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R u93 Z1293 93),Z5436,(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨(R u109 Z2314 109),Z6556,(R u109 Z2314 109),(R u109 Z2314 109)⟩,Z3528⟩,⟨⟨Z492,(R Z5072 u127 127),Z492,Z492⟩,⟨(R (R (R u93 Z1499 93) u94 94) u95 95),(R (R Z5565 u103 103) u127 127),(R (R (R u93 Z1499 93) u94 94) u95 95),(R (R (R u93 Z1499 93) u94 94) u95 95)⟩,⟨(R u49 Z2525 49),Z6853,(R u49 Z2525 49),(R u49 Z2525 49)⟩,Z3811⟩,⟨⟨(R Z747 u16 16),(R Z5181 u126 126),(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R Z1840 u40 40),(R Z5777 u126 126),(R Z1840 u40 40),(R Z1840 u40 40)⟩,⟨Z2759,(R (R (R Z7505 u24 24) u88 88) u108 108),Z2759,Z2759⟩,(R Z4188 u127 127)⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R Z4648 u103 103) u127 127),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u29 Z1050 29),Z5334,(R u29 Z1050 29),(R u29 Z1050 29)⟩,⟨Z2182,Z6272,Z2182,Z2182⟩,(R Z3232 u64 64)⟩,⟨⟨Z292,(R (R Z4821 u72 72) u112 112),Z292,Z292⟩,⟨Z1342,(R Z5476 u112 112),Z1342,Z1342⟩,⟨(R u45 Z2334 45),(R Z6636 u108 108),(R u45 Z2334 45),(R u45 Z2334 45)⟩,Z3613⟩,⟨⟨(R u12 Z520 12),(R Z5094 u103 103),(R u12 Z520 12),(R u12 Z520 12)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5610,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2558 113),(R (R Z7083 u24 24) u88 88),(R u113 Z2558 113),(R u113 Z2558 113)⟩,Z3866⟩,⟨⟨Z883,Z5210,Z883,Z883⟩,⟨(R Z1869 u108 108),(R (R Z5818 u103 103) u112 112),(R Z1869 u108 108),(R Z1869 u108 108)⟩,⟨(R u56 Z2797 56),Z7588,(R u56 Z2797 56),(R u56 Z2797 56)⟩,Z4256⟩⟩,⟨⟨⟨(R u1 Z103 1),(R (R Z4731 u126 126) u127 127),(R u1 Z103 1),(R u1 Z103 1)⟩,⟨(R Z1121 u24 24),Z5375,(R Z1121 u24 24),(R Z1121 u24 24)⟩,⟨Z2210,(R Z6408 u92 92),Z2210,Z2210⟩,Z3357⟩,⟨⟨Z340,(R Z4861 u72 72),Z340,Z340⟩,⟨Z1376,(R (R Z5508 u126 126) u127 127),Z1376,Z1376⟩,⟨(R u45 Z2394 45),(R (R Z6767 u24 24) u88 88),(R u45 Z2394 45),(R u45 Z2394 45)⟩,Z3682⟩,⟨⟨(R u12 Z567 12),Z5115,(R u12 Z567 12),(R u12 Z567 12)⟩,⟨Z1755,(R Z5638 u112 112),Z1755,Z1755⟩,⟨(R u113 Z2613 113),(R (R (R Z7227 u24 24) u88 88) u92 92),(R u113 Z2613 113),(R u113 Z2613 113)⟩,(R Z3942 u103 103)⟩,⟨⟨Z933,(R Z5230 u112 112),Z933,Z933⟩,⟨(R Z1950 u40 40),(R (R (R Z5868 u112 112) u126 126) u127 127),(R Z1950 u40 40),(R Z1950 u40 40)⟩,⟨(R u113 Z2933 113),(R (R Z7658 u24 24) u88 88),(R u113 Z2933 113),(R u113 Z2933 113)⟩,Z4348⟩⟩,⟨⟨⟨Z160,(R Z4774 u72 72),Z160,Z160⟩,⟨(R Z1173 u24 24),(R (R Z5410 u112 112) u126 126),(R Z1173 u24 24),(R Z1173 u24 24)⟩,⟨(R u12 Z2249 12),(R (R Z6488 u24 24) u88 88),(R u12 Z2249 12),(R u12 Z2249 12)⟩,Z3462⟩,⟨⟨(R u65 Z446 65),(R (R Z4888 u72 72) u127 127),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u12 Z1421 12),(R Z5530 u126 126),(R u12 Z1421 12),(R u12 Z1421 12)⟩,⟨(R u113 Z2507 113),(R (R Z6823 u24 24) u88 88),(R u113 Z2507 113),(R u113 Z2507 113)⟩,Z3760⟩,⟨⟨(R u45 (R u29 Z634 29) 45),(R Z5149 u103 103),(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨(R Z1812 u103 103),(R (R Z5686 u103 103) u127 127),(R Z1812 u103 103),(R Z1812 u103 103)⟩,⟨(R u49 Z2682 49),(R (R (R Z7336 u24 24) u88 88) u108 108),(R u49 Z2682 49),(R u49 Z2682 49)⟩,(R (R Z4044 u72 72) u126 126)⟩,⟨⟨Z980,(R Z5275 u126 126),Z980,Z980⟩,⟨Z1989,(R Z6003 u108 108),Z1989,Z1989⟩,⟨(R u124 Z2988 124),(R (R Z7690 u92 92) u108 108),(R u124 Z2988 124),(R u124 Z2988 124)⟩,(R Z4452 u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R Z4617 u127 127),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1018,Z5315,Z1018,Z1018⟩,⟨Z2136,Z6196,Z2136,Z2136⟩,⟨(R u128 (R u124 Z3089 124) 128),(R Z7774 u40 40),(R u128 (R u124 Z3089 124) 128),(R u128 (R u124 Z3089 124) 128)⟩⟩,⟨⟨Z258,(R Z4806 u72 72),Z258,Z258⟩,⟨Z1309,(R Z5442 u127 127),Z1309,Z1309⟩,⟨(R u109 Z2319 109),(R Z6572 u40 40),(R u109 Z2319 109),(R u109 Z2319 109)⟩,Z3536⟩,⟨⟨Z504,Z5076,Z504,Z504⟩,⟨(R u29 Z1508 29),(R Z5572 u112 112),(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u49 Z2530 49),(R Z6863 u108 108),(R u49 Z2530 49),(R u49 Z2530 49)⟩,Z3829⟩,⟨⟨(R u80 Z759 80),(R (R Z5192 u126 126) u127 127),(R u80 Z759 80),(R u80 Z759 80)⟩,⟨Z1848,(R (R Z5788 u126 126) u127 127),Z1848,Z1848⟩,⟨(R (R Z2782 u120 120) u126 126),(R (R Z7510 u24 24) u88 88),(R (R Z2782 u120 120) u126 126),(R (R Z2782 u120 120) u126 126)⟩,Z4215⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4671 u127 127),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u93 Z1076 93),Z5340,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨(R Z2186 u108 108),Z6352,(R Z2186 u108 108),(R Z2186 u108 108)⟩,Z3317⟩,⟨⟨(R Z296 u72 72),(R Z4828 u72 72),(R Z296 u72 72),(R Z296 u72 72)⟩,⟨(R (R Z1355 u92 92) u94 94),(R (R Z5483 u103 103) u112 112),(R (R Z1355 u92 92) u94 94),(R (R Z1355 u92 92) u94 94)⟩,⟨(R u45 Z2338 45),Z6664,(R u45 Z2338 45),(R u45 Z2338 45)⟩,Z3639⟩,⟨⟨Z551,(R Z5100 u126 126),Z551,Z551⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z5616 u127 127),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u49 Z2577 49),(R (R Z7112 u24 24) u88 88),(R u49 Z2577 49),(R u49 Z2577 49)⟩,Z3875⟩,⟨⟨Z907,Z5215,Z907,Z907⟩,⟨(R u45 Z1880 45),(R (R Z5826 u103 103) u126 126),(R u45 Z1880 45),(R u45 Z1880 45)⟩,⟨(R (R Z2835 u120 120) u127 127),(R (R (R Z7633 u24 24) u88 88) u92 92),(R (R Z2835 u120 120) u127 127),(R (R Z2835 u120 120) u127 127)⟩,Z4288⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z4754 u72 72),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1140,(R Z5381 u127 127),Z1140,Z1140⟩,⟨Z2231,Z6440,Z2231,Z2231⟩,Z3395⟩,⟨⟨(R (R Z349 u72 72) u103 103),(R (R Z4867 u72 72) u127 127),(R (R Z349 u72 72) u103 103),(R (R Z349 u72 72) u103 103)⟩,⟨Z1384,(R Z5513 u103 103),Z1384,Z1384⟩,⟨(R u45 Z2398 45),Z6777,(R u45 Z2398 45),(R u45 Z2398 45)⟩,Z3710⟩,⟨⟨(R u12 Z574 12),Z5120,(R u12 Z574 12),(R u12 Z574 12)⟩,⟨Z1762,(R (R Z5646 u112 112) u127 127),Z1762,Z1762⟩,⟨(R u113 Z2617 113),(R (R Z7240 u40 40) u92 92),(R u113 Z2617 113),(R u113 Z2617 113)⟩,(R Z3980 u72 72)⟩,⟨⟨Z953,Z5238,Z953,Z953⟩,⟨Z1961,Z5956,Z1961,Z1961⟩,⟨Z2946,(R (R (R Z7663 u24 24) u40 40) u88 88),Z2946,Z2946⟩,(R Z4352 u112 112)⟩⟩,⟨⟨⟨Z183,(R (R Z4779 u72 72) u112 112),Z183,Z183⟩,⟨(R (R Z1195 u88 88) u95 95),Z5419,(R (R Z1195 u88 88) u95 95),(R (R Z1195 u88 88) u95 95)⟩,⟨(R u12 Z2257 12),(R Z6512 u92 92),(R u12 Z2257 12),(R u12 Z2257 12)⟩,Z3488⟩,⟨⟨Z459,(R (R (R Z4896 u72 72) u112 112) u126 126),Z459,Z459⟩,⟨(R u29 Z1470 29),(R Z5546 u112 112),(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R u113 Z2511 113),(R Z6830 u92 92),(R u113 Z2511 113),(R u113 Z2511 113)⟩,Z3764⟩,⟨⟨(R u109 (R u93 Z664 93) 109),Z5159,(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R Z1817 u103 103),(R Z5697 u127 127),(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R u113 Z2719 113),(R (R Z7341 u24 24) u88 88),(R u113 Z2719 113),(R u113 Z2719 113)⟩,Z4136⟩,⟨⟨Z985,(R Z5283 u126 126),Z985,Z985⟩,⟨(R Z1999 u40 40),Z6016,(R Z1999 u40 40),(R Z1999 u40 40)⟩,⟨Z3011,(R Z7733 u40 40),Z3011,Z3011⟩,Z4476⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z4568,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z992,(R (R Z5291 u103 103) u127 127),Z992,Z992⟩,⟨(R (R (R (R Z2080 u72 72) u103 103) u112 112) u120 120),(R Z6074 u108 108),(R (R (R (R Z2080 u72 72) u103 103) u112 112) u120 120),(R (R (R (R Z2080 u72 72) u103 103) u112 112) u120 120)⟩,⟨(R Z3020 u60 60),Z7739,(R Z3020 u60 60),(R Z3020 u60 60)⟩⟩,⟨⟨(R (R Z192 u72 72) u76 76),(R Z4786 u72 72),(R (R Z192 u72 72) u76 76),(R (R Z192 u72 72) u76 76)⟩,⟨Z1254,(R Z5426 u112 112),Z1254,Z1254⟩,⟨(R u45 Z2299 45),Z6534,(R u45 Z2299 45),(R u45 Z2299 45)⟩,Z3498⟩,⟨⟨(R u12 Z471 12),Z5060,(R u12 Z471 12),(R u12 Z471 12)⟩,⟨(R u29 Z1476 29),(R Z5554 u112 112),(R u29 Z1476 29),(R u29 Z1476 29)⟩,⟨(R u113 Z2516 113),(R Z6840 u40 40),(R u113 Z2516 113),(R u113 Z2516 113)⟩,Z3773⟩,⟨⟨(R Z695 u16 16),(R (R Z5167 u103 103) u112 112),(R Z695 u16 16),(R Z695 u16 16)⟩,⟨Z1826,(R (R Z5763 u103 103) u112 112),Z1826,Z1826⟩,⟨Z2743,(R (R Z7370 u40 40) u108 108),Z2743,Z2743⟩,Z4163⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4627 u103 103),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R (R Z1037 u88 88) u92 92),Z5321,(R (R Z1037 u88 88) u92 92),(R (R Z1037 u88 88) u92 92)⟩,⟨Z2156,Z6228,Z2156,Z2156⟩,⟨(R u109 (R u93 Z3150 93) 109),(R (R Z7799 u40 40) u108 108),(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨Z267,(R Z4813 u72 72),Z267,Z267⟩,⟨Z1323,(R Z5449 u112 112),Z1323,Z1323⟩,⟨(R u109 Z2325 109),Z6584,(R u109 Z2325 109),(R u109 Z2325 109)⟩,Z3566⟩,⟨⟨(R Z509 u76 76),(R Z5086 u126 126),(R Z509 u76 76),(R Z509 u76 76)⟩,⟨(R u29 Z1566 29),(R (R Z5586 u126 126) u127 127),(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R u113 Z2551 113),(R (R (R Z6971 u24 24) u88 88) u92 92),(R u113 Z2551 113),(R u113 Z2551 113)⟩,Z3847⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z5199,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1857,(R Z5797 u112 112),Z1857,Z1857⟩,⟨Z2787,(R (R (R Z7567 u24 24) u88 88) u92 92),Z2787,Z2787⟩,(R Z4235 u112 112)⟩⟩,⟨⟨⟨Z88,(R Z4692 u127 127),Z88,Z88⟩,⟨Z1095,(R Z5347 u112 112),Z1095,Z1095⟩,⟨Z2194,Z6368,Z2194,Z2194⟩,Z3327⟩,⟨⟨Z304,(R (R Z4836 u72 72) u126 126),Z304,Z304⟩,⟨Z1364,(R Z5492 u126 126),Z1364,Z1364⟩,⟨(R (R Z2381 u112 112) u126 126),(R Z6740 u40 40),(R (R Z2381 u112 112) u126 126),(R (R Z2381 u112 112) u126 126)⟩,Z3665⟩,⟨⟨Z558,Z5106,Z558,Z558⟩,⟨Z1734,(R Z5625 u103 103),Z1734,Z1734⟩,⟨(R u49 Z2589 49),(R Z7148 u40 40),(R u49 Z2589 49),(R u49 Z2589 49)⟩,Z3880⟩,⟨⟨Z924,Z5222,Z924,Z924⟩,⟨(R Z1920 u103 103),(R Z5841 u126 126),(R Z1920 u103 103),(R Z1920 u103 103)⟩,⟨(R (R u56 (R (R Z2864 u24 24) u40 40) 56) u64 64),(R (R (R Z7638 u24 24) u88 88) u92 92),(R (R u56 (R (R Z2864 u24 24) u40 40) 56) u64 64),(R (R u56 (R (R Z2864 u24 24) u40 40) 56) u64 64)⟩,(R Z4308 u126 126)⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z4762 u72 72),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R (R Z1147 u88 88) u94 94),(R (R Z5396 u103 103) u127 127),(R (R Z1147 u88 88) u94 94),(R (R Z1147 u88 88) u94 94)⟩,⟨(R Z2239 u108 108),(R (R (R Z6464 u24 24) u40 40) u88 88),(R Z2239 u108 108),(R Z2239 u108 108)⟩,Z3451⟩,⟨⟨(R (R Z375 u16 16) u40 40),(R (R Z4876 u72 72) u103 103),(R (R Z375 u16 16) u40 40),(R (R Z375 u16 16) u40 40)⟩,⟨Z1406,(R Z5520 u127 127),Z1406,Z1406⟩,⟨(R (R Z2458 u16 16) u64 64),(R Z6807 u92 92),(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩,Z3729⟩,⟨⟨(R u12 Z585 12),Z5128,(R u12 Z585 12),(R u12 Z585 12)⟩,⟨Z1784,(R Z5670 u126 126),Z1784,Z1784⟩,⟨(R u124 Z2662 124),(R (R Z7265 u40 40) u108 108),(R u124 Z2662 124),(R u124 Z2662 124)⟩,(R Z3996 u72 72)⟩,⟨⟨Z962,Z5248,Z962,Z962⟩,⟨Z1969,Z5980,Z1969,Z1969⟩,⟨Z2965,(R (R Z7673 u24 24) u88 88),Z2965,Z2965⟩,(R Z4404 u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4588 u127 127),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z999,(R Z5298 u112 112),Z999,Z999⟩,⟨(R u45 Z2084 45),Z6132,(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨(R u124 Z3033 124),(R Z7746 u40 40),(R u124 Z3033 124),(R u124 Z3033 124)⟩⟩,⟨⟨(R u65 Z221 65),(R (R Z4797 u72 72) u126 126),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u93 Z1286 93),Z5433,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R u45 Z2305 45),(R Z6542 u108 108),(R u45 Z2305 45),(R u45 Z2305 45)⟩,Z3512⟩,⟨⟨Z476,Z5066,Z476,Z476⟩,⟨(R u93 Z1496 93),(R Z5560 u103 103),(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨Z2522,(R Z6849 u108 108),Z2522,Z2522⟩,Z3797⟩,⟨⟨Z724,(R Z5176 u126 126),Z724,Z724⟩,⟨Z1833,(R Z5769 u112 112),Z1833,Z1833⟩,⟨(R u56 Z2749 56),(R (R Z7502 u24 24) u88 88),(R u56 Z2749 56),(R u56 Z2749 56)⟩,(R Z4172 u112 112)⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R Z4643 u103 103) u126 126),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R (R Z1041 u88 88) u92 92),Z5327,(R (R Z1041 u88 88) u92 92),(R (R Z1041 u88 88) u92 92)⟩,⟨Z2171,Z6256,Z2171,Z2171⟩,(R Z3181 u64 64)⟩,⟨⟨Z283,(R (R Z4818 u72 72) u103 103),Z283,Z283⟩,⟨Z1332,(R Z5472 u127 127),Z1332,Z1332⟩,⟨(R u45 Z2331 45),(R (R Z6604 u40 40) u108 108),(R u45 Z2331 45),(R u45 Z2331 45)⟩,Z3589⟩,⟨⟨(R u12 Z517 12),Z5090,(R u12 Z517 12),(R u12 Z517 12)⟩,⟨Z1659,(R Z5596 u126 126),Z1659,Z1659⟩,⟨(R u113 Z2555 113),(R (R Z6978 u24 24) u88 88),(R u113 Z2555 113),(R u113 Z2555 113)⟩,Z3855⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R Z5207 u127 127),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R Z1866 u108 108),(R (R Z5809 u112 112) u126 126),(R Z1866 u108 108),(R Z1866 u108 108)⟩,⟨(R u56 Z2793 56),(R (R Z7572 u24 24) u88 88),(R u56 Z2793 56),(R u56 Z2793 56)⟩,(R Z4251 u127 127)⟩⟩,⟨⟨⟨(R u1 Z100 1),(R (R Z4704 u112 112) u126 126),(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R Z1117 u24 24),(R Z5358 u112 112),(R Z1117 u24 24),(R Z1117 u24 24)⟩,⟨Z2203,Z6392,Z2203,Z2203⟩,Z3335⟩,⟨⟨Z310,(R (R Z4847 u72 72) u126 126),Z310,Z310⟩,⟨Z1370,(R Z5498 u127 127),Z1370,Z1370⟩,⟨(R u45 Z2385 45),(R Z6753 u92 92),(R u45 Z2385 45),(R u45 Z2385 45)⟩,Z3675⟩,⟨⟨(R Z562 u76 76),(R Z5110 u112 112),(R Z562 u76 76),(R Z562 u76 76)⟩,⟨Z1751,(R Z5633 u112 112),Z1751,Z1751⟩,⟨(R u113 Z2604 113),(R Z7181 u108 108),(R u113 Z2604 113),(R u113 Z2604 113)⟩,Z3884⟩,⟨⟨Z930,(R Z5227 u103 103),Z930,Z930⟩,⟨(R Z1946 u40 40),(R (R Z5855 u112 112) u126 126),(R Z1946 u40 40),(R Z1946 u40 40)⟩,⟨(R u49 Z2901 49),(R (R Z7648 u24 24) u88 88),(R u49 Z2901 49),(R u49 Z2901 49)⟩,Z4332⟩⟩,⟨⟨⟨(R u12 Z146 12),(R Z4769 u72 72),(R u12 Z146 12),(R u12 Z146 12)⟩,⟨(R Z1170 u24 24),(R Z5402 u127 127),(R Z1170 u24 24),(R Z1170 u24 24)⟩,⟨Z2244,(R (R Z6476 u24 24) u88 88),Z2244,Z2244⟩,Z3456⟩,⟨⟨(R u65 Z434 65),(R (R (R Z4882 u72 72) u103 103) u127 127),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R (R Z1411 u92 92) u95 95),Z5525,(R (R Z1411 u92 92) u95 95),(R (R Z1411 u92 92) u95 95)⟩,⟨(R u49 Z2492 49),(R (R Z6820 u24 24) u88 88),(R u49 Z2492 49),(R u49 Z2492 49)⟩,Z3756⟩,⟨⟨(R (R u12 Z590 12) u16 16),(R Z5133 u112 112),(R (R u12 Z590 12) u16 16),(R (R u12 Z590 12) u16 16)⟩,⟨Z1799,(R Z5679 u127 127),Z1799,Z1799⟩,⟨(R u124 Z2669 124),(R (R (R Z7332 u24 24) u88 88) u92 92),(R u124 Z2669 124),(R u124 Z2669 124)⟩,(R (R Z4031 u72 72) u112 112)⟩,⟨⟨Z970,(R Z5257 u127 127),Z970,Z970⟩,⟨Z1974,Z5996,Z1974,Z1974⟩,⟨(R u124 Z2976 124),(R (R Z7683 u24 24) u88 88),(R u124 Z2976 124),(R u124 Z2976 124)⟩,Z4444⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z4602 u112 112),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1009,(R (R Z5306 u112 112) u127 127),Z1009,Z1009⟩,⟨(R u109 Z2116 109),Z6180,(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨(R Z3051 u127 127),(R (R Z7769 u40 40) u108 108),(R Z3051 u127 127),(R Z3051 u127 127)⟩⟩,⟨⟨Z244,(R Z4801 u72 72),Z244,Z244⟩,⟨(R u93 Z1299 93),Z5437,(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨(R u109 Z2315 109),Z6560,(R u109 Z2315 109),(R u109 Z2315 109)⟩,Z3531⟩,⟨⟨Z495,Z5073,Z495,Z495⟩,⟨(R u29 Z1505 29),(R Z5567 u112 112),(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u49 Z2526 49),(R (R Z6856 u40 40) u108 108),(R u49 Z2526 49),(R u49 Z2526 49)⟩,Z3823⟩,⟨⟨(R Z748 u16 16),(R Z5182 u127 127),(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R Z1844 u40 40),(R Z5778 u127 127),(R Z1844 u40 40),(R Z1844 u40 40)⟩,⟨Z2770,(R (R Z7506 u24 24) u88 88),Z2770,Z2770⟩,Z4190⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4652,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u29 Z1057 29),(R Z5335 u112 112),(R u29 Z1057 29),(R u29 Z1057 29)⟩,⟨(R Z2183 u108 108),Z6276,(R Z2183 u108 108),(R Z2183 u108 108)⟩,(R Z3233 u64 64)⟩,⟨⟨Z293,(R (R Z4824 u72 72) u126 126),Z293,Z293⟩,⟨Z1343,(R Z5479 u126 126),Z1343,Z1343⟩,⟨(R u45 Z2335 45),(R Z6640 u108 108),(R u45 Z2335 45),(R u45 Z2335 45)⟩,Z3620⟩,⟨⟨(R u12 Z522 12),Z5095,(R u12 Z522 12),(R u12 Z522 12)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5611,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨Z2574,(R (R (R Z7107 u24 24) u88 88) u92 92),Z2574,Z2574⟩,Z3868⟩,⟨⟨Z894,Z5212,Z894,Z894⟩,⟨(R Z1870 u108 108),(R (R Z5821 u103 103) u126 126),(R Z1870 u108 108),(R Z1870 u108 108)⟩,⟨Z2801,(R Z7589 u40 40),Z2801,Z2801⟩,Z4258⟩⟩,⟨⟨⟨(R u1 Z104 1),(R (R Z4732 u126 126) u127 127),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1127,Z5376,Z1127,Z1127⟩,⟨Z2211,Z6412,Z2211,Z2211⟩,Z3375⟩,⟨⟨Z343,(R Z4862 u72 72),Z343,Z343⟩,⟨Z1380,Z5509,Z1380,Z1380⟩,⟨(R u45 Z2395 45),(R Z6768 u92 92),(R u45 Z2395 45),(R u45 Z2395 45)⟩,Z3684⟩,⟨⟨(R u12 Z568 12),Z5117,(R u12 Z568 12),(R u12 Z568 12)⟩,⟨Z1756,(R Z5641 u126 126),Z1756,Z1756⟩,⟨(R u113 Z2614 113),(R (R (R Z7230 u24 24) u40 40) u88 88),(R u113 Z2614 113),(R u113 Z2614 113)⟩,Z3946⟩,⟨⟨Z934,(R Z5233 u126 126),Z934,Z934⟩,⟨Z1951,Z5886,Z1951,Z1951⟩,⟨(R u113 Z2934 113),(R (R (R (R Z7660 u24 24) u40 40) u88 88) u108 108),(R u113 Z2934 113),(R u113 Z2934 113)⟩,(R Z4349 u112 112)⟩⟩,⟨⟨⟨(R u12 Z161 12),(R Z4775 u72 72),(R u12 Z161 12),(R u12 Z161 12)⟩,⟨Z1186,(R (R Z5411 u112 112) u127 127),Z1186,Z1186⟩,⟨(R u12 Z2251 12),(R Z6496 u92 92),(R u12 Z2251 12),(R u12 Z2251 12)⟩,Z3463⟩,⟨⟨(R u65 Z447 65),(R (R Z4889 u72 72) u112 112),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u12 Z1427 12),(R Z5531 u127 127),(R u12 Z1427 12),(R u12 Z1427 12)⟩,⟨(R u113 Z2508 113),(R (R Z6824 u24 24) u88 88),(R u113 Z2508 113),(R u113 Z2508 113)⟩,Z3761⟩,⟨⟨(R u109 (R u93 Z654 93) 109),(R Z5152 u112 112),(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨(R Z1813 u103 103),(R Z5688 u112 112),(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨(R u113 Z2708 113),(R (R Z7337 u24 24) u88 88),(R u113 Z2708 113),(R u113 Z2708 113)⟩,Z4123⟩,⟨⟨Z981,(R Z5276 u127 127),Z981,Z981⟩,⟨Z1990,(R Z6004 u108 108),Z1990,Z1990⟩,⟨Z2992,(R (R Z7697 u40 40) u92 92),Z2992,Z2992⟩,(R Z4462 u126 126)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R Z4619 u127 127),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1019,Z5317,Z1019,Z1019⟩,⟨Z2144,Z6200,Z2144,Z2144⟩,⟨(R u124 (R (R Z3102 u92 92) u108 108) 124),(R Z7776 u108 108),(R u124 (R (R Z3102 u92 92) u108 108) 124),(R u124 (R (R Z3102 u92 92) u108 108) 124)⟩⟩,⟨⟨Z259,(R Z4807 u72 72),Z259,Z259⟩,⟨Z1316,Z5445,Z1316,Z1316⟩,⟨(R u109 Z2320 109),(R Z6573 u108 108),(R u109 Z2320 109),(R u109 Z2320 109)⟩,Z3540⟩,⟨⟨Z505,Z5078,Z505,Z505⟩,⟨(R u29 Z1509 29),(R Z5575 u126 126),(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u49 Z2531 49),(R Z6864 u108 108),(R u49 Z2531 49),(R u49 Z2531 49)⟩,Z3830⟩,⟨⟨(R Z776 u95 95),Z5193,(R Z776 u95 95),(R Z776 u95 95)⟩,⟨Z1850,(R (R Z5791 u103 103) u112 112),Z1850,Z1850⟩,⟨(R Z2783 u120 120),(R (R Z7515 u92 92) u108 108),(R Z2783 u120 120),(R Z2783 u120 120)⟩,(R Z4224 u103 103)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4672 u127 127),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u93 Z1077 93),Z5342,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z2187,(R (R Z6356 u24 24) u88 88),Z2187,Z2187⟩,Z3318⟩,⟨⟨(R Z297 u72 72),(R (R Z4830 u72 72) u103 103),(R Z297 u72 72),(R Z297 u72 72)⟩,⟨(R (R Z1356 u92 92) u94 94),(R (R Z5486 u103 103) u126 126),(R (R Z1356 u92 92) u94 94),(R (R Z1356 u92 92) u94 94)⟩,⟨(R u45 Z2339 45),Z6680,(R u45 Z2339 45),(R u45 Z2339 45)⟩,Z3641⟩,⟨⟨Z554,(R Z5101 u127 127),Z554,Z554⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5619,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u49 Z2578 49),(R (R Z7114 u24 24) u88 88),(R u49 Z2578 49),(R u49 Z2578 49)⟩,Z3876⟩,⟨⟨Z920,Z5216,Z920,Z920⟩,⟨(R u45 Z1885 45),(R (R Z5827 u103 103) u127 127),(R u45 Z1885 45),(R u45 Z1885 45)⟩,⟨(R (R (R Z2837 u103 103) u120 120) u127 127),(R (R (R Z7634 u24 24) u88 88) u92 92),(R (R (R Z2837 u103 103) u120 120) u127 127),(R (R (R Z2837 u103 103) u120 120) u127 127)⟩,Z4292⟩⟩,⟨⟨⟨(R u65 Z118 65),(R Z4755 u72 72),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R (R Z1142 u88 88) u94 94),(R Z5385 u112 112),(R (R Z1142 u88 88) u94 94),(R (R Z1142 u88 88) u94 94)⟩,⟨Z2235,Z6444,Z2235,Z2235⟩,Z3399⟩,⟨⟨(R (R Z350 u72 72) u103 103),(R (R Z4868 u72 72) u103 103),(R (R Z350 u72 72) u103 103),(R (R Z350 u72 72) u103 103)⟩,⟨Z1385,Z5514,Z1385,Z1385⟩,⟨(R u109 Z2421 109),(R (R Z6794 u24 24) u88 88),(R u109 Z2421 109),(R u109 Z2421 109)⟩,Z3716⟩,⟨⟨(R u12 Z575 12),Z5121,(R u12 Z575 12),(R u12 Z575 12)⟩,⟨Z1763,(R (R Z5652 u126 126) u127 127),Z1763,Z1763⟩,⟨Z2626,(R (R Z7241 u92 92) u108 108),Z2626,Z2626⟩,(R Z3983 u72 72)⟩,⟨⟨Z954,Z5241,Z954,Z954⟩,⟨Z1962,Z5960,Z1962,Z1962⟩,⟨Z2953,(R (R (R Z7667 u24 24) u88 88) u108 108),Z2953,Z2953⟩,(R Z4364 u126 126)⟩⟩,⟨⟨⟨(R (R Z188 u72 72) u76 76),(R (R Z4782 u72 72) u126 126),(R (R Z188 u72 72) u76 76),(R (R Z188 u72 72) u76 76)⟩,⟨(R (R Z1196 u88 88) u95 95),Z5422,(R (R Z1196 u88 88) u95 95),(R (R Z1196 u88 88) u95 95)⟩,⟨(R u12 Z2260 12),(R Z6516 u92 92),(R u12 Z2260 12),(R u12 Z2260 12)⟩,Z3489⟩,⟨⟨(R u12 Z460 12),(R (R (R Z4897 u72 72) u112 112) u127 127),(R u12 Z460 12),(R u12 Z460 12)⟩,⟨(R u29 Z1471 29),(R Z5549 u126 126),(R u29 Z1471 29),(R u29 Z1471 29)⟩,⟨(R u113 Z2512 113),(R (R Z6831 u40 40) u92 92),(R u113 Z2512 113),(R u113 Z2512 113)⟩,Z3765⟩,⟨⟨Z671,(R Z5160 u112 112),Z671,Z671⟩,⟨Z1818,(R (R Z5700 u112 112) u126 126),Z1818,Z1818⟩,⟨Z2731,(R (R Z7345 u40 40) u92 92),Z2731,Z2731⟩,Z4143⟩,⟨⟨Z986,(R Z5284 u127 127),Z986,Z986⟩,⟨(R Z2001 u40 40),Z6020,(R Z2001 u40 40),(R Z2001 u40 40)⟩,⟨Z3015,(R Z7734 u108 108),Z3015,Z3015⟩,(R Z4493 u112 112)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p26208 ok26208)
