import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H1_R1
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
private def s18487 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 6715398563727063498796) (lf 57349) (lf 57349)) (node (lf 31339638579221) (lf 1130533262130511942) (lf 31339638579221) (lf 31339638579221)) (lf 6241820749) (lf 3490079)) (node (node (lf 3020136461) (lf 7896125293534955274286) (lf 3020136461) (lf 3020136461)) (node (lf 1548349) (lf 7674638245168773726220) (lf 1548349) (lf 1548349)) (lf 7449927719) (lf 3252619)) (node (node (lf 118209782145171) (lf 9298167931624653324364) (lf 118209782145171) (lf 118209782145171)) (node (lf 127008023060679) (lf 107763145932836) (lf 127008023060679) (lf 127008023060679)) (lf 16040960233) (lf 7527136358968959959068)) (node (node (lf 3154485291) (lf 10403086356) (lf 3154485291) (lf 3154485291)) (lf 14027432137) (lf 135256306679992) (lf 139648580960286))) (node (node (node (lf 4630683653) (lf 9297978762848117375020) (lf 4630683653) (lf 4630683653)) (node (lf 1499191) (lf 16846274670) (lf 1499191) (lf 1499191)) (lf 6510338135) (lf 3424567)) (node (node (lf 2080497675) (lf 112162266251316) (lf 2080497675) (lf 2080497675)) (node (lf 16980091061) (lf 8707908114877520871436) (lf 16980091061) (lf 16980091061)) (lf 197919140266084) (lf 3211649)) (node (node (lf 1302683) (lf 1130531058946473992) (lf 1302683) (lf 1302683)) (node (lf 57729259970569) (lf 107763951239216) (lf 57729259970569) (lf 57729259970569)) (lf 7986913395) (lf 9298113862040845713436)) (node (node (lf 130304007577765) (lf 1130504672680280102) (lf 130304007577765) (lf 130304007577765)) (lf 134704470319301) (lf 1139548160517701820) (lf 98967723868206))) (node (node (node (lf 4764803079) (lf 7896125292435443646508) (lf 4764803079) (lf 4764803079)) (node (lf 9076626847213796245654) (lf 7674485120582419595272) (lf 9076626847213796245654) (lf 9076626847213796245654)) (lf 15101305041) (lf 3293509)) (node (node (lf 5436219407) (lf 138550679928886) (lf 5436219407) (lf 5436219407)) (node (lf 12953575607) (lf 130851414065166) (lf 12953575607) (lf 12953575607)) (lf 15772246187) (lf 109961632350236)) (node (node (lf 10671546511) (lf 1062934733606715404) (lf 10671546511) (lf 10671546511)) (node (lf 15772262603) (lf 127556503011396) (lf 15772262603) (lf 15772262603)) (lf 16980549813) (lf 7084324430306089467934)) (node (node (lf 97318524477583) (lf 1130512369932877872) (lf 97318524477583) (lf 97318524477583)) (lf 135804653068487) (lf 3187075) (lf 105565330604086))) (node (node (node (lf 13356032135) (lf 7896026214343152943150) (lf 13356032135) (lf 13356032135)) (node (lf 1564861) (lf 8559928838321111941132) (lf 1564861) (lf 1564861)) (lf 7047258149) (lf 3473761)) (node (node (lf 14295408787) (lf 9371909865326282195008) (lf 14295408787) (lf 14295408787)) (node (lf 11953940565911115726917) (lf 8707610882799672016918) (lf 11953940565911115726917) (lf 11953940565911115726917)) (lf 16980484269) (lf 7084333436405832597532)) (node (node (lf 125906229502117) (lf 936833944174329870) (lf 125906229502117) (lf 125906229502117)) (lf 114912724033677) (lf 17114783959) (lf 9297978755151535980574)) (node (node (lf 4362477613) (lf 891820488761327684) (lf 4362477613) (lf 4362477613)) (lf 1810587) (lf 3408145) (lf 138551887888456)))) (node (node (node (node (lf 1204357) (lf 95669054717996) (lf 1204357) (lf 1204357)) (node (lf 64325255864341) (lf 1130538759688732742) (lf 64325255864341) (lf 64325255864341)) (lf 8389369885) (lf 3162407)) (node (node (lf 95118293049483) (lf 138550143057966) (lf 95118293049483) (lf 95118293049483)) (node (lf 8389140541) (lf 7674728317161321299980) (lf 8389140541) (lf 8389140541)) (lf 16040927463) (lf 3219847)) (node (node (lf 10134659209) (lf 123159664394326) (lf 10134659209) (lf 10134659209)) (node (lf 126457260597382) (lf 129753378816036) (lf 126457260597382) (lf 126457260597382)) (lf 16040927409) (lf 9371810766343270563868)) (node (node (lf 11745452171) (lf 1130500273559961622) (lf 11745452171) (lf 11745452171)) (lf 5839167571) (lf 1040507) (lf 9371909846634584522782))) (node (node (node (lf 13221568645) (lf 105564659515436) (lf 13221568645) (lf 13221568645)) (node (lf 65424767508503) (lf 1130537662458789992) (lf 65424767508503) (lf 65424767508503)) (lf 6376054815) (lf 3473723)) (node (node (lf 3154370575) (lf 117659824472116) (lf 3154370575) (lf 3154370575)) (node (lf 9298023808193998979228) (lf 7674521152677973508110) (lf 9298023808193998979228) (lf 9298023808193998979228)) (lf 197919140249672) (lf 6346391615862070296604)) (node (node (lf 10478164980977407000588) (lf 698136016963354636) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 128107132035271) (lf 129754184122416) (lf 128107132035271) (lf 128107132035271)) (lf 16577880243) (lf 9372080982320913285148)) (node (node (lf 8707709976289488486564) (lf 936839992360697894) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 134704470204565) (lf 1148555360443678942) (lf 112161863598126))) (node (node (node (lf 2617434119) (lf 138550008840236) (lf 2617434119) (lf 2617434119)) (node (lf 35737953558581) (lf 91268592222216) (lf 35737953558581) (lf 35737953558581)) (lf 942181) (lf 3227975)) (node (node (lf 5436219401) (lf 7822320312737077985344) (lf 5436219401) (lf 5436219401)) (node (lf 17114325175) (lf 101165002326036) (lf 17114325175) (lf 17114325175)) (lf 68726792233005) (lf 138548935098396)) (node (node (lf 1302685) (lf 1130538755796418572) (lf 1302685) (lf 1302685)) (node (lf 1679437) (lf 114362497499206) (lf 1679437) (lf 1679437)) (lf 139104664461525) (lf 9297933719155262193694)) (node (node (lf 131403384938639) (lf 16845766704) (lf 131403384938639) (lf 131403384938639)) (lf 1108007568553951382) (lf 3293443) (lf 109964048269376))) (node (node (node (lf 1188989884648439812) (lf 7527136368864564609070) (lf 1188989884648439812) (lf 1188989884648439812)) (node (lf 2056381) (lf 6125057699778824273932) (lf 2056381) (lf 2056381)) (lf 15638241445) (lf 3195235)) (node (node (lf 14295670933) (lf 117661166649416) (lf 14295670933) (lf 14295670933)) (node (lf 125907840344261) (lf 7674638250666331865110) (lf 125907840344261) (lf 125907840344261)) (lf 139104127393965) (lf 9297942725255005323292)) (node (node (lf 125355869642884) (lf 16845488142) (lf 125355869642884) (lf 125355869642884)) (lf 130305886822541) (lf 16577650871) (lf 105563719991326)) (node (node (lf 12953460911) (lf 13154607172) (lf 12953460911) (lf 12953460911)) (lf 1826971) (lf 3277079) (lf 117661435084876)))) (node (node (node (node (lf 80273610948740) (lf 9371729710346070769708) (lf 80273610948740) (lf 80273610948740)) (node (lf 101716973625493) (lf 1130531063778312272) (lf 101716973625493) (lf 101716973625493)) (lf 14832804045) (lf 3391789)) (node (node (lf 112711552966797) (lf 8265105211006091182126) (lf 112711552966797) (lf 112711552966797)) (node (lf 4094009373) (lf 108861046964236) (lf 4094009373) (lf 4094009373)) (lf 16577847527) (lf 3473789)) (node (node (lf 1220745) (lf 1130480481410842632) (lf 1220745) (lf 1220745)) (node (lf 44535120453701) (lf 101166210285606) (lf 44535120453701) (lf 44535120453701)) (lf 15906513073) (lf 112160655638556)) (node (node (lf 26941055082509) (lf 1130531059885998102) (lf 26941055082509) (lf 26941055082509)) (lf 14295916691) (lf 2056427) (lf 105564659515436))) (node (node (node (lf 11074183301) (lf 9371810775139363586092) (lf 11074183301) (lf 11074183301)) (node (lf 135802102669479) (lf 1130537662861443182) (lf 135802102669479) (lf 135802102669479)) (lf 15101321375) (lf 3408193)) (node (node (lf 95668115988618) (lf 7527136373262611120182) (lf 95668115988618) (lf 95668115988618)) (node (lf 4362592287) (lf 7674638246268285353998) (lf 4362592287) (lf 4362592287)) (lf 1908965) (lf 86871887822876)) (node (node (lf 10537312397) (lf 1130504670935449612) (lf 10537312397) (lf 10537312397)) (node (lf 114912455598217) (lf 107764488110136) (lf 114912455598217) (lf 114912455598217)) (lf 68727329169461) (lf 105563719991326)) (node (node (lf 1433647) (lf 1130531060959739942) (lf 1433647) (lf 1433647)) (lf 1098995421161226388) (lf 9408965512754617893054) (lf 138550143057966))) (node (node (node (lf 10134560903) (lf 9371900847131911159852) (lf 10134560903) (lf 10134560903)) (node (lf 12953526455) (lf 107761266884616) (lf 12953526455) (lf 12953526455)) (lf 1925351) (lf 3457357)) (node (node (lf 1225023082331209736) (lf 9371864829330008408128) (lf 1225023082331209736) (lf 1225023082331209736)) (node (lf 1581121) (lf 127553281785876) (lf 1581121) (lf 1581121)) (lf 15906726093) (lf 7084324429206577840156)) (node (node (lf 1581213) (lf 1130494775464869902) (lf 1581213) (lf 1581213)) (node (lf 59928551661581) (lf 129756331606096) (lf 59928551661581) (lf 59928551661581)) (lf 2023543) (lf 95668115193886)) (node (node (lf 8781442908838841073806) (lf 1071953478740197424) (lf 8781442908838841073806) (lf 8781442908838841073806)) (lf 761939) (lf 3482023) (lf 123158187999296))) (node (node (node (lf 1138699) (lf 9298023799943902789678) (lf 1138699) (lf 1138699)) (node (lf 2056383) (lf 7231871351402665394188) (lf 2056383) (lf 2056383)) (lf 16443547845) (lf 3309929)) (node (node (lf 10256632915856606773254) (lf 9371909869724328706120) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 954875284611965060) (lf 108861718052886) (lf 954875284611965060) (lf 954875284611965060)) (lf 1648378493627318318) (lf 7896017197248293535772)) (node (node (lf 1324114369164140550) (lf 1130533258372415502) (lf 1324114369164140550) (lf 1324114369164140550)) (lf 8707854109071898132620) (lf 9372058511608756486326) (lf 7822320294045380313118)) (node (node (lf 12282405043) (lf 1130534361507938372) (lf 12282405043) (lf 12282405043)) (lf 2056395) (lf 3440925) (lf 2064508)))) (node (node (node (node (lf 4630585349) (lf 9297969755648862617644) (lf 4630585349) (lf 4630585349)) (node (lf 9002857885867424759972) (lf 1130537660848177232) (lf 9002857885867424759972) (lf 9002857885867424759972)) (lf 14832738461) (lf 3506479)) (node (node (lf 918828892453707914) (lf 105565196386356) (lf 918828892453707914) (lf 918828892453707914)) (node (lf 12953559213) (lf 127552744914956) (lf 12953559213) (lf 12953559213)) (lf 16577781927) (lf 3383707)) (node (node (lf 101165137297544) (lf 1130511267736879112) (lf 101165137297544) (lf 101165137297544)) (node (lf 44535120453641) (lf 127554489745446) (lf 44535120453641) (lf 44535120453641)) (lf 1071986469257216176) (lf 9371864809538799108124)) (node (node (lf 90671650296583557193433100) (lf 891802896575283236) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (lf 1744981) (lf 139104664527037) (lf 116559775957036))) (node (node (node (lf 1105927) (lf 9298059827641410191404) (lf 1105927) (lf 1105927)) (node (lf 135801968320663) (lf 6493884492663606050824) (lf 135801968320663) (lf 135801968320663)) (lf 1144037465621446814) (lf 3547567)) (node (node (lf 3288457229) (lf 112162400469046) (lf 3288457229) (lf 3288457229)) (node (lf 8523341879) (lf 108861181181966) (lf 8523341879) (lf 8523341879)) (lf 15906726091) (lf 94568469331996)) (node (node (lf 10551816850382935736334) (lf 1130517865075179532) (lf 10551816850382935736334) (lf 10551816850382935736334)) (node (lf 8560226109437932765320) (lf 129754720993336) (lf 8560226109437932765320) (lf 8560226109437932765320)) (lf 139104664576213) (lf 138549069316126)) (node (node (lf 61026049777679) (lf 1130538757541249062) (lf 61026049777679) (lf 61026049777679)) (lf 65426780905495) (lf 8389402689) (lf 112162266251316))) (node (node (node (lf 11208351879) (lf 7379508373079091216430) (lf 11208351879) (lf 11208351879)) (node (lf 1515701) (lf 6493893502061884063756) (lf 1515701) (lf 1515701)) (lf 1876069) (lf 3424599)) (node (node (lf 1220629) (lf 139650862661696) (lf 1220629) (lf 1220629)) (node (lf 869299194305118384) (lf 7305658333195195957270) (lf 869299194305118384) (lf 869299194305118384)) (lf 16980484325) (lf 7895981168451274506268)) (node (node (lf 29140078338053) (lf 882790748645785614) (lf 29140078338053) (lf 29140078338053)) (lf 112713566560397) (lf 17114783987) (lf 9371729702649489375262)) (node (node (lf 1450033) (lf 12349300792) (lf 1450033) (lf 1450033)) (lf 1827037) (lf 3227913) (lf 1638472))) (node (node (node (lf 13624254603) (lf 7822320302841473335342) (lf 13624254603) (lf 13624254603)) (node (lf 1400987) (lf 8707610877302113878028) (lf 1400987) (lf 1400987)) (lf 7449944167) (lf 3162479)) (node (node (lf 12282224791) (lf 7896161338824648720460) (lf 12282224791) (lf 12282224791)) (node (lf 1630279) (lf 91270471270436) (lf 1630279) (lf 1630279)) (lf 16040911023) (lf 7896026204447548293148)) (node (node (lf 126456052433063) (lf 1130538755930636302) (lf 126456052433063) (lf 126456052433063)) (lf 53331750395977) (lf 16443580601) (lf 7822338308443889827870)) (node (node (lf 16308953267) (lf 1130517868967493702) (lf 16308953267) (lf 16308953267)) (lf 6510321749) (lf 3359007) (lf 139652339056726))))) (node (node (node (node (node (lf 1161938600137375748) (lf 7084333445201925619756) (lf 1161938600137375748) (lf 1161938600137375748)) (node (lf 29140480991253) (lf 1071965573368102982) (lf 29140480991253) (lf 29140480991253)) (lf 8389369941) (lf 3195173)) (node (node (lf 5167620109) (lf 9371864819434403758126) (lf 5167620109) (lf 5167620109)) (node (lf 4362575925) (lf 96766418878476) (lf 4362575925) (lf 4362575925)) (lf 7986798663) (lf 3309943)) (node (node (lf 118209782210711) (lf 9372081008709192351820) (lf 118209782210711) (lf 118209782210711)) (node (lf 118210990497927) (lf 108862657576996) (lf 118210990497927) (lf 118210990497927)) (lf 16040960209) (lf 105563585773596)) (node (node (lf 11745468587) (lf 16845537300) (lf 11745468587) (lf 11745468587)) (lf 15101206733) (lf 16510681272) (lf 9298113863140357341214))) (node (node (node (lf 9463472261) (lf 9371765739143089799212) (lf 9463472261) (lf 9463472261)) (node (lf 31339772796967) (lf 16846323828) (lf 31339772796967) (lf 31339772796967)) (lf 8523620447) (lf 3178809)) (node (node (lf 3154239499) (lf 7822338320538517733428) (lf 3154239499) (lf 3154239499)) (node (lf 12684992669) (lf 81373390077966) (lf 12684992669) (lf 12684992669)) (lf 1621353597059760200) (lf 3244417)) (node (node (lf 1269907) (lf 1130533257969762312) (lf 1269907) (lf 1269907)) (node (lf 57729796874249) (lf 108863462883376) (lf 57729796874249) (lf 57729796874249)) (lf 16577896691) (lf 9371900838335818137628)) (node (node (lf 103915728511117) (lf 1130511269750145062) (lf 103915728511117) (lf 103915728511117)) (lf 117112149942421) (lf 9335178535360133824700) (lf 100067235512366))) (node (node (node (lf 1543626759) (lf 9298077842039919706156) (lf 1543626759) (lf 1543626759)) (node (lf 9076653869361651826838) (lf 78074452492296) (lf 9076653869361651826838) (lf 9076653869361651826838)) (lf 123709958095056) (lf 3342661)) (node (node (lf 3288440841) (lf 139650191573046) (lf 3288440841) (lf 3288440841)) (node (lf 12953575599) (lf 90169885884436) (lf 12953575599) (lf 12953575599)) (lf 9224444023324234301610) (lf 112160655638556)) (node (node (lf 12819095695) (lf 1130533258238197772) (lf 12819095695) (lf 12819095695)) (node (lf 13758980235) (lf 129755526299716) (lf 13758980235) (lf 13758980235)) (lf 16443547861) (lf 7379472335485979164702)) (node (node (lf 131403519221927) (lf 936845489918836784) (lf 131403519221927) (lf 131403519221927)) (lf 135804116066455) (lf 3195139) (lf 109963377180726))) (node (node (node (lf 7305658333200028598407) (lf 9297978763947629002798) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 1548467) (lf 8707502790911056789516) (lf 1548467) (lf 1548467)) (lf 7315693637) (lf 3490145)) (node (node (lf 10537312389) (lf 7822338331533634011208) (lf 10537312389) (lf 10537312389)) (node (lf 11953940561512800755716) (lf 8781397859094644441110) (lf 11953940561512800755716) (lf 11953940561512800755716)) (lf 15906480301) (lf 95667980976156)) (node (node (lf 125905692565637) (lf 1130517865209397262) (lf 125905692565637) (lf 125905692565637)) (lf 121510062301325) (lf 17114783927) (lf 9371765731446508404766)) (node (node (lf 1369129474381430828) (lf 1130512371275055172) (lf 1369129474381430828) (lf 1369129474381430828)) (lf 1827027) (lf 3457297) (lf 139651399532616)))) (node (node (node (node (lf 1138823) (lf 7822203208151649861676) (lf 1138823) (lf 1138823)) (node (lf 93091568025198314593337364) (lf 13959913552) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (lf 15101305045) (lf 3260711)) (node (node (lf 112711552835723) (lf 139649654702126) (lf 112711552835723) (lf 112711552835723)) (node (lf 4094074925) (lf 107761535320076) (lf 4094074925) (lf 4094074925)) (lf 16577798375) (lf 3375485)) (node (node (lf 1237129) (lf 139652339056726) (lf 1237129) (lf 1237129)) (node (lf 1035945575462789254) (lf 130852890460196) (lf 1035945575462789254) (lf 1035945575462789254)) (lf 16040730801) (lf 7527172387765978988572)) (node (node (lf 15772016811) (lf 1130512368188047382) (lf 15772016811) (lf 15772016811)) (lf 5704933395) (lf 2072827) (lf 9372080983420424912926))) (node (node (node (lf 10000375941) (lf 7822284272944942678060) (lf 10000375941) (lf 10000375941)) (node (lf 65424633159703) (lf 1130538761970434152) (lf 65424633159703) (lf 65424633159703)) (lf 8523603999) (lf 3506491)) (node (node (lf 25840603750411) (lf 138550545711156) (lf 25840603750411) (lf 25840603750411)) (node (lf 1564735) (lf 82472901722126) (lf 1564735) (lf 1564735)) (lf 1908967) (lf 6420178592157042720796)) (node (node (lf 10478164998020038606868) (lf 1130494775330652172) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 114912455614601) (lf 130853695766576) (lf 114912455614601) (lf 114912455614601)) (lf 9224480056519836713138) (lf 94568603549726)) (node (node (lf 8707655931444491223180) (lf 1130517866820010022) (lf 8707655931444491223180) (lf 8707655931444491223180)) (lf 1098999269653364932) (lf 1148555360443678910) (lf 1425454))) (node (node (node (lf 4764917767) (lf 139649520484396) (lf 4764917767) (lf 4764917767)) (node (lf 171527639580724) (lf 7674638242969750470664) (lf 171527639580724) (lf 171527639580724)) (lf 1594336947366314084) (lf 3260743)) (node (node (lf 1225005487863463944) (lf 112163071557696) (lf 1225005487863463944) (lf 1225005487863463944)) (node (lf 12819226783) (lf 107762072190996) (lf 12819226783) (lf 12819226783)) (lf 13429788191944845590604) (lf 139648446742556)) (node (node (lf 1581215) (lf 1130485979371716622) (lf 1581215) (lf 1581215)) (node (lf 59928820162629) (lf 127556637229126) (lf 59928820162629) (lf 59928820162629)) (lf 139104664461493) (lf 9371720695450234617886)) (node (node (lf 131404458745999) (lf 1044931880975925296) (lf 131404458745999) (lf 131404458745999)) (lf 1108003719927611542) (lf 3326211) (lf 112163071557696))) (node (node (node (lf 13490004103) (lf 105564793733166) (lf 13490004103) (lf 13490004103)) (node (lf 1564851) (lf 90169349013516) (lf 1564851) (lf 1564851)) (lf 16443613413) (lf 3178857)) (node (node (lf 7822230220957683957892) (lf 138551887888456) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 117111478853765) (lf 96767089967126) (lf 117111478853765) (lf 117111478853765)) (lf 9298226494919463764140) (lf 9371729701549977747484)) (node (node (lf 125356406513796) (lf 1044920335231418382) (lf 125356406513796) (lf 125356406513796)) (lf 8707854109071898132676) (lf 140204310421719) (lf 9298023791147809767454)) (node (node (lf 12953460909) (lf 16845930564) (lf 12953460909) (lf 12953460909)) (lf 1728715) (lf 3293463) (lf 138552156323916)))) (node (node (node (node (lf 1089541) (lf 7084360466799689891884) (lf 1089541) (lf 1089541)) (node (lf 134702591025317) (lf 1130533262801600592) (lf 134702591025317) (lf 134702591025317)) (lf 16980353237) (lf 3457325)) (node (node (lf 774704907278172292) (lf 9371909855430677545006) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 8389107757) (lf 8560181039900245147660) (lf 8389107757) (lf 8389107757)) (lf 16040911047) (lf 3506557)) (node (node (lf 1515669) (lf 698136016694919176) (lf 1515669) (lf 1515669)) (node (lf 57729259987013) (lf 107763280150566) (lf 57729259987013) (lf 57729259987013)) (lf 15638077617) (lf 7822338307344378200092)) (node (node (lf 59926672416805) (lf 1130534358420930582) (lf 59926672416805) (lf 59926672416805)) (lf 16309215443) (lf 2072701) (lf 109962706092076))) (node (node (node (lf 13221666949) (lf 7527172396562072010796) (lf 13221666949) (lf 13221666949)) (node (lf 135801968418983) (lf 1130538762373087342) (lf 135801968418983) (lf 135801968418983)) (lf 17114587351) (lf 3440961)) (node (node (lf 95668115988614) (lf 105565330604086) (lf 95668115988614) (lf 95668115988614)) (node (lf 8523358271) (lf 96766553096206) (lf 8523358271) (lf 8523358271)) (lf 1908937) (lf 7895918118056491204636)) (node (node (lf 14832345229) (lf 1130511268005314572) (lf 14832345229) (lf 14832345229)) (node (lf 128106595131529) (lf 108863999754296) (lf 128106595131529) (lf 128106595131529)) (lf 16980549875) (lf 109961766567966)) (node (node (lf 26941189316623) (lf 1130533259983028262) (lf 26941189316623) (lf 26941189316623)) (lf 9003002017000365523092) (lf 8523849825) (lf 139649654702126))) (node (node (node (lf 11208302727) (lf 8265105209906579554348) (lf 11208302727) (lf 11208302727)) (node (lf 1515703) (lf 108860778528776) (lf 1515703) (lf 1515703)) (lf 1990887) (lf 3391829)) (node (node (lf 1543675923) (lf 116561118134336) (lf 1543675923) (lf 1543675923)) (node (lf 4362543153) (lf 90170020102166) (lf 4362543153) (lf 4362543153)) (lf 15906726061) (lf 7379472334386467536924)) (node (node (lf 1843357) (lf 792718756098211854) (lf 1843357) (lf 1843357)) (node (lf 100344827885064449117683724) (lf 130857453863016) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (lf 65428660084791) (lf 7822203200455068467230)) (node (node (lf 8781505959783715651726) (lf 1130534360165761072) (lf 8781505959783715651726) (lf 8781505959783715651726)) (lf 761931) (lf 3514795) (lf 138551351017536))) (node (node (node (lf 1006739467) (lf 9371810776238875213870) (lf 1006739467) (lf 1006739467)) (node (lf 1466539) (lf 7305658327697637818380) (lf 1466539) (lf 1466539)) (lf 16443547813) (lf 3342697)) (node (node (lf 10256777044238822162438) (lf 117661435084876) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 1026932878649892996) (lf 127553416003606) (lf 1026932878649892996) (lf 1026932878649892996)) (lf 17114718443) (lf 9371756723147742019612)) (node (node (lf 10847144912193109417990) (lf 1071941932995690510) (lf 10847144912193109417990) (lf 10847144912193109417990)) (lf 8707854107422429315212) (lf 16577896681) (lf 9298059819944828796958)) (node (node (lf 12148170899) (lf 1130537660042870852) (lf 12148170899) (lf 12148170899)) (lf 1663131) (lf 3473693) (lf 2080894)))) (node (node (node (node (lf 1409392645) (lf 7084369473998944649260) (lf 1409392645) (lf 1409392645)) (node (lf 9002857885867424759956) (lf 16846225512) (lf 9002857885867424759956) (lf 9002857885867424759956)) (lf 16980353181) (lf 3244337)) (node (node (lf 7527046286980775231620) (lf 9298023803242437673012) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 16980123837) (lf 129751768203276) (lf 16980123837) (lf 16980123837)) (lf 15503777959) (lf 3408255)) (node (node (lf 237595) (lf 1130512367248523272) (lf 237595) (lf 237595)) (node (lf 57729259986953) (lf 130853024677926) (lf 57729259986953) (lf 57729259986953)) (lf 130857723101360) (lf 117658213859356)) (node (node (lf 90673421238059478307651596) (lf 11007123492) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (lf 64327135043605) (lf 1139548161054703836) (lf 117659287601196))) (node (node (node (lf 1006706695) (lf 9371846803936382615596) (lf 1006706695) (lf 1006706695)) (node (lf 7010591510958326464662) (lf 7674476113383164837896) (lf 7010591510958326464662) (lf 7010591510958326464662)) (lf 1843297) (lf 3178821)) (node (node (lf 5435940877) (lf 7896125297933001785398) (lf 5435940877) (lf 5435940877)) (node (lf 4228243487) (lf 114358739402766) (lf 4228243487) (lf 4228243487)) (lf 15906726059) (lf 95667980976156)) (node (node (lf 10551960982613777399830) (lf 10403020812) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 1044945627757707400) (lf 135252279214136) (lf 1044945627757707400) (lf 1044945627757707400)) (lf 139104664576181) (lf 139648580960286)) (node (node (lf 91276186993368266130636814) (lf 882802294390292528) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (lf 12618104422856248672326) (lf 211114689265760) (lf 1474612))) (node (node (node (lf 13355835527) (lf 98967723868206) (lf 13355835527) (lf 13355835527)) (node (lf 1581241) (lf 7305550241306580729868) (lf 1581241) (lf 1581241)) (lf 7315726437) (lf 3318163)) (node (node (lf 46732801187861) (lf 9298113881832055013440) (lf 46732801187861) (lf 46732801187861)) (node (lf 46734412161093) (lf 7674593214670058078230) (lf 46734412161093) (lf 46734412161093)) (lf 15906676941) (lf 9297933718055750565916)) (node (node (lf 1315106069726666756) (lf 1130511268139532302) (lf 1315106069726666756) (lf 1315106069726666756)) (lf 130305886871693) (lf 16577880279) (lf 98966650126366)) (node (node (lf 35737416622125) (lf 16845832248) (lf 35737416622125) (lf 35737416622125)) (lf 1810643) (lf 3293449) (lf 116561655005256))) (node (node (node (lf 13624270987) (lf 9298059828740921819182) (lf 13624270987) (lf 13624270987)) (node (lf 2056363) (lf 6789194529629104635916) (lf 2056363) (lf 2056363)) (lf 7047274567) (lf 3244399)) (node (node (lf 14429708439) (lf 9371900864724097204300) (lf 14429708439) (lf 14429708439)) (node (lf 1468229558448218118) (lf 7305703376888051138596) (lf 1468229558448218118) (lf 1468229558448218118)) (lf 17114718383) (lf 9297978754052024352796)) (node (node (lf 126455515504774) (lf 1130494775867523092) (lf 126455515504774) (lf 126455515504774)) (lf 5436448841) (lf 16510779624) (lf 9371864810638310735902)) (node (node (lf 1089971177462849682) (lf 13288824902) (lf 1089971177462849682) (lf 1089971177462849682)) (lf 6510321741) (lf 3408159) (lf 138553498501216))))) (node (node (node (node (node (lf 1106053) (lf 7379481350381815316524) (lf 1106053) (lf 1106053)) (node (lf 64324987412517) (lf 1130534361642156102) (lf 64324987412517) (lf 64324987412517)) (lf 6241820701) (lf 3309861)) (node (node (lf 5167751181) (lf 117659421818926) (lf 5167751181) (lf 5167751181)) (node (lf 4362575917) (lf 8560081960708442816524) (lf 4362575917) (lf 4362575917)) (lf 7986798631) (lf 3449251)) (node (node (lf 7896026205551422750854) (lf 117661971955796) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 126458200129735) (lf 114360215797796) (lf 126458200129735) (lf 126458200129735)) (lf 16040960177) (lf 7822284264148849655836)) (node (node (lf 11611234443) (lf 747682760361295894) (lf 11611234443) (lf 11611234443)) (lf 15101206729) (lf 16376463544) (lf 9371900839435329765406))) (node (node (node (lf 10000343173) (lf 7379562415175108132908) (lf 10000343173) (lf 10000343173)) (node (lf 31339772698647) (lf 16846340214) (lf 31339772698647) (lf 31339772698647)) (lf 6510338079) (lf 3359035)) (node (node (lf 2080497671) (lf 7896125296833490157620) (lf 2080497671) (lf 2080497671)) (node (lf 16980091053) (lf 6124994650483552600078) (lf 16980091053) (lf 16980091053)) (lf 1621353597059760200) (lf 3342721)) (node (node (lf 1269899) (lf 1130534357481406472) (lf 1269899) (lf 1269899)) (node (lf 114912455614661) (lf 114361021104176) (lf 114912455614661) (lf 114912455614661)) (lf 16443662547) (lf 8265105201110486532124)) (node (node (lf 130303739076749) (lf 891803996086911014) (lf 130303739076749) (lf 130303739076749)) (lf 134705007206597) (lf 8523800687) (lf 105564793733166))) (node (node (node (lf 2617368583) (lf 9371864818334892130348) (lf 2617368583) (lf 2617368583)) (node (lf 9076653868811560468630) (lf 81372987424776) (lf 9076653868811560468630) (lf 9076653868811560468630)) (lf 843877) (lf 3162439)) (node (node (lf 5435924489) (lf 7527172407557188288576) (lf 5435924489) (lf 5435924489)) (node (lf 17114341567) (lf 91269397528596) (lf 17114341567) (lf 17114341567)) (lf 1941613) (lf 1277980)) (node (node (lf 14966579343) (lf 1130534357749841932) (lf 14966579343) (lf 14966579343)) (node (lf 15772246155) (lf 130855037943876) (lf 15772246155) (lf 15772246155)) (lf 16443547829) (lf 7527046288075924013086)) (node (node (lf 105015240155279) (lf 1130517867491098672) (lf 105015240155279) (lf 105015240155279)) (lf 1108007568553951430) (lf 3219847) (lf 1490998))) (node (node (node (lf 1122313) (lf 9371765740242601426990) (lf 1122313) (lf 1122313)) (node (lf 1548459) (lf 7674512144379207122956) (lf 1548459) (lf 1548459)) (lf 7852564549) (lf 3514795)) (node (node (lf 12147990677) (lf 9298077857433082495048) (lf 12147990677) (lf 12147990677)) (node (lf 11953940565910847266820) (lf 9076545764274534137878) (lf 11953940565910847266820) (lf 11953940565910847266820)) (lf 139104127590605) (lf 7822203199355556839452)) (node (node (lf 98967590576260) (lf 10403037198) (lf 98967590576260) (lf 98967590576260)) (lf 130306155323533) (lf 16577781975) (lf 7379562407478526738462)) (node (node (lf 106114751783085) (lf 936856485035114564) (lf 106114751783085) (lf 106114751783085)) (lf 1827019) (lf 3277077) (lf 1671244)))) (node (node (node (node (lf 1204359) (lf 7895990184446622285868) (lf 1204359) (lf 1204359)) (node (lf 101716973740197) (lf 16846028880) (lf 101716973740197) (lf 101716973740197)) (lf 15101305037) (lf 3309863)) (node (node (lf 95118293049477) (lf 9298113871936450363438) (lf 95118293049477) (lf 95118293049477)) (node (lf 4094074909) (lf 8560172032700990390284) (lf 4094074909) (lf 4094074909)) (lf 15638257863) (lf 3391869)) (node (node (lf 1515671) (lf 139654889193596) (lf 1515671) (lf 1515671)) (node (lf 126458200121478) (lf 135250937036836) (lf 126458200121478) (lf 126458200121478)) (lf 15906709713) (lf 9298059818845317169180)) (node (node (lf 15771984011) (lf 10403102742) (lf 15771984011) (lf 15771984011)) (lf 14430150867) (lf 2089211) (lf 95669054717996))) (node (node (node (lf 11074117765) (lf 7896071249239915102252) (lf 11074117765) (lf 11074117765)) (node (lf 93696104730989123407855638) (lf 1130534364192292972) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (lf 15101321431) (lf 3350935)) (node (node (lf 86871016292486) (lf 139650057355316) (lf 86871016292486) (lf 86871016292486)) (node (lf 4362592311) (lf 90169483231246) (lf 4362592311) (lf 4362592311)) (lf 15638257865) (lf 7084261378811794538524)) (node (node (lf 10478164998020038606860) (lf 792710508485935116) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 128106595147913) (lf 134152230699056) (lf 128106595147913) (lf 128106595147913)) (lf 2007157) (lf 98966650126366)) (node (node (lf 8707709976289488486540) (lf 11141341222) (lf 8707709976289488486540) (lf 8707709976289488486540)) (lf 990909030104334484) (lf 1148555360443547838) (lf 117659421818926))) (node (node (node (lf 4765048839) (lf 7896161321232462676012) (lf 4765048839) (lf 4765048839)) (node (lf 12416639157) (lf 96766150443016) (lf 12416639157) (lf 12416639157)) (lf 1892581) (lf 3293511)) (node (node (lf 1225023080049508360) (lf 7822338327135587500096) (lf 1225023080049508360) (lf 1225023080049508360)) (node (lf 17114325167) (lf 108861583835156) (lf 17114325167) (lf 17114325167)) (lf 13429720636300764741676) (lf 6420241642551826022428)) (node (node (lf 1843359) (lf 738675560569667598) (lf 1843359) (lf 1843359)) (node (lf 44535388872717) (lf 134153707094086) (lf 44535388872717) (lf 44535388872717)) (lf 139104664330421) (lf 7379481342685233922078)) (node (node (lf 7010555477762724118670) (lf 1130531061630828592) (lf 7010555477762724118670) (lf 7010555477762724118670)) (lf 1108007568553853078) (lf 3350935) (lf 1572928))) (node (node (node (lf 13490004101) (lf 7822284274044454305838) (lf 13490004101) (lf 13490004101)) (node (lf 1564843) (lf 8560027917512914272268) (lf 1564843) (lf 1564843)) (lf 15906676933) (lf 3211625)) (node (node (lf 1237015) (lf 139651399532616) (lf 1237015) (lf 1237015)) (node (lf 125908377247941) (lf 101165136543766) (lf 125908377247941) (lf 125908377247941)) (lf 1957999) (lf 7527082315773431414812)) (node (node (lf 1368103) (lf 1130531059349127182) (lf 1368103) (lf 1368103)) (lf 8117504253868195217548) (lf 140204310323415) (lf 9371810767442782191646)) (node (node (lf 105564995961004) (lf 1130531062973005892) (lf 105564995961004) (lf 105564995961004)) (lf 2056403) (lf 3375389) (lf 139651667968076)))) (node (node (node (node (lf 872488965) (lf 7527082324569524437036) (lf 872488965) (lf 872488965)) (node (lf 134702322458773) (lf 1071971070926241872) (lf 134702322458773) (lf 134702322458773)) (lf 14832803997) (lf 3359023)) (node (node (lf 918820095354028164) (lf 9372080992216517935150) (lf 918820095354028164) (lf 918820095354028164)) (node (lf 8389107741) (lf 8707754992490189996044) (lf 8389107741) (lf 8389107741)) (lf 16040911015) (lf 3539325)) (node (node (lf 12416360585) (lf 1130484879457419272) (lf 12416360585) (lf 12416360585)) (node (lf 40136939708425) (lf 108862791794726) (lf 40136939708425) (lf 40136939708425)) (lf 130857723298000) (lf 7896125283639350624284)) (node (node (lf 59926672416781) (lf 792723704772952100) (lf 59926672416781) (lf 59926672416781)) (lf 14430134419) (lf 8389566573) (lf 112161729380396))) (node (node (node (lf 13221798021) (lf 109962706092076) (lf 13221798021) (lf 13221798021)) (node (lf 135802505322663) (lf 5239505895649074839560) (lf 135802505322663) (lf 135802505322663)) (lf 14967038111) (lf 3506497)) (node (node (lf 783713206178758790) (lf 7822284278442500816950) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 4228309039) (lf 101164599672846) (lf 4228309039) (lf 4228309039)) (lf 7449976939) (lf 9297870667660967264284)) (node (node (lf 8117414155484147122316) (lf 1130512367516958732) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 128107132035209) (lf 114361557975096) (lf 128107132035209) (lf 128107132035209)) (lf 16443662549) (lf 1294366)) (node (node (lf 61026184060967) (lf 1130534359494672422) (lf 61026184060967) (lf 61026184060967)) (lf 1098999269653250196) (lf 8523849793) (lf 105565196386356))) (node (node (node (lf 13355786375) (lf 9372080991117006307372) (lf 13355786375) (lf 13355786375)) (node (lf 12953526453) (lf 114358336749576) (lf 12953526453) (lf 12953526453)) (lf 1990891) (lf 3424597)) (node (node (lf 12013707411) (lf 117660629778496) (lf 12013707411) (lf 12013707411)) (node (lf 11806208975238779568176) (lf 6494001593950499291158) (lf 11806208975238779568176) (lf 11806208975238779568176)) (lf 139104127639757) (lf 7527046286976412385308)) (node (node (lf 1843393) (lf 1130500273023090702) (lf 1843393) (lf 1843393)) (node (lf 100344827939109294114897932) (lf 135255500439656) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (lf 69826975031351) (lf 7895990176750040891422)) (node (node (lf 8781505959783715618958) (lf 1130537658700693552) (lf 8781505959783715618958) (lf 8781505959783715618958)) (lf 1007709) (lf 3547567) (lf 139650862661696))) (node (node (node (lf 9597722763) (lf 7527172397661583638574) (lf 9597722763) (lf 9597722763)) (node (lf 1466523) (lf 91268860657676) (lf 1466523) (lf 1466523)) (lf 15369543845) (lf 3195245)) (node (node (lf 12282159251) (lf 138552156323916) (lf 12282159251) (lf 12282159251)) (node (lf 1026937276696404100) (lf 129752439291926) (lf 1026937276696404100) (lf 1026937276696404100)) (lf 16040943791) (lf 7527091322972686172188)) (node (node (lf 127005875364007) (lf 1130534357884059662) (lf 127005875364007) (lf 127005875364007)) (lf 8707854109071898083468) (lf 16577896633) (lf 9371846796239801221150)) (node (node (lf 16308936883) (lf 1130538759554515012) (lf 16308936883) (lf 16308936883)) (lf 9224371956932425629850) (lf 3490077) (lf 123159664394326)))) (node (node (node (node (lf 4630618117) (lf 7527091331768779194412) (lf 4630618117) (lf 4630618117)) (node (lf 9002839869819446395028) (lf 15838961772) (lf 9002839869819446395028) (lf 9002839869819446395028)) (lf 9298167940976408625308) (lf 3391797)) (node (node (lf 918828892453707908) (lf 109963242962996) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 12685058221) (lf 130851279847436) (lf 12685058221) (lf 12685058221)) (lf 1908841) (lf 3473791)) (node (node (lf 253979) (lf 10402988040) (lf 253979) (lf 253979)) (node (lf 57729796874309) (lf 135251071254566) (lf 57729796874309) (lf 57729796874309)) (lf 130857454665904) (lf 138548935098396)) (node (node (lf 97318390292621) (lf 16845668388) (lf 97318390292621) (lf 97318390292621)) (lf 12544200348022960848916) (lf 1139548161054703804) (lf 138550008840236))) (node (node (node (lf 1543577607) (lf 112161729380396) (lf 1543577607) (lf 1543577607)) (node (lf 9076653869361651925158) (lf 76974940848136) (lf 9076653869361651925158) (lf 9076653869361651925158)) (lf 1585320401457348688) (lf 3195205)) (node (node (lf 3288457225) (lf 9371864823832450269238) (lf 3288457225) (lf 3288457225)) (node (lf 8523341871) (lf 127552879132686) (lf 8523341871) (lf 8523341871)) (lf 16040943819) (lf 100066027552796)) (node (node (lf 10551960982613777399822) (lf 16845471756) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 1044949476249747592) (lf 108864805060676) (lf 1044949476249747592) (lf 1044949476249747592)) (lf 16980549861) (lf 6420241643651337650206)) (node (node (lf 91277957943850287122169870) (lf 1130511270421233712) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (lf 12618104422856248672278) (lf 211114689265728) (lf 138550545711156))) (node (node (node (lf 11208417415) (lf 7084369475098456277038) (lf 11208417415) (lf 11208417415)) (node (lf 417835) (lf 7674485122781442850828) (lf 417835) (lf 417835)) (lf 7852597349) (lf 3375457)) (node (node (lf 10182981059645083369476) (lf 9371900858127027437632) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 55531042086981) (lf 91269531746326) (lf 55531042086981) (lf 55531042086981)) (lf 15906676909) (lf 9371720694350722990108)) (node (node (lf 1315106070263537668) (lf 891797947900542990) (lf 1315106070263537668) (lf 1315106070263537668)) (lf 121510062301381) (lf 16577880247) (lf 9371756724247253647390)) (node (node (lf 3288719405) (lf 1130531062167699512) (lf 3288719405) (lf 3288719405)) (lf 1810635) (lf 3326217) (lf 117661166649416))) (node (node (node (lf 7453250302387237781643) (lf 9371846805035894243374) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 2056347) (lf 7231916387398939181068) (lf 2056347) (lf 2056347)) (lf 7047274535) (lf 3285391)) (node (node (lf 14429642887) (lf 8265105227498765598796) (lf 14429642887) (lf 14429642887)) (node (lf 12027736550504451858438) (lf 96768029491236) (lf 12027736550504451858438) (lf 12027736550504451858438)) (lf 140203773452463) (lf 9371765730346996776988)) (node (node (lf 126456052375686) (lf 1130511268542185492) (lf 126456052375686) (lf 126456052375686)) (lf 6510223437) (lf 135256306679992) (lf 117658348077086)) (node (node (lf 1482805) (lf 16845946950) (lf 1482805) (lf 1482805)) (lf 8389402717) (lf 3440927) (lf 139653010145376))))) (node (node (node (node (node (lf 1138821) (lf 7527055302971760164908) (lf 1138821) (lf 1138821)) (node (lf 31339638464533) (lf 1130537660177088582) (lf 31339638464533) (lf 31339638464533)) (lf 6241755165) (lf 3326245)) (node (node (lf 42334217805837) (lf 123156980039726) (lf 42334217805837) (lf 42334217805837)) (node (lf 4362575901) (lf 101164465455116) (lf 4362575901) (lf 4362575901)) (lf 6912794663) (lf 3187075)) (node (node (lf 1237141) (lf 139652204838996) (lf 1237141) (lf 1237141)) (node (lf 117661167575174) (lf 127554355527716) (lf 117661167575174) (lf 117661167575174)) (lf 16040927441) (lf 9298023790048298139676)) (node (node (lf 15772000427) (lf 1130494776001740822) (lf 15772000427) (lf 15772000427)) (lf 123159329734856) (lf 1024123) (lf 8265105202209998159902))) (node (node (node (lf 11074084997) (lf 7527136367765052981292) (lf 11074084997) (lf 11074084997)) (node (lf 65424767508519) (lf 1130533264412213352) (lf 65424767508519) (lf 65424767508519)) (lf 8523604055) (lf 3391803)) (node (node (lf 3154239495) (lf 9371864822732938641460) (lf 3154239495) (lf 3154239495)) (node (lf 16980091037) (lf 7305586271203111387150) (lf 16980091037) (lf 16980091037)) (lf 197919140266056) (lf 86871887822876)) (node (node (lf 10478020865789331144716) (lf 1130537656016338952) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 110514274869385) (lf 127555160834096) (lf 110514274869385) (lf 110514274869385)) (lf 16577880275) (lf 9371909845535072895004)) (node (node (lf 6936768500368374268044) (lf 1130512369261789222) (lf 6936768500368374268044) (lf 6936768500368374268044)) (lf 121510330671253) (lf 115457101795695841518534718) (lf 109962840309806))) (node (node (node (lf 4764852231) (lf 117659287601196) (lf 4764852231) (lf 4764852231)) (node (lf 1515577) (lf 90169080578056) (lf 1515577) (lf 1515577)) (lf 876645) (lf 3211591)) (node (node (lf 5436219405) (lf 109964048269376) (lf 5436219405) (lf 5436219405)) (node (lf 12819292335) (lf 96766955749396) (lf 12819292335) (lf 12819292335)) (lf 68726792478797) (lf 117658213859356)) (node (node (lf 8191210140077751713934) (lf 1130537656284774412) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 128656552321162) (lf 135253084520516) (lf 128656552321162) (lf 128656552321162)) (lf 16443416757) (lf 7895981169550786134046)) (node (node (lf 131403519221903) (lf 11812429872) (lf 131403519221903) (lf 131403519221903)) (lf 999917328870719638) (lf 3260675) (lf 117659958689846))) (node (node (node (lf 4899020807) (lf 7379562416274619760686) (lf 4899020807) (lf 4899020807)) (node (lf 1548443) (lf 81373255860236) (lf 1548443) (lf 1548443)) (lf 15638241477) (lf 3162467)) (node (node (lf 14295408773) (lf 9371864833728054919240) (lf 14295408773) (lf 14295408773)) (node (lf 117111747322053) (lf 7305703369191469744150) (lf 117111747322053) (lf 117111747322053)) (lf 139104127590573) (lf 7895990175650529263644)) (node (node (lf 125356406571173) (lf 9530466318) (lf 125356406571173) (lf 125356406571173)) (lf 130306960629957) (lf 16577781943) (lf 7527136360068471586846)) (node (node (lf 11879702701) (lf 1130517868833275972) (lf 11879702701) (lf 11879702701)) (lf 2056415) (lf 3162391) (lf 116561923440716)))) (node (node (node (node (lf 1204363) (lf 9297942734051098345516) (lf 1204363) (lf 1204363)) (node (lf 134702322573477) (lf 1044949473161969744) (lf 134702322573477) (lf 134702322573477)) (lf 16980386013) (lf 3326247)) (node (node (lf 112711552835717) (lf 9371900848231422787630) (lf 112711552835717) (lf 112711552835717)) (node (lf 8389107765) (lf 8707745985290935238668) (lf 8389107765) (lf 8389107765)) (lf 15638257831) (lf 3416479)) (node (node (lf 12416376969) (lf 9371954913417183887446) (lf 12416376969) (lf 12416376969)) (node (lf 1646665) (lf 96768163708966) (lf 1646665) (lf 1646665)) (lf 15906709681) (lf 9371846795140289593372)) (node (node (lf 1417261) (lf 16845553686) (lf 1417261) (lf 1417261)) (lf 16309199059) (lf 2056435) (lf 98967589650476))) (node (node (node (lf 13221601413) (lf 9298023798844391161900) (lf 13221601413) (lf 13221601413)) (node (lf 101717107859607) (lf 1130537662727225452) (lf 101717107859607) (lf 101717107859607)) (lf 17114603743) (lf 3375425)) (node (node (lf 95667109314694) (lf 7379562420672666271798) (lf 95667109314694) (lf 95667109314694)) (node (lf 4362592303) (lf 91268994875406) (lf 4362592303) (lf 4362592303)) (lf 15638257865) (lf 7526983236581629083676)) (node (node (lf 85837127663780156267462668) (lf 1130500272888872972) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 128107132035269) (lf 135251742343216) (lf 128107132035269) (lf 128107132035269)) (lf 68727329415253) (lf 100066161770526)) (node (node (lf 8707709976289488437388) (lf 16845684774) (lf 8707709976289488437388) (lf 8707709976289488437388)) (lf 1098999269653364884) (lf 1148555359906676926) (lf 123156980039726))) (node (node (node (lf 9597689991) (lf 9298113870836938735660) (lf 9597689991) (lf 9597689991)) (node (lf 12416639157) (lf 101164197019656) (lf 12416639157) (lf 12416639157)) (lf 1925349) (lf 3342663)) (node (node (lf 1225023082331226124) (lf 9298077853035035983936) (lf 1225023082331226124) (lf 1225023082331226124)) (node (lf 17114325151) (lf 114359142055956) (lf 17114325151) (lf 17114325151)) (lf 16980484331) (lf 6715389547731715719196)) (node (node (lf 15101075615) (lf 747682759824424974) (lf 15101075615) (lf 15101075615)) (node (lf 59928820162573) (lf 127557308317776) (lf 59928820162573) (lf 59928820162573)) (lf 9298262528114529304756) (lf 7527055295275178770462)) (node (node (lf 8781505959783715651750) (lf 1130533260654116912) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 9076798001593970114710) (lf 3449251) (lf 117660629778496))) (node (node (node (lf 109960357789828) (lf 7896071250339426730030) (lf 109960357789828) (lf 109960357789828)) (node (lf 1564827) (lf 8707601870102859120652) (lf 1564827) (lf 1564827)) (lf 15906676901) (lf 3228009)) (node (node (lf 47832447049751) (lf 9371900862525073948744) (lf 47832447049751) (lf 47832447049751)) (node (lf 1026937276964864197) (lf 107762206408726) (lf 1026937276964864197) (lf 1026937276964864197)) (lf 13503584176538450182190) (lf 98966515908636)) (node (node (lf 1324114368627269638) (lf 1062934733740933134) (lf 1324114368627269638) (lf 1324114368627269638)) (lf 8707800064226900869260) (lf 140204310192311) (lf 109961766567966)) (node (node (lf 3691421747) (lf 1130533261996294212) (lf 3691421747) (lf 3691421747)) (lf 1728667) (lf 3391773) (lf 1835104)))) (node (node (node (node (lf 2483101701) (lf 98967589650476) (lf 2483101701) (lf 2483101701)) (node (lf 6936804533563976614036) (lf 1130534362313244752) (lf 6936804533563976614036) (lf 6936804533563976614036)) (lf 16980353229) (lf 3457327)) (node (node (lf 918828891447050372) (lf 7379562419573154644020) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 12953559221) (lf 114358605185036) (lf 12953559221) (lf 12953559221)) (lf 16577781959) (lf 3359103)) (node (node (lf 1515657) (lf 1130500272620437512) (lf 1515657) (lf 1515657)) (node (lf 57729796874311) (lf 114360350015526) (lf 57729796874311) (lf 57729796874311)) (lf 130857723297968) (lf 9298077833243826683932)) (node (node (lf 59926403915789) (lf 882795697320525860) (lf 59926403915789) (lf 59926403915789)) (lf 1089988771796639890) (lf 114852565098911132447113276) (lf 1409068))) (node (node (node (lf 7231862348606289805445) (lf 7896107278036934131756) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 135802505322647) (lf 5460866824533992112136) (lf 135802505322647) (lf 135802505322647)) (lf 17114587295) (lf 3522881)) (node (node (lf 1006739465) (lf 109963377180726) (lf 1006739465) (lf 1006739465)) (node (lf 4228309023) (lf 107761669537806) (lf 4228309023) (lf 4228309023)) (lf 16040960235) (lf 9371657643955939688476)) (node (node (lf 1302559) (lf 936833944040112140) (lf 1302559) (lf 1302559)) (node (lf 1044949476249747652) (lf 127555697705016) (lf 1044949476249747652) (lf 1044949476249747652)) (lf 16443662517) (lf 117658348077086)) (node (node (lf 61026184060943) (lf 1130537658029604902) (lf 61026184060943) (lf 61026184060943)) (lf 1761367) (lf 8523620417) (lf 109963242962996))) (node (node (node (lf 10134610055) (lf 7084360467899201519662) (lf 10134610055) (lf 10134610055)) (node (lf 12953526453) (lf 127552476479496) (lf 12953526453) (lf 12953526453)) (lf 133056612319460) (lf 3539285)) (node (node (lf 7748434236364146507923) (lf 138551351017536) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 12953575601) (lf 7231871356900223533078) (lf 12953575601) (lf 12953575601)) (lf 130307900154029) (lf 94568469331996)) (node (node (lf 123158188507292) (lf 1130504671069667342) (lf 123158188507292) (lf 123158188507292)) (lf 114912724082829) (lf 13798700558169410289718) (lf 9297942726354516951070)) (node (node (lf 8781505959233624260750) (lf 1130512370469748792) (lf 8781505959233624260750) (lf 8781505959233624260750)) (lf 778323) (lf 3211529) (lf 112163608428616))) (node (node (node (lf 11476770955) (lf 109962840309806) (lf 11476770955) (lf 11476770955)) (node (lf 2056371) (lf 8560036924712169029644) (lf 2056371) (lf 2056371)) (lf 1892455) (lf 3244397)) (node (node (lf 14429642899) (lf 139651667968076) (lf 14429642899) (lf 14429642899)) (node (lf 1026937276964839556) (lf 135249997512726) (lf 1026937276964839556) (lf 1026937276964839556)) (lf 17114718439) (lf 100066027552796)) (node (node (lf 100067236438150) (lf 1130537656418992142) (lf 100067236438150) (lf 100067236438150)) (lf 1712209) (lf 16577798329) (lf 112160789856286)) (node (node (lf 12282388627) (lf 936857584546742342) (lf 12282388627) (lf 12282388627)) (lf 1810525) (lf 3522845) (lf 138552827412566)))) (node (node (node (node (lf 2483200005) (lf 100067101294636) (lf 2483200005) (lf 2483200005)) (node (lf 9002857885867424645268) (lf 16846258284) (lf 9002857885867424645268) (lf 9002857885867424645268)) (lf 1826911) (lf 3424565)) (node (node (lf 1171471) (lf 9371846808334429126708) (lf 1171471) (lf 1171471)) (node (lf 12685058205) (lf 135249326424076) (lf 12685058205) (lf 12685058205)) (lf 1621353597059760200) (lf 3506559)) (node (node (lf 1286299) (lf 16845438984) (lf 1286299) (lf 1286299)) (node (lf 44535120437257) (lf 101166881374256) (lf 44535120437257) (lf 44535120437257)) (lf 129757943038128) (lf 139648446742556)) (node (node (lf 97318390243469) (lf 1130500274633703462) (lf 97318390243469) (lf 97318390243469)) (lf 12544308438262509879316) (lf 1139548161054572732) (lf 139649520484396))) (node (node (node (lf 2617319431) (lf 7822338316140471222316) (lf 2617319431) (lf 2617319431)) (node (lf 9076653869361651925142) (lf 6493893499862860808200) (lf 9076653869361651925142) (lf 9076653869361651925142)) (lf 15101321425) (lf 3227973)) (node (node (lf 5435940873) (lf 123157516910646) (lf 5435940873) (lf 5435940873)) (node (lf 8523341855) (lf 129751902421006) (lf 8523341855) (lf 8523341855)) (lf 16040943787) (lf 105563585773596)) (node (node (lf 86441664369572064459407374) (lf 1130531059214909452) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 1044949476249731208) (lf 114362363281476) (lf 1044949476249731208) (lf 1044949476249731208)) (lf 16980549845) (lf 6641602572536254922782)) (node (node (lf 97318524510375) (lf 891809493645049904) (lf 97318524510375) (lf 97318524510375)) (lf 135804116164807) (lf 3162371) (lf 139650057355316))) (node (node (node (lf 13355901063) (lf 100067235512366) (lf 13355901063) (lf 13355901063)) (node (lf 94905178124558540946620442) (lf 78074720927756) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (lf 7047258181) (lf 3408225)) (node (node (lf 12147925139) (lf 8265105220901695832128) (lf 12147925139) (lf 12147925139)) (node (lf 46734412128261) (lf 8560036930209727168534) (lf 46734412128261) (lf 46734412128261)) (lf 16980484301) (lf 6715398554930970476572)) (node (node (lf 99517413499013) (lf 1130512367651176462) (lf 99517413499013) (lf 99517413499013)) (lf 130306155323589) (lf 17114783975) (lf 100066161770526)) (node (node (lf 4362477615) (lf 1130534360702631992) (lf 4362477615) (lf 4362477615)) (lf 2056413) (lf 3375377) (lf 123158724870216))) (node (node (node (lf 1155085) (lf 112161863598126) (lf 1155085) (lf 1155085)) (node (lf 9224227824150015983770) (lf 7305703363693911605260) (lf 9224227824150015983770) (lf 9224227824150015983770)) (lf 7449927751) (lf 3482023)) (node (node (lf 14429905047) (lf 9371909871923351961676) (lf 14429905047) (lf 14429905047)) (node (lf 1468229559387742214) (lf 101166076067876) (lf 1468229559387742214) (lf 1468229559387742214)) (lf 1144045712696983726) (lf 7379562406379015110684)) (node (node (lf 1035927981531652230) (lf 1130512368053829652) (lf 1035927981531652230) (lf 1035927981531652230)) (lf 6510223433) (lf 16510779576) (lf 138549069316126)) (node (node (lf 31339638579237) (lf 1130531063107223622) (lf 31339638579237) (lf 31339638579237)) (lf 6510321693) (lf 3473695) (lf 139654889193596))))))
set_option maxRecDepth 524288 in
private def p18487 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1954252423984722e525efc33f0611194e32f868f0ca52dce00c8068874f2dcc16a43a3874e0e8a341c47d0d052f761178818978711f45e14bdb88be11e42514bcd80c22e32573cb7f17392b6657385dc87830f045e6469980be0f0c185460b8092182a344c411075d19d634486748d03089c1258ad88cf71a0433d46258d32189412f4bd988fe0bea242c049090a182a5ebc48d065a0c221dac56904810ec61d883db07692f562b483ca979f008c03745e78d0e179a341c22502e1155e0178bce8893112422283b9175608a432686830aad2f4e2d281b50f652f4625a84cc828305040564bc1978219322ebc5d700d12f3e1b482f2979b0efc1fa4bcb8ab2115a334c233046a09fa225c6890cd2112a341c65b0d0502be03a80ae979300fc56cc48515b12f1e2f785fa978b121c0b84bc3836605ba33ec033023119ce339860e84130894104824b0cf9068e23e82250cfa19545de419d8346067413f4bc18cb618325dcc64d1772127a5dfc3e506d52ef622d84a4977712442b8845509fd2ee632d8670976f12945dac2fb0c4619aa1e6c1b502dd0f2e1e583e307992e5e0308b9697670e341e44bb18a4611c422b4baf975e03ca015c02b02622b8a339c62d0ce612825d7c5e90c952eae24183b905f92e1e5ce80410ce201a42edc65b0bb5090e24b805506150906120826b0485226e11381710caa129a33ec47d009205c2305c0d3044a05c4079860b0bd319f42f4421f80b60c2210ec21f04c6087240cc061170d03ee07d84350791204e40c889b0526204a40cc28905060a1440c47fb8ff61ff62dc85b70ffd1fee3fd85b50ff92e8e1ef83d9059216b203dc56300f5059601681648b5f09a413085ae8c2719fc3094b9d88f612925c2c18103790e8e1d183f495d301d40494ae78c5a19ca572c075012d1a16205840d05ed1886342862095c701d404a4ae1824a047c04a438f871e14aa56fc07501592b6e0c2801095b3089c0b84ad7890e0bea56ac04d05f92aa60f8827e954f125422b461b8d02186a552c4a3130b05bc32ac6370cd5191634286548a4f115c2c7852707e9188e34386448a4b163c292460988be0c7417145258a4a0fd20aec20708c2007c0ae424b8496182434386228cf315342cf409d886e0b3c2d740998132001c04e40cf86fa033a2b7c58d086615bc2d645c589660e0428f45398a9214e422b45a18b1a0b1421785ad09220a6c20785a107a712dc2c04355885e170a1a9c35307a60d522e1c58d058a16ba1dec3bd0b9e17f22e0c4170b4116062c5859f0b42148c235845689df009c239835d842605aa0bbc03305e1056e00185c50b85051625e834680cf017c03340b38b1a15642d683e30a55019e1e18497061900f623382ee807311840ad4001800200f40338041007200fc56c80c315ce00ec55381c1173a05ec0bb849904a6160a03dc2c90b55019e00080c3018a00f401f803b0072019c5748adb15522e82033c001018600f401f858115aa2b8c01f8581000200f401c803b154a2e7c56f8987130a019c05980af028a001c03d8b8515ae0c941ae8309060e0fd42268bae80cf00fc2c08001007a00e45cf8adf08f2030c56a806703622e1456b83250a220c245708497096a116c57284a90cd6170433c85a509dd2e1601e803f01862b540338b8506a214445704ba1893605ea2c0c039093605ec2c081c1000200f401d8aaa8b030004061803d15d50e961d083a507e90006000803f00822c54000858117452e76247817a962f11e42534581807205042c081c1016516065d580019762031401f8b17176200ec01f8001155d07162a38580800300e40a080ad001e001c5d98ba1038e07145cf810d1762019c01f8b9d061a0c1c082844d092e0c9411e81f102d62c6c58c8b1300022be25cec039173e04345ce4bb39762030c01f8b0e9763126c01c830d093603fc01c817c8b6316342d84baf871a0bd25d6c03500212eae061804116450d76220835d070d0d9e236836705ed2ea6343867892eb25d44b983f4974f180c3364ba588ea00d41794ae38a162b8a301c6890c052e8e020803b15712e860a080b0973f0ca4303c48d0611000623c845f00022e1425280850ce6056c2e6c5cd0c0d01f6092807c973b0f0c2c14aa99552070456d48398b6620e25c9c1e917252e6e5be895297270b0c16c45f9972617e25ccc58d0b5d2e5e24d8308972b12640be4b938d321972073c0e101ce00425c8c18303a52e3e20883ac971b126c186417f893605fa5c2c4791709179633e85e48cef1a0433b4b8b881a0db2351c6810d452e262c585a08c7b1a2431e4b87893605f232cc5ef0cbd184634786108b9f173c32c46418c82196c302461f8c3e1a142f845ab8b1a16aa5c2c00108be2e0e1718b81894a2dfe31e86890cd92df6090812501592dee0c181ce96f3060c0d64b7784ca073a5bac04f00de001c0564b69855a2da22e8c5d10bc6033a5b9c6310bdf1a3c2f7461d8d1e18725b8c38907792dbe0f88b6d83060a7413f4b6b823610240954b6983de08b25b3c47105e918de3438608816302c400580b28bab175431b46678b82199c22546178cfe185a30ac6990c292d961c683ae8d1b1a3c3464b638c5e2d8634c85f896bf1a7c300c6650c011a5e34c86968ba7174c2fa4b5d823602040968b5b819e2d662f7868f0bc12d5e261827907e9) (ReplayFast.packedGroup 6 0x158421985ac83a3075413681d098a713ec1668b9898a3103c5c44c4f872a035a626c29b1711312e1ed83c8827f10ac15f8555027d2d7e2378168827f03bc2d38b5f027d31262b185ac988f180430c4c45854e2e22621c4fb00f531062a0859e987f1374269845698670a946194c398a7e30e261ec3e506e130ee23682f498730a94207859e986f03a41d74c358c4217f2619c40f185130c623882f2985f12540bc43918722035a32bc5f70cad30b61c683c6985701640084c2989c22e22613c497060930961c683aa984709b40d44c1f810e307a610c1ef0c49307e16d8401183e0d4a200c28b0802021c06d812e983f18a42f94c1d892e2f9a60dc34707e930660198b68982f11a40b34c1580be0c1a067c0850152077409e80cf1827178c2ff4c0d804e05a25ffc32d17fd05be243816e81ab03540fd4001800201a2605c2cf086e16b2601c05b17c511961cd846482e32f040b8435980b20d625fac02d02d12f6623a8bd8960700c45814215806211cc10a816a97d311d401a82f697b300d417a4bd783722fca5b7c19f0a312c361928480961711e45db414180ae0502197c467065e1202583c033180512060178be8879b12041e64b0388d22c06108816a843f123410f434181d2086a194c3410985087e194821e95ff11cc0b54afb87b20f22573c29d16f12b4e07b80d69587123c234817d02f605ac5b78168955b11d40b5498584da06b244dc029066201ba3e3c47502d119ee0cf81688c9f01545eb464980aa0cb40374627848e090411287c686eb180c608436f86de0f741ba45cb890e01340da89848893117c573899c86b3072444d417397ea2672078c47b176902ae55680ab02e6014c247817d04420d641998b050222042c0608c0b01e213b460640f1861e011c5808b0b15862b4c5ec802101a6191c32585e90b9603c20b9c11702e5111e309862682e705cc58280c115f905ce055805302e607641ac830f02162c1c57f8c0d15a62f6432486230cf619ac23d849f088e11242788b0d0362183e24c817a82e705cc3278afb01822c122f3c18b08ad16fe5bf844482e702ac029811103b20d6418781730c1e2c0c6068ac308be206423c80210216127c1108ad30cd6010c06985e701e202842df4c118cda127a607c5470a8a0bda606cafd03862c2a5c6c3a905ed193e05580531719183e581832d160d172e050815a83830d2c304417396060c9c58040ab955a2be41ac81c1061e30346078ad70c9e183c32585e9090e011408b810b02222bfc5698ac3044a008406981730156172a607c35906662c02606c3590382302e1968b02838307041ac830f16062be456b86230cd611145834c09881e166a0e0caf903822ab2602c49306191a0e02486828383045c0228359064e0c3c5838aff038208940858ad297f3102c1d641c183822c025f7c40d06d5070622f81c097db1174252499d803a2fb2232c46505c9221e01484a988ce0bca1acc35900a62f3c5fc4359822e30041ac810b15fe2b4c57c822517de2c0a1accb0509522ab45fc8023160a04446008b5d08ce0bd4179841106fe0d641d783e308861fba1accb0506fe0d643f7814d0e690d665828c0117f2008c5ae846705e60bd420883590742267408581171812030457e850906fe2b4c054888702a615cc6028241117d301601185570a3601bc00581e7012522fe44280ef10bd221e09b89090872221c07784fb059a22fc60281d69813014c0374c0787c6110a602c27304751a3e0fb80d68d0f014c0e144a98d1e01543438b01063a2c1a253c4870c1511162548445094d300e1d48b66980301541834bf997f22ab25ffc0550d0d2ff621b814697f710bc2214bf9960a02ec535499d933626741fa4bf7868601f25facb7f17e10bee23d82fa978701145e14bf388fa05ba5f8c45f09452fbe56b8bc117892fb61a6860897c316142918582930b261456b4b8788ba12a25b4c46d05e52d765818317160d2d5e1f183ae930b193c307816e8387070c44dc49502f51a3e5818311160117962f280028617126c1854687891a0c2a340c47d113519fe18d8b868cf30a445ae466588fa2f82331c47d1309196e23e84a68ca300fc340444980961122326c59116ad16862c5867886ab16841aa412b823604aa09cc11d027104f608e813c8b2f161c2cb412d823604b2097c11b025d049e08d81268253046c094463984922da209fc11d027d04ee08e813a8b4f16242d345f78c7217da316c6650cc5172e31685ca8bbb18b42ee45c98cb61722315c65b0c9917ae32d85ea8c5319fc32845e38cfe178a2e3c68f0b8d16fe34385be84bf18ac12f46278c52097a2e3c62704bd000e2e380028b7f16fc00145c98b92000a2e5c5cb00052fae249830497b3011c5ec4bc5809a2f121c7c58f071d2b5e0268ad68b5f10bc2d745c18b16170206bc12301ad14ae2c7852a8b5316342d445ad8b1a16b209ac11f0269130e2c884c28b3f162c2cf459d8b1616722cdc58b0b35051e09081468b47162c2d1423980ba08e234cc4970d3115be164856e813b163404e417f80c205fa5f4c36105e519561c683c4838311f432a8170835f014c0e0817a835706ac13281ae815702ac0784be780aa0c225f2c05517c7124c184455788da155a5b7c2c716dd17d62fa825f0cca18aa307c62d0c1d261658b81b513092f860da8aa48cab)) (q (ReplayFast.packedGroup 6 0x190615086408c070a5430140b580aa02d20b7c04d02dd1196010846492eb012c5d5409b88e2026a3e3c0350f8d25ce14d8c5092d7106c62b48878666221a185c061061525962038c628aaf101c1d38c62834f2e942ab81a692c315742b384da92bb10bc16485ac92b310341c1844292a70a140f082d48b9b101c2e6494f8a8e0eba1dec4fb0139037649e893b07e901ce1de813a803701cc00d80dc929b07a45bb82d8923b0f641f186438a8e30da320c5410b3901d60e781d300ea30aa301c4090259175e2b0857e89d313a42e045cd810604b22e5c2cd09f616aa21bc55f17950b3e1678437013a16b427b8bca84bf0b3c5fe41db855a076c0c082d504be088c0dd43ef804e31ea1b2c01908be19fa0a1c143059a02c20d2c03f17e502d61958bce813700cc5c64025800a0c2200bc017123a09d450e8025132d00e608583c8804b00140118024802f005c50e827518fe026c13a89c7016a00e4090816d80b22b7a05ac27904de04840e780b1007303241f74017807200140128017143a14344e180bf016a254a01cc005002e09e41378039091e026c0b681d302f505b600280b50049026e00b8501143900e601c8a1d002e14040028c69017a253a01cc005004a00bc01c89fb143a005c280816d000a31a405e895d0b9625ca01cc017000a2e7c0648a0a802f287413a8017061e155c6398038802f005c01cc2751396048401c8005017a2b7c4b54039943a032463f8a0e802f005c13a81a501360d9413a8039002e069404d85cd18ce00bc2eb45cd84ea00e400b81a50136287409181250bae2eb42e68b05142a270c4d4846106e9175e5be89bb017a25622e6c46d1619026e50e809b000a2b820d2c017007209d450e81a5000a016c63f85cc834b005c0d2836586ca31c45be83ee86cb321c50e41a586ca117c4e38b7d017a253c0d28375807e19921b2c03906ea01841b2437580c231b41ba45cd93860fbe05e896086eb259405e89c686cb09e41378b7d03a624a20d2c3f307d20f841f78c78816b048456f4017802e001406480bf173500ee23e84a2802f005c13a803b143a047c09280c901262654320836480772b8413a401784ea28740648016807309d41ba89750072004c00c80c913ca287201cca1d023e049401c80c9012a31fc049803b031e069432185cd160900ee1a48c89013500e650e8005007226641a4803b0c7a3224064809a807300b4002818f0076180c01c80bd129900ee2eb81250242010401f803b0169266608f809892eb25d44df436586920d941b489c30c1226ea4caca1d031e069401c8994802f047c092801692eb010450e811f024a005c50e811f024a25d404a8c7f01260d241b489c3031e06944dd8609132a190c2e6c5cd007125d601789bb08f603c45f8437584ea28741ba89bf13a201044ba8997823e049463e809492eb26945854375943a0fcc1f483e107de02f4064899906ea25d450a8c8d18fd0dd623d8a1d023e278404d8ae10132004c017802d031e265c230837493c311ec0208bb517b5266650e811f140627dc1b28c7f18ea0264009802d13c2063c4cc8bdb174e00e24f2cae101370d941b489e4802f004c00c8017137626541b481a5013532360028b7c99170d24644c45f05c531c62818a1c864b0c94638435f864a0d7c5d24c878a06270a641c02d1905321601a8c7a990711bc0d2816899030cdc0374c7f86ca2b8245fc1b9117e1d4263ec4e3012531ee0d08b5e98eb00bc1b08ae098d709e4133811f024a025404c802d0351319e091812500c20042632c0230129071e0e380b097430fcc08f83e1024a0264049802f06d5266e16987cc86bb0d740b5898184220eba4b7c42b0279201e403851104e924a60308ba0900f047c1f483e10242110c0ab479984aa0b622f2c351100d0dce11d82250f4503762f280dc84eb24ec13a89c70186247213ac9c7004a013c63a893a804b0dcc6358929004a11b4014833112dd0096133827918d6319c01381a7138e266c012898107de0f8401283ad004e09d40c8893a84eb099c08f82750f321ae406d8c650f1d266e013899a926f11ec5f84929926e271c5be8c7b018224a263dcc7b126d31a613c826f18d124de49b89c701722df44b04c7b818e271a63ccb7d12e931de299852a98d3073c63449fb93d20c544fd4c7581722592639c32113d125365be894c98d7271c48e80c31275005600a8c6a800300540004c7188da25ba637c3c90619269622f8461137600d44ca496f86be0bca4a0c53f0b3d244e2d288e690671144275437386e6271a369c6d3010620ca1b9c373128202e45be896e86e7319c1338279035a244c1f783e1005200941d683f306e6009c49d8195134a0d4441f8981023e1b54133827501b62054632c117042d269601489e89227269449d8b7d0172244a4d2c0c318c902d64ae80b5134931b60928121016b072405a4c6b95b20002634c125024202d21bac3750071319e0918125002131960928121017a02b449445a188260a842d04c63810e04b226dc4d109b6115a21ac46d08d60eaa081c4350ad2040c1e44633854e106c62b8b890a66152a310c6210c6531862c884bd897a0fd22a5c4d9099e115a29dc53b0a96115a62fc4210846238262ec3ff18b1316e1f583e50791316614880810259105620a853f18af0a9c2cf4c458836311262ac2cd03ab) (ReplayFast.packedGroup 6 0xda61b48a02831b06342614b1b963634540648a429a2b2c6c55d4d039a0229446818a569a2702e405e8a3c9a230774418468183be07844084097807e1a02007c00f0012025a167c29d03520b3c0d64d0f8836168a1fec3fd07fe1c32686c295105d342e1be837f0e1534261908b3e8a9b13842a64d0787fe19e2682c287025934066808b41062a2d2a681c31314a5340618d8321167933fe1fd83f9119933f623784ea83e70e540f946cd99fa1b440ef86cc99fb07840ee86e082ef2e94177817708e2087267dc46705e9236e1fe83f911b52cee5768b3b04562c4267cc3ff07f60fe4389420f853a083a606c4d909be0bda354c0830d512b4e2378c0c83e707cc5694833889a20ca67bc3fd07fe0fec38b48c586fa2312507c29d141d1c861fe83ff07f21c8267acb49169e0c6c52a4cf388da0bba501c46d140533c6143828505121b6a677c05519db009c0374ceb8bf204ea357c08501021aba674c02708312cae0f980df01ad293e04186d090df077443747a5949e1e92472c37f11c92c6e05e80c114a91e963d281dd0f212bf60db81b316352a1e0dc8b2a832f2a0c0cb8afc90eb0dfc1be8874949f07840ef878c877710841dd40b7956a293c05b8a8699cf2ab45e389c299cb003400280ea995f14d465744478826111a29cc4130a72167a671c1ef19a5160615385808c430ab43104ce1800e001405644e789ce337e29e859c83f714a40fd422d83de0adc116420188d6153a0ffc547068104be08d81ff040204ba048c2a30121079616181e51995337608b8582884f0ae42134cdb8536330e1608cc28c3f07bc30f4cd985362502105c283041533562ad8cd499af156c2b28c3e99ab159426d4527892e149a669c1810516171a4e5c4e3139533461478596887310e41fa4ccf8492282a666c2a504fd188612486208c3f0a3430f8aac976715845d94c21856a3082665c25b05b133262708b710b392fd60fc823c884f109c5fa4cc7898a14b42cb44e9854a13a2266cc99099933162b485829987094416c49418826250230fc0db0c3d330626f859a89cb105c2724cbf84ca05b265ec29b0b3d13962728cbb8a7a166a65cc48d08ad32de29f8584888f14fc2cd4201840e0804223819883ff0a2c0ff420384060662312c4ed0a2d0976157895283ff17b42f986250c2609740ff8198996b060c5bc8cb3835232c60168c3588d205aa31cc1f90a6a0e3a120c56901fe09021b7c38106dd188631c862105a92ab6146840501b604aa4e1c2b7138510a601a8aac845b03bc214822d186a04ea30fc61f041532be2a184568bef102414a85f70c052dc60d681a915ff00b457f413182622dc2656c00b000a025a2a6c2a10a9a104c2d1496f857e25ba655c301067932a615682d4971f0b9c5c7416d83a605b40e74bf58aaa169a540c1f10a8a14dc297417d83a6073424a817c947f0a846204a39947228fc05b80bf1501160620d8c450b0212dc04e4b7196e22fd410b4c49859231225b8c21708e6086a10cc21908de2dc2609cc130195066e5cd819a994312cc2c24a4b896232822fbc5f71495329e16282d8994b02046474ca389ee16aa650c50f0956142464fc32908ad32761f683df075910ae2f682bd16c210aa64dc38900e710a40394b5996b2034264cc6770cdd083e139820f03511606605809d092216023d7c7af0fa1308e61182d8990f0b146434b958796014c5ca4c97852a17325b5c29516d53256255858299270e4c2ad853716ed32460ab829d01ca0242558c1f10475292e34a8596947f28fc52c80c5156128e651f8a390176292a647c60316b2032a646c1f10ac608f2643c1eb05b1183e029860e98ff014c0be4c7d9506293405b8ab2894b0c3c2524c798542170263ac54701d20872639c4910ae131c6280858498db08fc07c815698d312cc19e4c678a8225aa62bc5410542167c1ec83db0c82096426c84cf18ad318e270864098af10dc2d4857d16ee31462448456986f138462243a7855a0e9c2e64c2b81062d6a5fec28703c2155a2e0c4df0b812fce14385cc860703f418183ca97af0dec16d835297970f6461e4241848224a45ea4a15853a05842a28218885710ac50a4419809e01ba048c09108312ed62b1823e975b14dc10d4bab8ac2302a5d3c545096216122e8c5d10bfd2e8615d813c973f02a415d89e09737184c2f94ae387022fa2167c15f15c505ee04e84f3059d017602e817a971b12cc2b1858286df0b9c1b74b7d8986115a5bbc1f50a552dc610c821b006205a25b6c5450b092d8e5b681f508ad2c362f68b610279106620c8134961727ec0028029061a0cf2570c1cf00b2074a1f9c3e107e62e841b8405980b205f250ec4b30a392856054813c941f09fc0c38456841b0a741064a0b96c60b52501c02f05ed1ebe0ef87ae93f70cfc19b8055061927de173836a841b06a4106827e8c2b132430a49e5830e0ca24f0c42902792746158813c93970a8c04881ac938f061c261467b805a19ea4e1c0ef085204ea4dfc0e9076126ee2048c588a5f115c0bac56702ea08f2225c52f0895159e2ae856708ad1856042819a837b06f430a862e935312cc2c1429f81ca0a7c09a44f989ea13e422b40cf8576033a078c31101e12536161894c934b11f45de4449862e11220b9c31d02e526662108b70932f11e45de4995807e2f5a4b2c29112c9))) (q (q (ReplayFast.packedGroup 6 0x91622f89ea847700c4580422b86a203720dbc4690b22163c074c4ab08ad013e027835f061e03a45ec889a828f0fc41ef836d19060daa074c1b7028e00c40748c34836f013c1af81b70852226a0dbc3df07da253a0a3c147009e0d7c49d89fe828f013c1af891f063627f2027c35f004e013c61a8429028e11844ff414786be013c2148027186a051c1898a1a828f11844f6404f86be0c3c0a3804f079a06ce1b88ba4809f272422e8053135e013c4b4845d04e209ec0278053039a13320a3c27108ba013c028805306be164413d858f04ee051c4af89a7131606dc4ff84690a26115c0e689c1091606cc1228a090456217a0dbc45d00a20d7c4c58053134e09c413b81b7048e089411d87c4828f11740fe805100a6051c0db89af131e089412541b786be0c3c1ef83ed08c2276c5ec84ef1301051e0a385131435051e22e8271009e0f9c028814700a60d7c13d827707da073425083730916122412283cf022e06dc4e98955133e22fc4c441b784e209dc12283e7028e06dc4c3894b099b06cc3d541b7836e25444ab84cd12f106de31389a1137226d41dc8229036e2182313c8bf13be28cc266c3b90c4d0dce138827b039a25b44e689b10366045c4c889b104e209dc1b989dc894316442c7845708d2286a22ec30f19d90f364f589fd062228321afc30f06be29ca1b8c3f107be3214698837086bf0d7c5358a7713da0f9c1ef859107e209f423a8527145627e44d8830f17b22e9421483cd08ba28a21e6c1fd04260f3222ec1fd07da14b43448211079b19444ee435f94ee0c3c191845d05f227ac3e3847507462e940c789f908ee124c1a484cd14420e8c23b84a1007e2e941a487c7031e19b433586750c6e2f4417c835f142632141e6435f86be287a266c9ab136a12d4266893c88bb29dc17c830f13d610a45ec854708b929de5388321061e29ce677891e94e3286c535c46914d529b62858a6c94df0ddc24d806117bd285e00c81c093f316442c78d12938b03244e6444b8cea112c2654963862611921e6c9c517860f3450b89f91806258a22ec45b08ba28bc50c835f140d298623e803f14c226f2172c45f0b1e162c10984730a9e0e641728b7f007529b62c8827b04e216342498c03039a13fa535c5910b1e32e2534c02d033e2b92531c59107e209f41f383df13ea149c4f14a6197e219c42ed8a5a93670d4417149ab9356268c4d3835f1365296e1908b72927b116c250493b94360c6c48f489b923e27f418a89ea88c327f418989ea88b316442c6849309fd0e8e2c8858f08ea115a0c9c5910b1e064c22b847709262fc458b89f086cb28b45ed89ee832711bc239819308fa2e1c4db4193977a2fb4517416f88f611f44d3414f88be11744f940458a0e01141c18099153101160a78383013228f41c180990a060e145f28193008a013c44d836507462a5453c8a8f08f6117c251816f0cd50e8e22d809906ca29d423e84a30cd62a440b7c63702de06c46994365809e24ea022c193070a2f941c1809906ca140c0228a5f106a00a4179846108b22a5453c847b074520d654883131515118622d8be508c229cc23e83a288c311ec53a83a38ce62f0a022c38301320e141d18461106a01145308a62906b298453c43a387060e141d18a7914c629bc0228ba508be2a3a1d1c45b106a29cc52d8045808a0e8a41aca5f08b6011c53a83a383662a920c9c38517ca0e0c04c83650a060e8c49e8a6b013220d40c98a9a94c3064c3c9493d80a624ee548831311362a2a32dc19314d50e8e0298cec86cb142c541414f870602642858a8314c20e0c04c85070a060e140a783a3127602641b2879303ba196c53c8a7103262e94534465b82de18dc335865a92770e141c185030a0e02640a783a3008229845508a770f2607740c9816f14da18345d285db16e62a321d1c31b1531053e1c180990a0e0e140a78a9109262f8c182800b000a051454c8321085a2a2c49e893b05e20bcc1d18a7f88e234820a7ca61070602642838503070a02f40a78a951806298a0a7c065029e300c501414f817a29cc5498a5b007e116c55281b103ba077c058814f104929861c180990a160e145cb8a6114fe02f41ac8a5a94c30e0c285809915060e0c28585030a0e0264530831b08f6010405e8a8508b62eda542c35914c5298654280bd14c207246994d3984ae2e4a5cec45f06262e7269bc21102c92a9623e8aa49a6b138c28d4c418542103c6204aff84262bfa125c24b178934ce0a680b09a63067c3e34ad5890e2b52697c26104c61a64185823a9a5b10b46164d2b8816301c1d54d299a2a2f3a611c2991845349e32c843c9a4b10345df84429a470a6c2ce4d2188162d9268fc25b194134365b58bc7027509360f8824d0681323626f8446971b0a6c2e04afd859a16aa246c48d0609135626a83289583093c646485d849e2e3230cc2871a19139e15284e684f309e400b84c504ce06b20edc61903b5189e07686268aaf0a442ab42b985722172559ca51063a295a543ca87155e2b040da8ab2950f2bf45438b0e9a3b0a440964bd581fe2f52686c2911a1931d624b857083e7096463a40df81be07ca68dc423084a10843c44d1988e20bda5d0c0a91741345e42a8c970db928ee51c80bd0172030451d4a358192031c51a4d15801600140494d138936115a63ecc7d1407344c52180c314bd) (ReplayFast.packedGroup 6 0x6c40dc89291345005602384731436004c1a5847908b6013c51180e905c218f400a40e9869611e422d84b5009e265c225866c80c313b426283770a31011e50d8027002613b4262837702d22dbc0138169031e116c009804f008e24cc1a7899719322f42023c02702d2063c23c845b0026013c1a58bd10cea00563368bbc8027004c0158015036e27fa00ec4770912122c5028a09096a1484333401594e2004e5068013005627f400e891e802700ac4fe8015141a004c22d8047144216442c6849309fe06c4030804f135e02be01f8aa4808f005450680470a162882023c015141a09a4138858b0b1a288402383850891005600a89c9141a0054057810901d211e4009891f01e218f4098801308b600ac02789db094619ac31b814f13e611cc4fc8a631792268a0a7c04f003232245118473045504c65068015015e14b424e858481e311e422d804f182102be08480e908f2004c22d804f026219b4335863d0c6e053c0b28061015e246449380f108ca24440b18914815f059431e801308b6013c0578995134626dc0788465125625ec0b1c19f1a6d02be009863d02ca013c0b1845b136e02bc0d881a482cb163c2c58244815f27cc4bb80f100b602bc4a341638b1616543f8414f809e245c0308a61133d04c6009845b06d9042607484790026116c015804f13c6270448d81091702013c0788935033e2bfc0b28a07042211944bf4109803211e422d804f04d209dc5f8866d0c7a03c464489350692067c04c813102c903a6015801d13f901861f383ed093620640308bdd046231ba00aca0d0026127426281d90c49004e015801313c6280464189350a22270400a891b08de009c0b5826904e2162c2c680b912be33a41c287990495005628689ff009e00545ed8503140900566418935009e0052009ca6b0026289c6418511127e2734061801d1241004e2c8858f0026124c22b846f143d011e5cb8a6c8027004c2888a1e803b0cac677401381d2007408489cf008e2dfc0094109821228b46418ad3128a030c4924109809e2f6c336863d143e004e0278b5f0082004c64540e9809e09ec13889ef13e226f423789f91346073c0da86630f4e00fc1958918803b013c00e836508de27e40c94047809e2f6c4e9401d94d6013c2c883f104fa0f9c1ef8047139e320c237892f13f2149c00e899f0af60b942c140479442163c0238497187e287a023c66f0c36063c13d82710b16163407481cf008e26e40da87b30f6216d40f140e984f6163c13483e704e20fb4494849b103201844fc8c3f02c60c340d6807502020f22023c27b04e2073c4d7858d17a501062c8858b19f900c62c8858b08de0684275402b8212051c027804101d225f410a81b713da11ec0a780311266128c3358623008e00ac4ad4047808e0bea018c04101d225f410a89f3006204244f381470b160b744de8c7b13de0d3c16f42dd8082042406389e681d3042402089e7028e16442c580e913de320c23784eb126606840b0c0c7137903a606c81090082279c0a3804f0b22163c2c5858d098a06dc4f6847b08b6128c33582dd0fc21f5c264834f0f2624cc0cf851902c20f3c55389f501d2268a0b0c04f07be162c1f6847302c20ecc1b989f285bb06dc22e40e98c4618dc5e28ad50aa6155433387ff098e1fb2020c109028e013c2c8858f01d2010423482dd045f0d2c0e0c36b0fad01060748041004203640848147009e0f7c1f683cd08e60ecc230847b038208bc50c41c183822dfc49b4461942228a41a5839b0fcd112616c824a879b03a42628041004204240a382f9009e147c33d83cd14220d2c19b87d6879b118c23d84a30cda18f40e080f1127103a60848a0d079a11cc22485910b1e03a450d444987e20f9c1ef83ed0892037650f8c8301b90f3602080d9193a042417c804f079a127419b87db0736288a1e6c04101b232740848147009e11841e6839b0fb6287c2c8858f190611bc1b5893e88c30d343f2404187be0fb44c18215075601021e6ca2f1906251a16fc5950fd5010602082dd82122832078c01d136501064c1803104d209c41e6834b069a01045818a1f190631ec498892f05b2266a020c34d0696013c22e87db05ba0b7c0888461127e244402080f1173911866418a270cfe248a22ec10905f20cda1e6c109028e013c3eb82f90b22163c19b846906d712bc22b424588e608541098c9d0a9d04260db8109048a14b42c2424b8ff60daa122c1b71436091408483cd0cda18f412543cf8c4616442c7845709322b5c4d1424b809e09a4138858b0b1a27ac4ed8a2308e608544c1802105c608ac4e482d905a6092c3ea422b87e20f9c1ef83ed0a2208aa1e6c47b06db013c24f4109821206dc17c8a1b144a11ec2ba8a2313d6286c027836d045e260c02783df0b160fb410a82110756288c1b9c7e10fb614c43db4115822a260a117c45f045d0db64f58a1b08be013c19d84ef144604544c1822f97021192084c1b705f20db41178a1b02120cea117c483036e013c50d89eb08be08bc4c78bb912e908be4f581b714360db402783e705f215441f683c5090616345f887e30fba19ac2aa8637178a1f0c11789ae8457287c33d822a86db06dc2a8858286d71f543e8835f8b661f4a125c7c90fa60e142d987d0821327ac22f8483009e13bc511849f0cda19ac31e862312c625d44c18109131d)) (q (ReplayFast.packedGroup 6 0x173222cc3971835112e6158bf28893140c28881d087e301fc1f6c33901521742120c25304810f4e6258442879f0e240c843cd882e33021dcc42d12b1058e20d8162876b0e044fb43b3863a2e0a1d5c42d08160e345b2857507910e9620789590706137c61e43a3888e143465b439f81fe0ed21cec53f16c90dd62198bb286e710bc62943718abe15642a58446845b0924116436d899e0db45cc83d907ca2e2413284c286db09841368b8906d70f7426143658492187a1aeca39147628d452080c314b90d4604280830db90256005800501290d3e0a38ba503e50d360c584d48693157c27e8afc868f03b409c43418ada15ac22b4339884a2e820cdc08103363172192c389087a194c1cf42fb886616a2172c40f085a110c223853f1a423094616803306490b8e217840f0b5a0b7c5cc4191880a036c0c8403f80da01ac008403b88be00fc52d8ad900750b86228824f03e2114c226852e85bf12441e98b8885bb158c4ae40f1896e03c213ec525074a153a13dc4b30af502ce4a0844704c6098405985ab09ee152a00dcb6b0036180a13bc42519d610f2122c02f06d20bdc23885a2847712e403c8346846310cc2b085a8804f009c0b5422f80520bc2115c47d0c15085e20c80aa842b123c63f421384e6099410b42118422084c54b834b1515084e1a78351167d08465a88a9b069a2d0a0f1c42f0b51073e16285aa821f043c1e541c384f6070a0e2c25b1725070e00981a88383174409e41b9852e1e620dbcd27155906d60778c9a82c3094c0b041b3870e2aea0d2c6290cc105a61668168834717e421e41a189be31120cfc2a509c216720c9c2a5185106465568657073d05ce5e38aac82df1384626416989f6074a0b2c2c503a9058e153813482c307c41648bb4829f045c65041478a8e26fa098c2c9158104562078bfa8213153c2c2401d803a2c8a074c42d078d037620780af885a110a04bc6730d05013e1898b20808f064454d404183ce2b9a01ac2971a7100c62f88645073900ae2178958803b2cbc1dc8aea8033103c65e4015892e2ec2009c015141a007400984290032151c571401d8032004c214854717b10066009847507be0fb400c823b075e007200cc013003200765718bd88033004c214826904ee0d0200ac013002a287c06e8c85018e272200ac4c5002a03a400984c5002a0ddc1d184890a35005600c8377002611d402785910b1e06cc6988371002a0ccc488834f038100561bb8013098a0e8c00a84910a290056009837706e22fa400a81c508510066262837700260e8c23a804f0b220fc413e83e707be019400c81b31a620dc42568be9067a00544fc8527018a24fc4958949012e24c200cc013074612ac0744015802611d401a83df07da0d72009c019003a29ac00a806514de004a00ec02b003229ac00a8013009e00744e2845b006226f44d1803f015e19940d8845913e100c6009802b009e005400c8a6b003a271450b863d0cda064a00ec01d003229ac00a801306ee051c05f80c512da29a449f401d805600540098377028e013c2c8858d08b600c44d189a5015e19ac0d88637003a0d3c499867b14d211344ad899509fe27c2018c04f002a00ac00985bf142d00ae00a801306ee051c00e802b13de0d344a180c9139e29a405f89708057007400c8a6b002a004c1bb8147009e163c641846f0062010461f89f9092600ac1a6893f128a24bc495845f06e900ae00c846f13f2004c1bb8147006229ac00a804f13da04244de89a3007e198a00ec01500ca0064535801306ee0cfc0098377028e013c3eb4019802a01940098377028e00ac02789e300320ce400e8a01190624d41a687d6803b00ac4f1801900260ddc00a80650672051c027834b0fad006600a802b13c60064009804f08d2011c500846306960b8c31f8677003a063c5e881151409007601589e30026011c500834b002a0064027846305c618ec31b84690b22163c60b84570916123c00e8a09134e281c5e4821313ad00560098377028e00ac02785910b1e00542348a6b13c6011c1178a00822b16442c78c50808f00ac53589e308d2004c1bb8147009e16442c7858d1906140449a8a05069a115c24584ad1226282200ac01306ee00ac00a891b13fe009c02389351902014c0b78114808f011c013801306ee051c0cf8cad19010456009802b02e6278a023c02b002627fc02380e986ee147a023c02b13c6004c1bb8147009e320c01889351382267431e866d0172257c023835917b62812023c16f02e5005600a804701d2042450f80130b22163c641846f08ae11dc2498173128904262c8858f13de27c423780f18926115a074c01306ee051c07489ef190600c40b0893281d311e4009804f08be127c336863d133a03761f883e707be0fb406e4047802a004c1bb8147144e320c018893f018e273200ac015123e286c4f58055008e03a40e18a2081d3011c4fc8473002603a44ea8a3106b203044bb40e9808e27e423983ed07be0eac009834b06ee051c3f3839b0222260a023c04f008e26d408581171326068c4ef404780260d2c22d89af0b1e1644249845708e611f40238061848e1612023c013009e011c5c08608808f008408a89da802b247c50d847908b6004c25a8377028e013c023847300c200544f989970cda19ac33a8ba901d2256c5348933069e165426540e989e2) (ReplayFast.packedGroup 6 0x14f4130826505de075c0e9830b0a2634043ee446f8a222a0a1b7c37b183d05a602c806118660d4c335809906e605a41b686570162296408a8c33081e011428885af17110db60a6806086a7054c030420b854a2502030c0610fe905ee15284e109fa067a030c05900c213a42e081a105020a840bd820b0f9e16dc143890a84171df40b4865711aa0ac4212813d0b6e17ec5b088470bde18bc62e82d50e4e1bc412484750df105ee46a85b709ca05ec4854061841601840ab428789f60db462983d90b96157c2ac842b0a9632ea030c8d50b6e01841de87f880c323542db890b00b2082c46a85b706a60dbc0b4866b059a315c23a817b050e158c25880611a0a1c6a030c5ef0c62018416a436f91aa16dc105805906de055a009c01303a10e76273843686df067c1a9c90b1816027429184f709e614f422b420b80b2311426c84cf11aa16dc1b7820b121610dc2e5420b8c7a106c0c981690cae198c423877d041610940e0808511fd082e633863312d614b462284cf09b210dc23a84f70b52107c09e81c10bf601fc042861d02c6229445d80d9041506961fd82db087a06941a9436f80b216043fc434386de0e742378d15068510ae21b8afc8407184414182af0302080c669408d811a0042143c28705061bc2001c0d301e617a400142cd87fe0fec38a405980b21fda144c79b03c21f3a0b6c4990ae105a6312867480b301640aa8169051201620b4c66d0f9e077c3d64059921219b40b682cd0c3e07642d987f9038a099412d84fb0b9601640b442cd8fea16cc0b682990cda076412d8ca70ff105b631181570cda05b43e781e10b72214a0b6c645023e188c0c182a3085619cc2da890f0b1a0b340b646738b7210ae21586458ce619b2311c66d0ce619dc1de86450c4519de32288de8ceb20340ef882c8ce71f3c0ef85b9112119be146812c88c70df4231416d82da09fa336c1390fed0fc60bd84b104b22db209cc3f102aa04e2328c09515bd04e61f8813905130dcc32888d482730fc446a866d0ca2053401586570cc619bc3f4828901062fcc3308c8f0bda17bc1bd806516c218c43be88e905aa04e4259824701da0cfc650809b023119be32b83770cc2020c3f4466d87e2054c36343f187e21fd2311c5b5121d158e157862287e316e41f88563121216cc304890a80b301ec4a6855f00b118fe212877c8ac718fc46f442b8ac6237a1f8c42b0f9e1fbc12d814b0b660fc433688850efa211c24f83388cdb054436343f18532138c0f58621194e0b6447888930f1209b41bf83f10359195e32b877c8c772e8424fcbc718b910ae46a825b02960544215866d112223f439288530c762e6c24f466d8cd61df432b863d07da1984373442b853207ac653866d112223f43928787121e10ac64b466d8cda16cc47f466d86fa16cc3c487271126020c05486608cd719ac04280830db119ae42080810e29068e21281a30671199e15982b10f1119961c28bfa8cc70ac415787548c4307ac31045f9853217e2201c4030a62334224fc1dd0302127a330cb5b0c05195e05488848ca70cdc24b89fa8ca316d44854623855a21822b1c5630c4519161de8622837b077c1578181037a254a31fc5b911a918f61be88f28c7726ec64b88408a4f13b4293463783d606e22b1c2cd09f6079c5bd81830b9612642b18ae08c4f0df421e462583c221ba311c5b30b722382310c4e30b89187e3d681dd0f35186e3a381dd0ea918560f58cca8c130b1427d81e90b9601ec665855f0a53099457044a3896214520b6c183059a13ec0f385cb16f605b42948499187e128a2fcc1eb1985152612d8ca6890710cc13082671732318424144bd88660e34209858b0b362e242a4826104ce120c25e8b988be311c417742c984a6158c03d82c90b9613dc27985f90be2115a2fcc4b10b0517c6265805d17e915f6657857d096218e422b44758ac631241f181f9174601ec27b84f30a9632ec22b41f983f231da0f9cc930c82150412c854b0aca15fa0a3c259028e07cc2a384750afe328421b834f09e6131c3e345d18aca156c22b45bf89e60db22d6c6330aca32522d5c4f7046111a612d89a8854f07842324245854e106c12281630066026c17b846d08d1168e1998b4a8b2b3454183456d8a6613e22b5c02f16cd154e1828307089a0014179452b860a309c295452f8816110c1f1853f088e34ac60c83ae8a5713dc0f142e384de099c1714527898a14521a1c34301cd149614b8aa88a43239448044fd8306079c5b844f1902216dc40144ef880e19e20c4c18900f913ae13185990a5511be1ce83eb171d1196141846485970b2c23744d78b0614242d444b78a3a12dc28f44cd83ee313a265c55d03f208fa1c7c44302262d5a1abc4130a7e111c26c84cf0b3e15ec13184ab071e115a0a2c07906ae0512251c1e716f111a61538d0e876b034c11480f286e332bc2bf40b386e214fc059439f849e128a1cec4110769004e0098ac2815f102c057435b84a60e7a134c413073908ee1ad823a804f11a401341c384d2070a263c4d713c912d61958be4825f0a4409741db8c6a076a256c2c70a5d128e1638a8089430a0c310449f852618520ffc25903fd12761298cc4890710cc1a085ac88ef07e4295446f8b163332232c2b1199e270a105c24903de082a231c08307d911860ef83ec819f1094067445d851a)))) (q (q (q (ReplayFast.packedGroup 6 0x1c0a2abc299190d086615085410c82093c0f88218884f180434f8426843717bc346821a8a9b13645c444f78a6616a427b84568a77270c40d4525988a106c65e846b02d218ca27fc19f02de16fc29d83d909ee170a11ec80d12ca1b9a02ec583047e08f4255805c86bf0d7c1d24435882610d425e44ef89de20c42dc885489df16dc2d9882e87270e4c63b44cd810a1b3a185c30b0b6e16e43c544958e0e16cc384448f819e1b72245c60312ca215210dc2951a1a180c06c807f0436331c0d64473823617d462c441d86f223aa208c2bd0b12338a1feccf719b233e21e1c0850d510ece2118780875b125402e4257853615043208c630372095c135821885231084148416988a205a2170c3270b450b06160852481f70a0c07d42ad85620ab20bdcc6302f50a26016828883f315740fc4285858e0b8213ec47104f9076e14281da864b117c1d9429187f20c920cdc29103350dc61ff843c86c7153437643018b7e0a84180853b07b6167426c854b06822dda1afc5b709dd03f607e8230868b25944144301854214ec2cf42d986be236207ec5ab09e603f213ac803010a21a2138cd1110e50836649854508ad06361a2818c83cb33c407d881283531864096403b864200ea0d3cba5034e06a20e1c41105da0eb20c3c179185e123c28b416b810619ba0a2c1c30532083416c40a5814a02842e440f78786046201bc107021600dc07b4017802e09d42628c6a82530c0424583ca82070f645df40d784e6035c56d410180a2015461640cd86fa2282044c101099900b6044829903ca022414c861d005a187c16c826d18c63322016c61d01120a6430f82d904d609b401684b1095603340ff837109a6308c65881ac819b040c3908089029600b4259816509fe0dfc0c38556805b022414c861d0c3e0b64155827104de09b41358103029605942c18cd70aca308c28f8517035a01fc0a2802d0c4203340ff816a819b160c66b851709da147c1bb8551087610745f483c10676019409484230b66169c34e85e3019a17141adc0a9111104a633380cd0bbe17845b085ef06b6180c486402d811210ec30e82990206187c0a585830b0a335c61184730162147c28b82d904da06b40a2807f09da00b42a882ab04e209bc0b283870902022c1b180f70782190c1c683ad185a0364088841f0252340c1fe41298366198c33385b30b4e1a6c2f781290e39199e3c080a91115198e6808a428c87160c66b851f06ee1c8427fc5c5034616ba0b5c6430a2e06b40d484ff005a113c0b54645996606b2321c4d319ae32bc2bd46258c221612311ca55152e030c592461f84b60222151c2a3165918760f580888c230cdc308833c86e317441b8461180523462087c3010b06043c19d45c58e7616c62d987388b5f1ecc2d987b08adf1d642d9875685731dd42d9877282132f84084428f90fa16cc43d420b911a16cc44741b38fc6061e2d987e08207054404440fb851e0a3438340898876022461b8157011213a410581b30846064c1ee83db18c605ec27384e1186e03ec08185510ba20ae40c384c309da169c34d85ef1196226422e8702811302241e4c43b049506ce044820b0fa9024646785b311a1022621d8433175615840ea826d01222eac105843b074a055c2198c53175602c40af80890365082e21d83c9186e055c1e484e7033e14cc2a7819307b614b4631820b186e16dc08188ad06cb1c7c48383651185153e2d585bf08ad135e158854e87931ff42dc83c8812302440ab40fd995e03f2048c0911396044c26b43c9846213cc0ea82ab0ac22eac2d5856f0866314c1e48c9308ae12c42a2857a87931dfc45588c1079222222a7c1df14160ce21e4c1df06720a0c66742cf86fe231a165c8b511620b6c457415f85961da2020c33700520cf2009c1e703060a7402081a9059e145c04a815f00250e6e28e851b095630fa159c49709160cf207ec5610af612cc07e42ad85660ab43b14375855a0abc42f435b8d6e0ce437542fb86fa1c4207ec38d086615841ba80fd05f50c0e1ff83f90e090b2e054886a81fb0f1407e8be285472b1c1cd8b2083930c2467281188287232437f8aad112d04d60c182ca81c7153c2bd40d5913e1c3c06d88ee811b061c0d640898ac20c0c2598089021a160a044c1490ac210cc2c682a3023e158c1e48c5b011a0e4c1ca8089026a038c0088adb00fa050c05885b104fe07241ad80d481cb2f545cb835a811b0a8c07280df0119158e1ed8afa8abf01f462d83450ba10ae615e82b88aaf0dfc47644fd86fe0df447344ef86fa23da237c393079110e61bf88c481ef03f407b408d826a0226044808c86db0fe41b643a586fa232a1b7c3f907f61de21b6c3fb11f50d4e1c684110c850c2e3b685b30ed503de07b8010851301640cf806103d6138414d8c63199609b45b8423b829601820e7c23b087105a621b84f7039d01b654b8b2501722aea030c05900c201b420784df0b360e0c61984e5191a14cc1d28d25005e0bd42e284b30a2a13e40f6406d80b20184619828906da05a402c806118660d4c04c88d50cce23cc61988470e36155c123830b06de12cc6508cb70b0614f432982f7161601b424b833c86df103c620852f06de13142cd853d05de08421b7c8e911520dbc482430b97e617cc2f18c330cd6103c1bb8385008a13bc068809f0cae11bc2cd8b89088e) (ReplayFast.packedGroup 6 0x36c0188400845b0e24116452f89b62f2a266c421087a19745b089c3116512be1d485de86c70fec67b836319f1043e257810e871f0fe430e42718d0209c2158cc8d0a5d04d6205838e81eb0ac407a402d876e00b2090c12102690e4e2ad839282d311340b4409183fa02420c2c08b03090a961528cc8832f0ffc1fd86d4832b133437a4047808e065c0ca865a808f2c240238b288a432c4c5a0868315dd043e2b2810e8a37044c0b142bf84c232fa07ac2bf057621ca070c0f501c113de2db88fa883b10ec20e8520868b0d1446544f386fa2112278c6590cdd132621088d4893f179c261448f98ce055a12bc6410a8216142878256827b123c390413b893e2e7a00dc68b0d262d842e9813b16c2006c09e44ad86fa1dda247c15111b5122e1a8884485430a8469c43f18a7620b21e1c1e10f2d0ece1e186af0e890e7e21283b2873b14442ce428581060e720f8c4f903e2093c14284ad09b6179c194437986fe0b321a9c6b718b21d2a185c4210c7d0b6640c8b94859b189c1b8413989f204e213ac2850a8a14dc1cf85e709b613e4194421b86322d2a10cc7630b661d82048c289005a024403d817700b205445c682cd0cd6086468d821b174217ec5b085ef0cba09d462e861d106e150468f42758db2033c38a421b8e8e1acc30d8619098a190210ccb8d04aa0a5c653863d03b20fb439b402d812208640bb807b043607cc0b2815104ea00b42128ba10bf617bc16c85b310910b661a8848b091d09d6067821b805a05940f981510b621adc3c5874b03ba132210cc219084a024403d8177005a059410d81f302a233dc12685b30e2e2e845e38160849b1c64212863b1089086e01682bb084a05445c6821b0b6602a409e85fb0bde13c210dc66704aa054401683530436109415d813d0bf617bc62e879e843700b45c682bb084a2e8405485fb0bfe2d842f786170cba086c2d984f084372e3439086dd0c3a07745c2870f09da12cc1c0821b135108f60ee86788437335428a4219812205dc3bb816518f2171209cc51b0a3a04ae25584da81230184095807b02ee024410681f3061600b406784ee812308340f980910b7216dc4814091841a07cc048412b80c204ac2db85b918f20834486412b98f2083416c407b8f4209640bb812b052e01ec09c8c630bf207ac31b802d05120544135826d0556346c0ff824d043216cc3ac88650dd6270c077821a84331d5c44a886309ee223209cc1390b66222a0dcc5b30dd504e609c88890372054421286410a82336463c81f30432131468f8275057e0ffc212887504ee0dc432f85ef18ba08f40778800837305443748c6703e6086437583f10dce1b7c15f84f682731d5c39e875918ce19042a08cd918f2108c35584c50ea61d3c04381a51a3e1d3203dc12b058a18dc09582c5037207640a8816502ee0de43a8807b0dc604e442f89c30bf617bc4dd8808897f0adc077827687e31ba466c86e486f3315c444412b825616e4435420d84b216ac2eb823109e6083213ac811111e220c43e8087034b0de40d2412b82ee10ec0ab8c671111006e021801b025508f611e8880849b0ffc1fc86e482ef05dc12682750296215a13ac14b07e221cc13a85b318c621c213ac25907e221cc25f8869100609d40a486e10b66259443885f30a8219042d08629098a21b46508bd710cd12fe0a583f1097e21ca313c65918b912fe63c85b310e105de0bb824d02961ed224ac08301022052160c7bf0b661ef20bbc3f102ed066e25f82c082ef052c12681770336318c16c419b85b220a4320818103ba066a0bbc14b04b2052424a854118f216843208ca10e021c1463186ff02ee342c36880990d9a0b6c0428a7d0a222a22264c4c90c31187e0ee86188c3b0dfc21e419b898a066a0c2c18517ed13c64248c5d0e39105e316843c849b105c126828918c613c42db861e89e30ffc21084e9026216dc453837d1a4e2fca20bc24d082e216c0a484f118ae16dc37544f185a207cc03084210a8209641688c5718f232842d0864110ea13142db84f1110621f444780810349105e12684170b6e187430fc61f0b021bba30fc1490de5187612684170b6e0b4430e8061115a0e4440b842107fe31742f788a10cbe189a30ecbab1159105e1688259029215042db8a3f0b42190420b84c50c7207cc03084210c3e1c8c38c861d19420df404281a50e1d18e60a48a3f082e190426285a10b6e150412c81df05a207cc03084210c32187430fcc7101391876422885119420df41a881a5107518660c0819a849b09342fa46038aba18e22fac5b90f7909361f887fc83ff09642a381ff049a15fc2c281f5095615c22efc253023104160048005020917265598a548b8700cc17945a996ba2c122aac49108ad13de077855519350e4620b84df0b3614cc2e0826109ca16fc21b8ca308ad07de27b830881c307dc070839087ab133c26c854b0ba20e4a101c5ef1a3a049c1ea82028a63311c5c243018b560c0226ec3cb0ac603c45c44435871a10d21d7c40b075d109e21389c2858712c426e851e845b14c40c8416f8aaa08b20a2c183058607ac14c816f09c2067c1f0814516e1086e10d85fa8b47101c68244f789262e5c0e8401b81a6006a1ecc56103c50eb66318218873b020440e416198b2210a098c5bf0326067c273839d07b213da03dc07b02620eb40b04345868a)) (q (ReplayFast.packedGroup 6 0x56605185b30fe1028e04e87f2810f0ddc50e836e806300c4144809d010e16dc0b5819f09c2064c2968c4508261b2c1e78906810f00c4144808702d6067c27081930a5a311420988d3079e1c0a018c09d0062028c2db87b281db092427540a788420b32051c08710d600c6018809d010e029c27781a1082a028c2db836d09e605240d1874a814f00c404e80a30b6e05ac0d0896b188a18cc29e84cf0956029c0a48780814f0a2c06784d704920fb445e40a38062021c0b581a1029206f2034c29100c100c601885b7010e20a40438069006216dc3814069830207741458031057a16dc2c483ff18b2020430f84730be613140f7861303320814043816b088e234c45983cf00d100c604e8031109501a612080608063027436581b7013205ac2c9809d010e09c41ff8c590c3e17bc2628631088e00c4157825d048e07b407640318102060414583ff18b217cc309819902b2178c04e88d10b7a23741be86a10d4a070406885dd0146029c034815b05b60e2c01841b7836e027436541b7813a021c138816b036e0f342968c8d0f02021c04e88d906ca241c12083cf047506de1e685330b8209942728c8d09be109419c82770bf62d8427685ef0cba135462e84570e4612ac1c7851507021c3a0b5c09d010e0f22097c1eb02d209b41524087810e1eaa076c1dd0302020453d892d025d021e0b5829b03fa021c0f582a504da332a043c15101da0ff404e814b010e06dc1d986a70cde17b4395828d0236060439d872f0b1230820dbc08702d63364076809d067217ec2f781b908ba06da0dcc1b9019e1ae20dcc11d049a1b5420886f4836f317412f408782d6052c07683fd19b2027466d824103b2346c18183fd013a021c0db837d06e906de19c8b610cba17f42e7824d0daa1c4c38a8277071e0e241ba85a50e160eec1bb84b31a3e0be43084087867217ec2f78285010d05ae04e85af0296027407681510b8a0ce42fd85ef02d616cc364845d0fd505ae19c85fb0bde33dc04e840102d61fb20b9c3390bf617bc68b824c81db05440a58b8d013a03b402c828902e615bc0dc82b9111505ce120809d02e6167429d811d05760ce40f785fb036e16cc20886da836f1ca42d886dc82e70a341ff8241013a05cc2c485b3057a082c10c874903de06da105c5b307fe0ce42fd85ef18b221220b9c28d07fe046c120809d02e61d2c1a982190f1606042f68587184105ce1ff809d067217ec2f78c590f3d03b65c6809d02e603b40dcc1b90dd103b65c6809d02e60ffc14c822d041603b41e7837f0a5a347c147429987fe2e3404e829903d605a431084e304da0a3c0d6841d00fe13c2116cb8d013a05cc2b7825b045a0ae62d9880f18ba17b45b0835b12dd08b61ff881118ba17b42f78b610cbe270c20e8865051e0d141a14173971a027420b872102e616745cf85fb16c2197420e822d0c421c342d9870e845b1a3408e8b8d013a08b42d986db0e1a077413b841108d212cc1c084ed0a76258428a422d8e521b74391870f0806077413b84b30702149a0b9cb8d0e42027415c8421013a08b42d981730e921e0c1e783790a5a347c3b9417382762e7c0b9884e845b10ac09d878b045a1e12215c851045a215220bcb8d013a10045c6809d07fe105c15cc29903d605a431084e304da06b403f866f0bda17bc5b0865f06720ae420ec4210c39105e5c684170b6610745c68848883b108409d861f098a0d0c1bc8772882f02743cf84210276187c262834306f21dd21f6c25307a3159c2c1436f89fa16cc20e434589a2258464a857c84ef0ce405482bb0a6101ce15b80ef00e507065ad866e836f060423940ed884206da039c07307a209da04ec0ed02960272076c09d01da0a6c5c6834502ca336414381310a4a0c2c2a481d9038233e418141c186160dbc335863d0cae0fb40e082b710c10dbe67c836f05f60dd425f86de86eb33e40d1436f86de0dd462e85ed16c2270c42f43759016339c400436f97422f1c142434588ea03b2181c3b3059219bc35842c98bde197c256843c850b0a342e6813b04bf2ab441f416985321852076c2c9013a05a416280ed09f607a4294854881db027412d8735013a155c0b2805901da097c3c687a3138617ec2f78c5d0d75097e0b2830b174217ec15d811d0aae1e5c09d86c90b0e334c0f786bc81db054404ec42b013a03b42c083d5026202cc1c883a50606132421e865f0bde0d120dec7691052033c46540ed813a10ac1ea80b308ea0e441d2806119fe13343b4409d88560f54030839108ea04c41438285181602742c0855109da03b41ba885f101221fc371824917f903b621080ed103e22e437b837d059903b60ef824909d6128431880ed0bde097c04f81bd107a2fcc36b428588560f54030847502620a1c142875110be0a9c404428588560f54030839108ea02cc098836e832b0a140ca436f83be0dbc3af881f019e22e21b7c42104921194275836f0eee18d41be8416885710ac3e6454d916616e446044eb850632a226ec3a5085716e43f843938692127c21541c396322c4c1908a488273070c3448535027109ae41085b3104508c60ea826b072609842b0823109ba158c2a64087955a19bc426808711f10f562d581d504d609841c983d519be153a1f1c3e309d516c62c38cd28b3b1adc2d986b48a771bf42d986fa88031b2c2d986c88063) (ReplayFast.packedGroup 6 0x6dc23280a9036601820dbc77118721d0a0d9c347046106be29e8c08834b0bcc53f82f08347038c0e6418f858613e41cd411b82360a0c040820282d7079c5c8416999ea05a40b58a5282a3063c0a841a1831e0214040870a833f0e1425983370b062f8463a419b89660e1424984910c2209ea0ccc37b010a2a5a051c085014602043804191959a06445684197906a2a62027cb27009e2c8a0c8c3131595021604180850d71061620288e2830300a433e417b96622cd418e8b3682ef102c5fd890c82e70f94221416b862e295a0b4c3230435058e172810704d1058601784a882b32934591831b164d05461a880810e3105260588184828f00d40ab414599ae11bc61f413d83ea09645d6413b866600a417a4131893606ba097c38d081e162c21682e3097a10d41fa84b909060d0429c81e309261952007c00f0f5d048600785ba823f02545e7411d89f2179c0e9410f8b1e164422b40ef81de040e35c80850d8503be04080830f29038e1308984819f137c1e681030ad62f2a066c1170b09029e2e480a7169e0c7c5a040a78646342204ec00f0fbd024608689a8810f12cc071407b938e115a039c5b50fe501a62ae8476806b054c018c00f0fdd00b644480a90efd003e016806900e6021c63c85a1001e00c401a809100f616dc2a0864104b207cc2628ca100c2108404e810f108a21440d2883a813b01a4048807b0b6e01cc0438c790a82096465084fd005a07cc03080a70e3d02460a4803080f701cc043800f006200d40348c790b4200b42a08641098a01ec0878827106220ac12c842319420694412407b80e6021c32084c50a8201a463c85a1005a01ec38087090e0a021421182591942069437f407b80e6021c2a08c7900d200b412c81f31942317c21c82cc806b067c270812103ce083a018c06900e6021c63c8035005a02742db877b18c6319c0f9837d0e9601ec35b400f80e6021c2d08c7900d200d400781770122108406685b70ef61e146318c6706fa00c4166874a819b021c0488421001e05dc0398c79006a00b43b38c6318ce0df43a082cd0d59021e034808680e701cc034c0cd18ae003c01a80690eb5033606680350b7201a439c40cd80d2027601a802d0ed101ee0538060806b04dc016843b00f6123c01a8087805a003c45685b7113101ee01a8073805a0f2201ac02d010e315c01a85cb06921564039837700f6136c26e407b98a60f942e5855909f6128c1c94073806a172c2a88c43005a021c106806118ae00b4039854c806b00b403d8035013a16e41d2409d810e315c3f8407b810e04dc016843b192200d41bf800f00f60ce42ff86170c0217ec05482bb010e315c08e8137016202742dc884911d62174460896703b5027612c8c57005a20a416788d703ba0604149885d0b0e06ec2e388b304462ad201ac00f00f6021c0a38c57006a118403f81a307ee0a7c3904035810e051c62b8034810f003c043828701660e4403d80cd03460fec1fc88a2810f003c2fa802d001e226201ac02d11b6068a016c02d010e052c01a800f0eb500d60168035010f095412b4035805a04bc0a8800f005a0a6c0e2807b171a205c19c85fb0bde033c62e86ec805b003c08f8035013a05dc2e281510262027401680ef0dba16cc36d402d823e0a5c0078255172604c403d813b02b204ec0f585f9023e003c14b8255172600b404e808706de11a468f853718e504ee08f800f052e09545c9807b06722d8432e809105a200b404e81ff027a107431081b281df003c08f829704aa2e4c03d833916c2197404882d1005a02740ff813d083a04c42fe85cf02d611a42a8813b04d603bc4cc88510b66213a09dc11f013a003c14b8255172601ec19c8b610cba0244168802d03fe04f420e813102d6347c2a284b308d2330c1f681d908c605141c0813a828b0ce42fd85ef02e616cc0b0413b8b22258428a83f3033504c6007811f052e09545c9807b0122027409d81510801047e04e800f058102760a88069013a2e34007811f0602168427f82a1012201ec3cb8cf9061604c435882c918b104c609d82fb06e9047e04e8069001e047c0a281310e7d051608f809d001e058c03d81450f1d058e04e8b8d001e03340acc33916c2197421281a306e20d8c0cb411f813a2e3400780cd00d20a1c03d875b03ba02a40678d070dd90276162816502d2027401a8797001e01ec02c80690e6a04ec362409d858a05a40078817001e01a43ad800f0c1201ec0b2805902761bba034c00f077a05da018c3f90dd6068c35b400f806205640bd809d0332003c0348828821f028c2db848a8147293c41340698b6e212a007c09d006205640cc80a302f6052462284c512d614cc29681a1082a0914319841b023e162c21d835f073e058c0c885b711ee241c03481a5001e043c4764191813a05640cc80a3006205ec0a481a106be058c1cf8c45098a25ac299852d082a0914319841b023e162c21d87cb11a601a40d2800f021e1f220b1c96b0a5a068420a807f010a01a427b88cc821f043c0db406982c6146c06c85ad00d1028e0cc80a30b6e1afc0518423013a06640c8835f0599064601881590332137c1e68c8d09ca14b429984f9069a115c255851506ee02740c885b708460b3435f419183221b2a0bac25302e9064616683d70322241a0dbc397039d06660188159053607120b5c8391075))) (q (q (ReplayFast.packedGroup 6 0x8040bf84b517c60ee4285809516e203bc01d409181f2199402fc0f907b210cc2b083db0ac60f1402f809117c503e65d58165028d03b62ad846e81b71cd405487aa81ab04cc04c40cf82a22112059c8f70b6a000447a40a7814e0cfc00c409d84ea093c00a8ba700d207c202ec33d02d20062027c4cb0239011e6818018806f138c1c18d24803300dc00c88c6806f055404e4019806e006404e8047029a03b2023c047006f00dc3f1404786e6027201bc0010b6a1f8200cc153013900561ed8c06801710b41e940018062103c00a8001095615dc2bc8c090b3e14342a583e30885000600a80cf000200c46198c4102a6045c08980990016058c01b80190286340c5cb803b02ae040c06d8494807728f454c8a8b0076070a00cc0310002033c0058163006e00641ec8c3302a6026400a8113022e31040978a67147a2a7454c8a8b01aa00ec2d28a75153e12642ba855b0a963022005c05d0062310400a825b00c205340008153001602cc07c400b80ba00c4207801504b6033c61981530132011c08981170002053400582b10a7e25042238357076209841328511184e2da40ac800519c205f43d2400b881e162c01b80a71a0610fc182845308a2002a023c267100e2e2201bc2ef19e606ba00ac0cf00020174018814d1866310400c815502a600542588c170132013c1d1850d0a2605041778187006e1e94058809916422a1c02385e51651013e067805d0062054c6198099002a12ac25881550002103c0a6801908860ac41f282ef009e152c28785330b3e09841328ae101621e940db811115060a8c0ab404f881e013a067c001006232341c180cf12b1013e6048b890a6609945be4037806230cc28981410f4a2a0a00ac05d0062054c0aa8001029a30cc6208019196e16142c1853d002a0e0c04c82ef022a013c34c810b1a0603e403085d1099e06340b38036809f017401885830b0a14f408a8001196e00541c182ef087e054c619809906ee15445f08155029a310400c811b00c2309c0b6812102320194096851101f2013c5ba81d0825b00c42078c331712145c14081d9025a05bc0cb8157032a0adc0da416f8766065a096c12f16b204b2090c1111a0603e208dc0010062103c62080190ba215942678b8904ca130c1f583c717ce072208ac5bf086d005601885850a7a30cc62081670002017401885850a7a32dc08d82ef0b060374613811502aa01840a9814d1866310400a8111013203e40c8817b0b52081c0cc87b8802b05a407c400180ba00c42078c3300320e14259866501ba046c28a84d9099e000465b85850b06189400a819e8003054c04c80dd029a164c08b833f00020bdc29f813480030cf41878b0b19c2125c0b78175000217642ed86a30ce204842228b530b4a2d520baca550176290a0b7ca3d152e02fc52f4157810a1c4c040883e82872b4452283211595002e183800b001a11620a0c05d0062103c00c850d0956144c5c482610a51046e00c84df0282145207cc8b70f921f8c3db816f0e65017602e84cf09b20fb4018840f00ba1434255854b180e07e202ec25300320174273818b03260f744e3845709560f4202ec18b0236006402e8b8d09ca1704131826104ca0ca40ab845680bb03e40a1853d00ba0fb20abc17503d9050e00c805d0a2a30241298ca1070d03e600c805d0a2a046c07c839d0b3609941b540f981f2103c01840f980320634228805d0a2a311422383ad1712313413284c307d6050c1c3818102ae044407c868f007d06061c38181030a055c07c85de830b339424e830c83030cec68c815704a603e40c0414380322e2402e8515188a111c1c2819a825b1b040a1812d0b4606120cdc44f05de094c2c185691a5e0264077817395222a64545814f86261f6202ec18b0236311400c84b10a2612ac22b805d03da053c2f3840f02e6130a02ec4b10956062c22b811b0032313469181e905ae09441ee857300ba09cc261418b8a6607e41ed859a829f07b4163818b09860f742cd8b890af215cc1318c6c8237046c0184141895612c400c83cd0b8214cc1328c9e8237006428b84ab0962103c6048b890a6615e42b9826304c2099422b823f00ba074c0c68140803300c40dc8505099e137c26c81b30342037461984ed029e0ac45f5819b0032046c2078443086202c40a981b6803305a420784430862045406e8c4112d600642bd8585013204bc0308567022622dc0dd80d5084e1cca0ddcac7146e0324532419b837206cc0cd85990199066e0d9840f05be33720a7c1b909be06ec0a7853f0a66066c2a541bb837213640d981a101ba0cf419f8c0501e200142998be1026a30320dccc09023625cc0d981a10a3e30cc0f641b38342103c221843101ba30cc25984ab0a0214241588beb0c6630244b980cf023615cc03080b1036e042c0d941b781320d720d9c7a5003906862818c4500620e0c61980ef0089013e3d2804e825f0684369411b8a7a15b2076c6c1016623ac3b7802b0fae0b7445b8c970bda17bc43b8b610c62077c5cf80ed00b2083444e40b38d8231041aa82dd116e0534059837310ce21643a6811b03c230cc402411b86aa219c07684650c6201842f7812f155a21e2059c14d18820d5416e88b707aa02cc030811b112e1d9467388d28237310444e81df05ba22dc12484eb0c6217bc556862f16c20ad40a683550236) (ReplayFast.packedGroup 6 0x2a2a011cb45168601544f58acb15de27a41db8023007219240378b4108b611e40298b47077e035c036860b162501b64948819046a08cc044819d00e9014e06383b48067042c5778ab7022e2cc403c802300a600245a1806d0c922d0422d80850065031e2f580b58ce21292042c097162603fc40c406d82160562029c02302222b2c0858aef022e2cc41db80b5167a01b402980b900dd01e654580bb167e02e425a8b3d02222b2c0858aef022e2cc41db80e505b201b62538b128073024c04c8079030d00ce0b5816280170fac0b58c1d007100260198111018e0fbc004850f0b0a01b405780dd021605ac07682010426037c235852d02c605d40058159092e051406a83f703b20554262803501a223d404280cb0bc217bc0d4871c81a300ec0ab85970d22178c06580d1019f17dc06785b50145034638085b50e31032e032808501a2032c099809f0abe00fa063c0330216031c064c64f02b1031e004858508d602ca057c38d031d01b6019816b005211b40b78162806701b4004816b02ea02bc0b18cf3006612cc31280f70b0501b6053850f0966005c0644009822e04340c9812901ba044c1238155006a05ac0ba8c6902f6094c12c80ed096605140b1800b0552079405383df07c20d9c236800901e2115c0fd80c7097609fc0ec81ed055606c43e682d500da18c42f786c512ca1e5a0c9c117032602bc053816b02ea33ca0c9c10d0aee002a094c129195500ce0198366825b2ccc59a810f166103a60748b3f167a046c5a040e981d22d240a78b4e81d3043c0968b4a806303a40184141828200c20c8cd2d006105660ac8030806f00dc018415182a200c20c7cbf9006101b60368030813b0274018418d877200c20c5cb8b0061061e5f78030830b0ebc0184015802a00c2005c00b0061037606e803082ef05dc018418183c600c20bfc52b006105f65fd8030805700ac018417b875600c20bac959006105be342803082d710b40184169881600c20b3c431006105360a6803082c7110c0184153888200c20a1c43f006104fe2068030815f02bc0184139806225641c1852e808f0cec0234137949a04745914135982625ba074c39501d102ce25b81428123055405480ef01221c0c38f85b500021c72048c0a902aa02cc414884b0b6a0242059c3770152055403280b3080e34742f985e3002e0342054c0a906e600c2054c03102a600c41c187e506ee00c41c181550076018409a80a90dc62fcc2f68b6113860b7442f40a986ee02a40ef844b0d8904d609b886b02be232c3818b9f080e17ec11e85ef1052325c61988d681f30a7413c81ad0a2e09cc2558a1501f1045659f8a55022a2d22061c0c3164502ce05988ca81ff15a407f856281932c84592812f1499031e05c8a1c8187293408a8b2081832c9c590814f164501ee61f807a81730e14018409180021e72036c7a90fd60dcc2da87ec808b1e7c2da879c802f055400b87cd03be1eaa00bc03106e6005c3f983c31866059200bc1550f99003e02280c1018e024400b800f16ea297a022c091008a005c00781d916ea01b2048c045002e076431180c9018e28f202bc0c314062a2c10f81151521011604880171406011408b8c7f042a12642c14045812200c400b815502a6003c028804506e6036c52f87cd03be1ea404186ba80a30e0c018404580620e0c0488017006205540a9800f03b2014402b80b901b60744093804480af00c40aa8153001e015a093c4490306068a048c09f006205540a9800f070602c41b9805100af1f3402b86cb0b6a1b2202bc0570fda016e2da87ea80af2fcc2f68b610e6a25bc3f9405198660f0c3e640178062054c00780170ca2005c0078ce100620e0c00b803102a62ba40ec8d3503b200c400b815502a62ba40078adf00b6014402e8057002a03a4030840d088610bc20f83e909d202c404f807f09da072c280848909ea349408184b119f614d40488139026a32d406c857f050215440b181270f8204fc3ea4127855a27442fd86010bde1a7c09385a70d9501460118418802f00c40aa8153001e005c08b80231a5201bc02880db06e630cc039c0730f9905962da87f082c71cc439d85b50e7101460288053155e2ad455582250f89052e55d8ab902362af2062cab71572053c55e4017829600c40a9800f002e02541c18b1a802f076406d81f7017a005c58d407380e61fc200bc383002e02640c180c502fa09845288a53029e295c283850d002632d20a5c03102a6290c0648abb0706025400cc14b156e006408a8abd0c0e2ae20a5c32f090211341848121957a048455c40c583060d840d3809504c205f2007c14d0296003c0a683bd0296000412540bf818a02fc586812682b30054074415582aa00c20a1c5850b06050c28e4157852a0a4c35c41518d0a2fea0a3c1e701c605aa0a1c5230aa9049635680830ecd048e0928123007d050601481a482770c3c17e401986420062099c37b003104be18f8018825b0c7400c41218636006208ec3190031046e18b8018822b0c5400c410f86220062067c351019d025e23e80968207079c0c740fd88ce04ea00dc409003503e60878a0e8123043c5b1405f88ce170a01dc0f902a603e41ec843300be110c28385610b0604340488019041a03f407c85610af610cc02f844303aa09bc136826118aa0f6416e858d046203b41e58c5b04fa)) (q (ReplayFast.packedGroup 6 0x14440b9801b028e183c00e86b101061dda00ec001005a02a433385b50039006e0288091076500260108c010011002e2858009802e0302001c0210016000c08b800901d2090c2c140098016000c00f802117fe00cc08b812d004612c42558111029a055401a80ef001200945ba84b1004e1eec05581ab040e14042698acf0062006a004cb750962142400481e708aa00c400d80db1575002628784b1095600241f2803a804b0a7409e8457187e0232005c01f004200bc246800b02ea2f2c28780528017007c0178021091a002c01584ab029a005401a80250952017c5d28169030a33840be853500362aec07780db187e0112017c14d000200840aa806100ba029c1838c2702fe2fac2a98c15000a15ec28a84e31876151c257803880572a5c548811d1479007e0248035009a00dc00f800b00ba00bc67d809300ee05d448e805d00560534010800100b2055400b803d1496180c01cc0390e6a1f343dd82a70f89013604a8bcf0016058402e4037809200dc045808f0006017467d804d0a1201240018053802e00f2026c05d096212ac0ba83e5029a005469a84c700f6079c6578069016205e40c2810700c6039a024c021006a1654010803500920254183404989c600845f5848d0a2900860aa8020807712ac28980530011008601d800100e5007604f815f0206079c093401b809200040aa87f10b6a1f32001c1550052045c00180fd0041000e08b8111009a000c0c6806102ea0f9400a802902160bb448e81850a6a106421482170036160c255812b0012005c00e401b822e044400a81850a6a14b40ba891d073200d40b3841f000204fc0be85730166052c0ec805500b6199c08184f903ca1b2c28a84c5068a0ab40bb84090b2e1a4c34a85d30baa2dac16a820700361d7202dc00102c9015601a81670002057c08184f90d7e145426280550bee235a02ac0810f21000e02a8003060d0136014822f09520bcc2a180cc809716d43bd4049826623da022c1e70355010e2898c7c80131424004807b03d900f609b8b24807301144144033952e2a2c0878a90806310dc0c04025807a0bbc11782f1089a009402e402382ea00dc1f2818b003f00d4694400b822a002c528810f14a5003e0aa80608017045408e812f1679002622b84f9093d000e00580090006042c007819101fa00a408b8111029a010c562802308322f645b3821d15ba2c645578af901a6007c103815d0c0a0294396400b8216000c007800b0012042c08b80e505b22c42011c10b0006003c005c33102b10026001800f0216045c088800900162cca007c02900aa0c9c037400b805205ac1db800b00de040402a80fd16ce2bc45668b4b04122d32005c32705c22bc41158acc8013000c014810b022e0edc17c804d090e064407e800b15e6008c198813b001218ac0078af480470be40c8802196ce1612005c487009a0edc00582ff044a05c2005c00302160be40c880fd090e013408b8111076e2cdc0058331027600243158b39001f19c422d84a4801703f459b81410236014459a40038216045c01180390006088401980210016053c0188225166e144c0078b1e80632bcc289800f15d5002e01081170216010c001803300b600e40188225131e26340058af08063008408b810b0086000c019805b0072276c4ec800b1665008601980030072008c085811702220edc1958335006200fc038802115e208945994021809a121c09d86470c5619c40108225173a2bca010cac915da0084069815a806700e4021802302160edc56e803306560cd458a8b1908f6012c22f813b0c5602d2019c0430006045c588810b15ba08a458e89af135a088401c802300162c540a78b190a26003c587400b82a6002a001c03902a6010c011810b022e04440a683b7000626b45628add135e034c01980e5010a2c640a78049162900ce1958335162a2c6423d804b0065000e01c810b076e000c036832b15e201342438171027501b601c810b0006263408b898f02a6010c011814d01ca0214579814f15e201262c1800b80160f02001c0390086008c08880af022e05340aa83b7009201b4072807901a6000c07985eb0c1a02145ba875f01422ad43418abc810b144c2838b7503a22a1c42f4079959201e4028851305960b4c563407995a2117c04b406d809200e4011810b022e04441db832b066a00c401f807100062b245668ad1090e04ec5e086828073042c01c80c90012145202dcb3b044a089c57b40398012010c011810b022200d40a6815502d6037401d817502c60f74064851f038e01b402d8039005a01d633385b502bd016e004803502aa319410888f700b6232a01cc0070312079c01c406d955e2a8c55d8abf157a00841a5847d0649010e08582d901ca010c196849c80a70f740b1404382162f5416c4033975e04ea001c0210005008e085811702220edc5988aef1596034c021805305b203940118b3d0066012c5a280f308fe17a4325813a8067014c1ac80328047042c02982d901ca008c196832b06b204c4004851880a7042c08b8b31008604445658aef01a60edc589804901e617ac30685210c9e2bbc1db84a71679010e5778221044a0b64589402393d60444565810b15de045c59889e9076e008c0a9832b01ca002c40c83c1162612145a340238066042c5778ab70086045c5988111006a002459f80230176) (ReplayFast.packedGroup 5 0x184b301720084000833f0ca63372000c0030002055401a8005048e094c12c800705d2002a003c007000a096400181170966000405c802116160bac22982b3010d001e00180b9000205540a88072800b000c259800102aa00d405c80211942160c5f08471016600346348041024605440b7816307ce0014343860f037e05b4334851503ce258460782a8800b000c05c8ca108e212cc006804102de058c1f2815118d2042c088806b00ca02cc0ec85830a5a2f84003801502aa00d400782f7002607b406b800902aa05340038075006a001464781250106012a002c007029a055403a800302aa03d40038409052a053400280b1096602e40108c8f13c201fc2fd807d0d1a00442cb80e1098a2eec28a401383b2001c00184b3000205340aa8035017200840f384f90a2a131441985710bce0b1c0eb809f019e004c35b85b50d59004e00985b50e3d004e38480a30269003e00180b9194211c4259800d008205bc0b1841f07ca0544634810b00ca02cc0ec852d17c2001c00a8001029a055401a82e702122cac01f800f013a079c27c8515098a0da40c4809f0012055401a800702ae00842048ca50b2e1a2c5b0801313a20fc2009c007029a05543a585b50e81003e0a481ec801b000c05c84b3194211c405981d90b0615445f08007029a055401a8021179a0c9c24b806716160c3408c815102de003406c809b075215c40b180eb09b604e40f8841f1562145403f80db055613b400482950cc22dac64785ed017e1a5c2d3873a80131b2c2da86be800f00043f840058042003a001c0030012014400984a9000e053400280ad065e221c02140138032000c01a8051029a004c0588017023e036c5214017829a000c00980b10012008424685130a0e143401a8051002e006c07181ab0222045c01380f9053a04f200bc1550f4a03bc5414013801212c4255814d0006008424685130a0e143401a80510026005c0e8801b0216045c63f82c7009d006e50180c2802f2dd400b80c2803300840018009091a144c01a805100ca030c00d8095029a2b7c05e8018802731ac04c818300260afc322401b80ca000c00485130042123402b80c28013008400180510012006c2c18585184e011c58384710be2046424082f302d20d3c1d0814d028608e46708105046e159c02880b7003a31f4288850b0c9a13040eb80db024100760238ba5148a1eec1038a468037000c000803500a2094c12c825b048e002e3e687bb0fca1f1436280fb002e0e9a004c117000601442c28009005230c2004c003004230040a6815517c2160c01a8051023e2dd4062800b0012)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok18487 : (runProg 6 (evenMask 217) (s18487,get4 s18487 0) p18487).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H1_R1.H1 := by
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
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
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
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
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
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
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
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z759 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1088 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1310 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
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
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1443 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1449 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1455 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1458 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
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
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1624 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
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
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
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
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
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
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2090 := (m.upC 40 0 [41, 44, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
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
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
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
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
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
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2522 := (m.sepC 49 (by decide))
  have Z2523 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2524 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2526 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2528 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2530 := (m.upC 49 0 [48, 57, 33] (by decide))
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
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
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
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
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
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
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
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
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
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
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
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3216 := (m.upC 62 0 [63, 58, 54] (by decide))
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
  have Z3285 := (m.lowC 63 0 [62, 61, 59, 55, 47] (by decide))
  have Z3286 := (m.lowC 63 0 [62, 61, 59, 55, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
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
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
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
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3888 := (m.bitC 63 1 (by decide))
  have Z3889 := (m.bitC 63 2 (by decide))
  have Z3892 := (m.bitC 63 5 (by decide))
  have Z4281 := (m.poolC true [19, 38] [16] 0 0 (by decide))
  have Z4282 := (m.poolC true [19, 38] [16] 1 0 (by decide))
  have Z4283 := (m.poolC true [19, 38] [32] 0 0 (by decide))
  have Z4284 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [14, 19, 38] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [19, 25, 38] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [19, 38, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 35, 38] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 43] [12] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 53] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6055 := (m.poolC false [5, 23] [60] 0 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6064 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 43] [12] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 43] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 58] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [6, 10] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 23] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [6, 27] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 39] [60] 0 1 (by decide))
  have Z6142 := (m.poolC false [6, 43] [12] 1 0 (by decide))
  have Z6143 := (m.poolC false [6, 43] [60] 0 0 (by decide))
  have Z6144 := (m.poolC false [6, 43] [60] 0 1 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6152 := (m.poolC false [6, 53] [60] 0 1 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 57] [60] 0 1 (by decide))
  have Z6164 := (m.poolC false [6, 58] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6196 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6206 := (m.poolC false [9, 43] [12] 1 0 (by decide))
  have Z6208 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6266 := (m.poolC false [10, 43] [12] 1 0 (by decide))
  have Z6268 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 43] [12] 1 0 (by decide))
  have Z6376 := (m.poolC false [17, 43] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 34] [12] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 39] [12] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 43] [12] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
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
  have Z6476 := (m.poolC false [23, 53] [60] 0 1 (by decide))
  have Z6478 := (m.poolC false [23, 54] [12] 1 0 (by decide))
  have Z6480 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [23, 57] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6506 := (m.poolC false [27, 43] [12] 1 0 (by decide))
  have Z6508 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6542 := (m.poolC false [33, 43] [12] 1 0 (by decide))
  have Z6544 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 39] [12] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 43] [12] 1 0 (by decide))
  have Z6576 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 54] [12] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [39, 43] [12] 1 0 (by decide))
  have Z6604 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6614 := (m.poolC false [39, 54] [12] 1 0 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [43, 53] [12] 1 0 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6640 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [43, 57] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [43, 58] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 43] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 43] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 43, 54] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 43, 58] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [6, 9, 43] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 10, 43] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 43] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 43] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 27, 43] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 43] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 43, 51] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 43, 53] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 43, 54] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [10, 18, 53] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [10, 18, 58] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [10, 43, 53] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [10, 43, 58] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 43, 58] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 43, 58] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 43, 57] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 43, 58] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [27, 43, 58] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 43, 58] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [43, 51, 58] [] 0 0 (by decide))
  intro h8 h20 h39 h44 h60 h64 h72 h76 h80 h84 h103 h108 h120
  have u8 := posOk (f:=f) (i:=8) ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mpr h8)
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u39 := negOk (f:=f) (i:=39) (fun eq => h39 ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u16 := (R u80 Z777 80)
  have u29 := Z1466
  have u93 := Z1467
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u56 := (R u120 Z2840 120)
  have u128 := (R u64 Z3264 64)
  have u17 := (R (R (R (R Z4281 u20 20) u39 39) u84 84) u103 103)
  have u81 := (R (R (R (R Z4282 u20 20) u39 39) u84 84) u103 103)
  have u33 := (R (R (R (R Z4283 u20 20) u39 39) u84 84) u103 103)
  have u97 := (R (R (R (R Z4284 u20 20) u39 39) u84 84) u103 103)
  have u124 := (R (R (R (R (R Z5394 u20 20) u39 39) u60 60) u84 84) u103 103)
  have good : Claims4 f s18487 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z5419,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z1310,Z6584,Z1310,Z1310⟩,(R u45 Z2334 45),Z3465⟩,⟨⟨(R u8 Z261 8),Z5553,(R u8 Z261 8),(R u8 Z261 8)⟩,⟨Z1500,Z6974,Z1500,Z1500⟩,(R u49 Z2588 49),Z3854⟩,⟨⟨Z554,Z5809,Z554,Z554⟩,⟨Z1799,(R (R Z7524 u44 44) u108 108),Z1799,Z1799⟩,(R u120 Z2867 120),Z5139⟩,⟨⟨(R u29 Z1044 29),(R (R Z6206 u44 44) u108 108),(R u29 Z1044 29),(R u29 Z1044 29)⟩,(R u120 Z2068 120),(R u124 (R Z3102 u108 108) 124),(R (R Z5291 u39 39) u103 103)⟩⟩,⟨⟨⟨(R u1 Z44 1),Z5452,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1360,(R (R Z6640 u44 44) u108 108),Z1360,Z1360⟩,(R u45 Z2383 45),Z3575⟩,⟨⟨(R u8 Z302 8),(R (R Z5617 u39 39) u103 103),(R u8 Z302 8),(R u8 Z302 8)⟩,⟨(R u93 Z1533 93),Z7022,(R u93 Z1533 93),(R u93 Z1533 93)⟩,(R (R (R Z2650 u20 20) u56 56) u60 60),Z3888⟩,⟨⟨(R u109 (R u93 Z660 93) 109),Z6008,(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨Z1834,(R (R Z7645 u44 44) u108 108),Z1834,Z1834⟩,(R u49 Z2895 49),Z5176⟩,⟨⟨Z1134,Z6408,Z1134,Z1134⟩,Z2170,(R Z3208 u128 128),(R (R Z5327 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u1 Z92 1),Z5475,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1410,Z6740,Z1410,Z1410⟩,(R u80 Z2476 80),Z3639⟩,⟨⟨(R u8 Z363 8),(R (R Z5685 u39 39) u103 103),(R u8 Z363 8),(R u8 Z363 8)⟩,⟨(R u93 Z1580 93),(R (R Z7154 u44 44) u108 108),(R u93 Z1580 93),(R u93 Z1580 93)⟩,(R u113 Z2726 113),(R (R Z5078 u20 20) u84 84)⟩,⟨⟨(R u80 Z755 80),Z6082,(R u80 Z755 80),(R u80 Z755 80)⟩,⟨(R u109 Z1905 109),(R (R Z7748 u44 44) u108 108),(R u109 Z1905 109),(R u109 Z1905 109)⟩,(R u124 Z2985 124),Z5211⟩,⟨⟨Z1180,Z6460,Z1180,Z1180⟩,Z2232,Z3318,(R (R Z5352 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u65 Z130 65),Z5526,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u93 Z1484 93),Z6895,(R u93 Z1484 93),(R u93 Z1484 93)⟩,(R u49 Z2526 49),Z3761⟩,⟨⟨(R u76 Z489 76),Z5742,(R u76 Z489 76),(R u76 Z489 76)⟩,⟨(R Z1733 u33 33),Z7327,(R Z1733 u33 33),(R Z1733 u33 33)⟩,(R u120 Z2775 120),Z5104⟩,⟨⟨Z927,Z6138,Z927,Z927⟩,Z1963,(R u124 Z3031 124),Z5256⟩,⟨⟨(R u8 Z1215 8),Z6534,(R u8 Z1215 8),(R u8 Z1215 8)⟩,(R u109 Z2317 109),Z3393,(R (R Z5380 u20 20) u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z5423 u39 39) u103 103),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1323,Z6596,Z1323,Z1323⟩,(R u45 Z2339 45),Z3498⟩,⟨⟨Z281,(R (R Z5564 u39 39) u103 103),Z281,Z281⟩,⟨(R u29 Z1504 29),Z6993,(R u29 Z1504 29),(R u29 Z1504 29)⟩,(R u113 Z2602 113),Z3868⟩,⟨⟨(R u76 Z593 76),(R (R Z5823 u39 39) u103 103),(R u76 Z593 76),(R u76 Z593 76)⟩,⟨(R (R Z1814 u97 97) u103 103),(R (R Z7547 u44 44) u108 108),(R (R Z1814 u97 97) u103 103),(R (R Z1814 u97 97) u103 103)⟩,(R u120 Z2873 120),Z5147⟩,⟨⟨(R u93 Z1082 93),Z6248,(R u93 Z1082 93),(R u93 Z1082 93)⟩,(R u45 Z2084 45),(R u45 (R u29 Z3121 29) 45),Z5302⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R Z5456 u39 39) u103 103),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1370,Z6664,Z1370,Z1370⟩,(R u45 Z2395 45),Z3594⟩,⟨⟨(R u8 Z308 8),(R (R Z5626 u39 39) u103 103),(R u8 Z308 8),(R u8 Z308 8)⟩,⟨Z1552,Z7060,Z1552,Z1552⟩,(R (R (R Z2654 u20 20) u56 56) u60 60),Z5058⟩,⟨⟨(R Z693 u16 16),Z6030,(R Z693 u16 16),(R Z693 u16 16)⟩,⟨Z1850,(R (R Z7668 u44 44) u108 108),Z1850,Z1850⟩,(R u113 Z2934 113),Z5192⟩,⟨⟨Z1143,Z6418,Z1143,Z1143⟩,Z2182,(R Z3258 u128 128),(R (R Z5331 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u1 Z102 1),(R (R Z5486 u39 39) u103 103),(R u1 Z102 1),(R u1 Z102 1)⟩,⟨Z1414,(R (R Z6811 u44 44) u108 108),Z1414,Z1414⟩,(R u49 Z2492 49),Z3645⟩,⟨⟨(R u8 Z372 8),Z5710,(R u8 Z372 8),(R u8 Z372 8)⟩,⟨(R u93 Z1592 93),(R (R Z7241 u44 44) u108 108),(R u93 Z1592 93),(R u93 Z1592 93)⟩,Z2754,(R (R Z5086 u20 20) u84 84)⟩,⟨⟨(R u80 (R u76 Z804 76) 80),Z6096,(R u80 (R u76 Z804 76) 80),(R u80 (R u76 Z804 76) 80)⟩,⟨Z1924,(R (R Z7769 u44 44) u108 108),Z1924,Z1924⟩,Z2989,Z5220⟩,⟨⟨Z1193,(R (R Z6468 u44 44) u108 108),Z1193,Z1193⟩,(R Z2238 u108 108),Z3325,(R (R Z5363 u20 20) u84 84)⟩⟩,⟨⟨⟨(R (R Z165 u12 12) u20 20),Z5533,(R (R Z165 u12 12) u20 20),(R (R Z165 u12 12) u20 20)⟩,⟨(R u93 Z1488 93),Z6946,(R u93 Z1488 93),(R u93 Z1488 93)⟩,(R u113 Z2552 113),Z3767⟩,⟨⟨(R u76 Z501 76),(R (R Z5762 u39 39) u103 103),(R u76 Z501 76),(R u76 Z501 76)⟩,⟨Z1750,Z7335,Z1750,Z1750⟩,Z2780,Z5113⟩,⟨⟨(R (R Z932 u81 81) u84 84),(R (R Z6144 u44 44) u108 108),(R (R Z932 u81 81) u84 84),(R (R Z932 u81 81) u84 84)⟩,Z1969,(R u124 Z3035 124),(R (R Z5260 u39 39) u103 103)⟩,⟨⟨(R u120 Z1236 120),(R (R Z6542 u44 44) u108 108),(R u120 Z1236 120),(R u120 Z1236 120)⟩,(R u109 Z2321 109),Z3427,(R (R Z5384 u20 20) u84 84)⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u81 81) u97 97),Z5430,(R (R (R u65 Z34 65) u81 81) u97 97),(R (R (R u65 Z34 65) u81 81) u97 97)⟩,⟨Z1347,Z6608,Z1347,Z1347⟩,(R u109 Z2360 109),Z3528⟩,⟨⟨Z293,Z5572,Z293,Z293⟩,⟨(R u29 Z1508 29),(R (R Z7002 u44 44) u108 108),(R u29 Z1508 29),(R u29 Z1508 29)⟩,(R u113 Z2612 113),Z3877⟩,⟨⟨(R u80 (R u76 Z602 76) 80),Z5956,(R u80 (R u76 Z602 76) 80),(R u80 (R u76 Z602 76) 80)⟩,⟨Z1819,(R (R Z7581 u44 44) u108 108),Z1819,Z1819⟩,(R u120 Z2882 120),(R (R Z5157 u39 39) u103 103)⟩,⟨⟨Z1107,Z6272,Z1107,Z1107⟩,(R u109 Z2116 109),(R u109 (R u93 Z3151 93) 109),(R (R Z5316 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u65 Z69 65),Z5463,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1395,Z6692,Z1395,Z1395⟩,(R u109 Z2412 109),Z3615⟩,⟨⟨(R (R Z350 u72 72) u103 103),Z5654,(R (R Z350 u72 72) u103 103),(R (R Z350 u72 72) u103 103)⟩,⟨(R u29 Z1556 29),Z7110,(R u29 Z1556 29),(R u29 Z1556 29)⟩,(R u124 (R u120 Z2665 120) 124),(R (R Z5065 u39 39) u103 103)⟩,⟨⟨(R u80 Z708 80),Z6060,(R u80 Z708 80),(R u80 Z708 80)⟩,⟨Z1857,(R (R Z7690 u44 44) u108 108),Z1857,Z1857⟩,Z2965,(R (R Z5197 u20 20) u84 84)⟩,⟨⟨Z1148,Z6428,Z1148,Z1148⟩,(R Z2186 u108 108),Z3263,(R (R Z5338 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u65 Z116 65),Z5493,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u124 Z1446 124),(R (R Z6841 u44 44) u108 108),(R u124 Z1446 124),(R u124 Z1446 124)⟩,(R u113 Z2511 113),Z3675⟩,⟨⟨(R (R u8 Z379 8) u16 16),Z5724,(R (R u8 Z379 8) u16 16),(R (R u8 Z379 8) u16 16)⟩,⟨Z1606,(R (R Z7272 u44 44) u108 108),Z1606,Z1606⟩,(R u120 Z2763 120),Z5091⟩,⟨⟨(R u80 (R u76 Z815 76) 80),Z6120,(R u80 (R u76 Z815 76) 80),(R u80 (R u76 Z815 76) 80)⟩,⟨Z1943,(R (R Z7798 u44 44) u108 108),Z1943,Z1943⟩,Z2999,(R (R Z5227 u39 39) u103 103)⟩,⟨⟨Z1197,Z6478,Z1197,Z1197⟩,(R u45 Z2298 45),Z3335,(R (R Z5368 u20 20) u84 84)⟩⟩,⟨⟨⟨Z194,Z5540,Z194,Z194⟩,⟨(R u93 Z1492 93),Z6961,(R u93 Z1492 93),(R u93 Z1492 93)⟩,(R u113 Z2556 113),Z3799⟩,⟨⟨(R Z533 u12 12),Z5778,(R Z533 u12 12),(R Z533 u12 12)⟩,⟨(R Z1760 u97 97),(R (R Z7363 u44 44) u108 108),(R Z1760 u97 97),(R Z1760 u97 97)⟩,(R (R Z2810 u39 39) u56 56),Z5121⟩,⟨⟨(R (R Z960 u17 17) u20 20),Z6152,(R (R Z960 u17 17) u20 20),(R (R Z960 u17 17) u20 20)⟩,Z1974,Z3051,Z5270⟩,⟨⟨(R u93 Z1281 93),Z6556,(R u93 Z1281 93),(R u93 Z1281 93)⟩,(R u109 Z2325 109),Z3454,(R (R (R (R Z5395 u20 20) u39 39) u84 84) u103 103)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z5441,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1355,Z6620,Z1355,Z1355⟩,(R u109 Z2364 109),Z3542⟩,⟨⟨(R Z297 u72 72),(R (R Z5600 u39 39) u103 103),(R Z297 u72 72),(R Z297 u72 72)⟩,⟨(R u93 Z1528 93),(R (R Z7016 u44 44) u108 108),(R u93 Z1528 93),(R u93 Z1528 93)⟩,(R u113 Z2616 113),Z3881⟩,⟨⟨(R (R u76 Z615 76) u108 108),Z5992,(R (R u76 Z615 76) u108 108),(R (R u76 Z615 76) u108 108)⟩,⟨Z1825,(R (R Z7612 u44 44) u108 108),Z1825,Z1825⟩,(R u120 Z2889 120),Z5164⟩,⟨⟨Z1116,Z6366,Z1116,Z1116⟩,Z2136,Z3202,(R (R Z5320 u20 20) u84 84)⟩⟩,⟨⟨⟨Z88,Z5471,Z88,Z88⟩,⟨Z1406,Z6719,Z1406,Z1406⟩,(R Z2433 u103 103),Z3620⟩,⟨⟨(R u8 Z356 8),(R (R Z5672 u39 39) u103 103),(R u8 Z356 8),(R u8 Z356 8)⟩,⟨(R u29 Z1566 29),(R (R Z7138 u44 44) u108 108),(R u29 Z1566 29),(R u29 Z1566 29)⟩,(R u113 Z2713 113),(R (R Z5073 u20 20) u84 84)⟩,⟨⟨(R Z745 u16 16),Z6072,(R Z745 u16 16),(R Z745 u16 16)⟩,⟨Z1867,(R (R Z7713 u44 44) u108 108),Z1867,Z1867⟩,Z2978,(R (R Z5206 u20 20) u84 84)⟩,⟨⟨Z1167,Z6444,Z1167,Z1167⟩,Z2209,(R u64 Z3280 64),(R (R Z5343 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u65 Z126 65),Z5511,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u124 (R u76 Z1455 76) 124),Z6889,(R u124 (R u76 Z1455 76) 124),(R u124 (R u76 Z1455 76) 124)⟩,Z2522,Z3719⟩,⟨⟨Z459,(R (R Z5731 u39 39) u103 103),Z459,Z459⟩,⟨(R Z1654 u128 128),Z7323,(R Z1654 u128 128),(R Z1654 u128 128)⟩,(R u120 Z2771 120),Z5096⟩,⟨⟨Z900,Z6130,Z900,Z900⟩,Z1957,(R u124 Z3026 124),Z5234⟩,⟨⟨Z1201,(R (R Z6506 u44 44) u108 108),Z1201,Z1201⟩,(R u109 Z2313 109),Z3353,(R (R (R (R Z5374 u20 20) u39 39) u84 84) u103 103)⟩⟩,⟨⟨⟨(R u65 Z227 65),Z5544,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R u93 Z1496 93),Z6966,(R u93 Z1496 93),(R u93 Z1496 93)⟩,(R u49 Z2576 49),Z3818⟩,⟨⟨(R u76 Z544 76),Z5796,(R u76 Z544 76),(R u76 Z544 76)⟩,⟨Z1765,(R (R Z7494 u44 44) u108 108),Z1765,Z1765⟩,(R u120 Z2820 120),Z5132⟩,⟨⟨(R (R Z984 u81 81) u84 84),Z6164,(R (R Z984 u81 81) u84 84),(R (R Z984 u81 81) u84 84)⟩,Z2041,(R u124 Z3093 124),Z5278⟩,⟨⟨(R u93 Z1293 93),Z6572,(R u93 Z1293 93),(R u93 Z1293 93)⟩,(R u45 Z2330 45),Z3460,(R (R Z5407 u20 20) u84 84)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R u1 Z18 1) u17 17) u33 33),Z5420,(R (R (R u1 Z18 1) u17 17) u33 33),(R (R (R u1 Z18 1) u17 17) u33 33)⟩,⟨Z1315,Z6586,Z1315,Z1315⟩,(R u45 Z2335 45),Z3489⟩,⟨⟨(R u8 Z262 8),Z5558,(R u8 Z262 8),(R u8 Z262 8)⟩,⟨(R u29 Z1501 29),(R (R Z6975 u44 44) u108 108),(R u29 Z1501 29),(R u29 Z1501 29)⟩,(R u49 Z2589 49),Z3856⟩,⟨⟨Z557,Z5816,Z557,Z557⟩,⟨Z1800,(R (R Z7532 u44 44) u108 108),Z1800,Z1800⟩,(R u120 Z2869 120),(R (R Z5140 u39 39) u103 103)⟩,⟨⟨(R u93 Z1070 93),(R (R Z6208 u44 44) u108 108),(R u93 Z1070 93),(R u93 Z1070 93)⟩,(R u120 Z2070 120),(R (R u124 (R Z3103 u108 108) 124) u128 128),Z5296⟩⟩,⟨⟨⟨(R u65 Z62 65),Z5453,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1362,(R (R Z6644 u44 44) u108 108),Z1362,Z1362⟩,(R u45 Z2385 45),Z3581⟩,⟨⟨(R u8 Z303 8),Z5618,(R u8 Z303 8),(R u8 Z303 8)⟩,⟨(R u93 Z1534 93),(R (R Z7046 u44 44) u108 108),(R u93 Z1534 93),(R u93 Z1534 93)⟩,(R (R Z2651 u20 20) u56 56),Z3889⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z6012,(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨Z1837,(R (R Z7653 u44 44) u108 108),Z1837,Z1837⟩,(R u113 Z2921 113),Z5177⟩,⟨⟨Z1135,Z6412,Z1135,Z1135⟩,Z2171,Z3209,(R (R Z5328 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u1 Z99 1),Z5479,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨Z1411,(R (R Z6741 u44 44) u108 108),Z1411,Z1411⟩,(R (R Z2482 u108 108) u128 128),Z3641⟩,⟨⟨(R u8 Z365 8),(R (R Z5686 u39 39) u103 103),(R u8 Z365 8),(R u8 Z365 8)⟩,⟨(R u93 Z1581 93),(R (R Z7208 u44 44) u108 108),(R u93 Z1581 93),(R u93 Z1581 93)⟩,Z2731,(R (R Z5079 u20 20) u84 84)⟩,⟨⟨(R u80 Z758 80),Z6084,(R u80 Z758 80),(R u80 Z758 80)⟩,⟨(R u109 Z1906 109),(R (R Z7749 u44 44) u108 108),(R u109 Z1906 109),(R u109 Z1906 109)⟩,(R u124 Z2986 124),Z5212⟩,⟨⟨Z1181,Z6462,Z1181,Z1181⟩,Z2235,Z3319,(R (R Z5353 u20 20) u84 84)⟩⟩,⟨⟨⟨Z139,Z5530,Z139,Z139⟩,⟨(R u93 Z1485 93),Z6896,(R u93 Z1485 93),(R u93 Z1485 93)⟩,(R u49 Z2528 49),Z3762⟩,⟨⟨(R u76 Z496 76),Z5754,(R u76 Z496 76),(R u76 Z496 76)⟩,⟨(R Z1735 u33 33),Z7328,(R Z1735 u33 33),(R Z1735 u33 33)⟩,(R u120 Z2776 120),(R (R Z5107 u39 39) u103 103)⟩,⟨⟨Z928,Z6140,Z928,Z928⟩,Z1965,(R u124 Z3032 124),Z5257⟩,⟨⟨(R (R Z1223 u20 20) u56 56),Z6536,(R (R Z1223 u20 20) u56 56),(R (R Z1223 u20 20) u56 56)⟩,(R u109 Z2318 109),Z3395,(R (R Z5381 u20 20) u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z5424,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1330,(R (R Z6602 u44 44) u108 108),Z1330,Z1330⟩,(R u109 Z2356 109),Z3503⟩,⟨⟨Z283,(R (R Z5565 u39 39) u103 103),Z283,Z283⟩,⟨(R u29 Z1505 29),(R (R Z6994 u44 44) u108 108),(R u29 Z1505 29),(R u29 Z1505 29)⟩,(R u113 Z2603 113),Z3873⟩,⟨⟨(R u80 (R u76 Z596 76) 80),(R (R Z5827 u39 39) u103 103),(R u80 (R u76 Z596 76) 80),(R u80 (R u76 Z596 76) 80)⟩,⟨(R Z1815 u97 97),(R (R Z7548 u44 44) u108 108),(R Z1815 u97 97),(R Z1815 u97 97)⟩,(R u120 Z2876 120),Z5148⟩,⟨⟨(R u93 Z1083 93),Z6260,(R u93 Z1083 93),(R u93 Z1083 93)⟩,(R u45 Z2090 45),(R u109 (R u93 Z3141 93) 109),Z5312⟩⟩,⟨⟨⟨(R u65 Z66 65),Z5457,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1380,Z6668,Z1380,Z1380⟩,(R u45 Z2398 45),Z3595⟩,⟨⟨Z314,(R (R Z5630 u39 39) u103 103),Z314,Z314⟩,⟨Z1553,(R (R Z7061 u44 44) u108 108),Z1553,Z1553⟩,(R u124 (R u120 Z2659 120) 124),Z5059⟩,⟨⟨(R Z694 u16 16),Z6052,(R Z694 u16 16),(R Z694 u16 16)⟩,⟨Z1851,(R (R Z7669 u44 44) u108 108),Z1851,Z1851⟩,Z2942,(R (R Z5193 u20 20) u84 84)⟩,⟨⟨Z1144,Z6420,Z1144,Z1144⟩,(R Z2183 u108 108),(R Z3259 u128 128),(R (R (R (R Z5332 u20 20) u39 39) u84 84) u103 103)⟩⟩,⟨⟨⟨(R u1 Z103 1),(R (R Z5487 u39 39) u103 103),(R u1 Z103 1),(R u1 Z103 1)⟩,⟨(R (R (R Z1437 u12 12) u20 20) u60 60),Z6821,(R (R (R Z1437 u12 12) u20 20) u60 60),(R (R (R Z1437 u12 12) u20 20) u60 60)⟩,(R u49 (R (R Z2505 u17 17) u33 33) 49),Z3647⟩,⟨⟨(R (R u8 Z374 8) u16 16),(R (R Z5717 u39 39) u103 103),(R (R u8 Z374 8) u16 16),(R (R u8 Z374 8) u16 16)⟩,⟨(R u93 Z1593 93),(R (R Z7250 u44 44) u108 108),(R u93 Z1593 93),(R u93 Z1593 93)⟩,(R Z2755 u56 56),(R (R Z5087 u20 20) u84 84)⟩,⟨⟨(R u80 (R u76 Z809 76) 80),Z6108,(R u80 (R u76 Z809 76) 80),(R u80 (R u76 Z809 76) 80)⟩,⟨Z1936,(R (R Z7776 u44 44) u108 108),Z1936,Z1936⟩,Z2990,Z5221⟩,⟨⟨Z1194,Z6470,Z1194,Z1194⟩,(R Z2239 u108 108),Z3327,(R (R Z5364 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u76 Z176 76),(R (R Z5534 u39 39) u103 103),(R u76 Z176 76),(R u76 Z176 76)⟩,⟨(R u93 Z1489 93),(R (R Z6952 u44 44) u108 108),(R u93 Z1489 93),(R u93 Z1489 93)⟩,(R u113 Z2553 113),Z3793⟩,⟨⟨Z510,(R (R Z5766 u39 39) u103 103),Z510,Z510⟩,⟨Z1753,(R (R Z7336 u44 44) u108 108),Z1753,Z1753⟩,Z2785,Z5114⟩,⟨⟨(R (R Z933 u81 81) u84 84),Z6146,(R (R Z933 u81 81) u84 84),(R (R Z933 u81 81) u84 84)⟩,Z1971,Z3037,Z5266⟩,⟨⟨(R u120 Z1242 120),(R (R Z6544 u44 44) u108 108),(R u120 Z1242 120),(R u120 Z1242 120)⟩,(R u109 Z2322 109),Z3428,(R (R Z5388 u20 20) u84 84)⟩⟩⟩,⟨⟨⟨⟨Z35,Z5432,Z35,Z35⟩,⟨Z1348,Z6612,Z1348,Z1348⟩,(R u109 Z2361 109),Z3531⟩,⟨⟨(R Z294 u72 72),Z5576,(R Z294 u72 72),(R Z294 u72 72)⟩,⟨(R u29 Z1509 29),Z7003,(R u29 Z1509 29),(R u29 Z1509 29)⟩,(R u113 Z2613 113),Z3878⟩,⟨⟨(R u80 (R u76 Z603 76) 80),Z5958,(R u80 (R u76 Z603 76) 80),(R u80 (R u76 Z603 76) 80)⟩,⟨Z1821,(R (R Z7590 u44 44) u108 108),Z1821,Z1821⟩,(R u120 Z2885 120),Z5158⟩,⟨⟨Z1108,Z6280,Z1108,Z1108⟩,(R u109 Z2121 109),Z3158,(R (R Z5317 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u65 Z70 65),Z5464,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1401,Z6696,Z1401,Z1401⟩,(R u109 Z2420 109),Z3616⟩,⟨⟨(R (R Z351 u72 72) u103 103),(R (R Z5655 u39 39) u103 103),(R (R Z351 u72 72) u103 103),(R (R Z351 u72 72) u103 103)⟩,⟨(R u29 Z1557 29),(R (R Z7111 u44 44) u108 108),(R u29 Z1557 29),(R u29 Z1557 29)⟩,(R u124 (R u120 Z2671 120) 124),Z5067⟩,⟨⟨(R u80 Z712 80),Z6064,(R u80 Z712 80),(R u80 Z712 80)⟩,⟨Z1860,(R (R Z7698 u44 44) u108 108),Z1860,Z1860⟩,(R u124 Z2973 124),(R (R Z5198 u20 20) u84 84)⟩,⟨⟨Z1154,Z6432,Z1154,Z1154⟩,Z2187,(R u64 Z3267 64),(R (R Z5339 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u65 Z117 65),Z5494,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u124 (R u76 Z1449 76) 124),(R (R Z6849 u44 44) u108 108),(R u124 (R u76 Z1449 76) 124),(R u124 (R u76 Z1449 76) 124)⟩,(R u113 Z2512 113),Z3708⟩,⟨⟨(R u1 Z408 1),(R (R Z5725 u39 39) u103 103),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R u64 Z1624 64),(R (R Z7313 u44 44) u108 108),(R u64 Z1624 64),(R u64 Z1624 64)⟩,(R u120 Z2764 120),Z5092⟩,⟨⟨(R u80 (R u76 Z816 76) 80),Z6122,(R u80 (R u76 Z816 76) 80),(R u80 (R u76 Z816 76) 80)⟩,⟨Z1947,(R (R Z7819 u44 44) u108 108),Z1947,Z1947⟩,Z3015,Z5228⟩,⟨⟨Z1198,Z6480,Z1198,Z1198⟩,(R u45 Z2299 45),Z3337,(R (R Z5371 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u1 Z195 1),Z5541,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R u93 Z1493 93),Z6962,(R u93 Z1493 93),(R u93 Z1493 93)⟩,(R u113 Z2557 113),Z3800⟩,⟨⟨(R Z536 u12 12),(R (R Z5790 u39 39) u103 103),(R Z536 u12 12),(R Z536 u12 12)⟩,⟨(R Z1761 u97 97),(R (R Z7377 u44 44) u108 108),(R Z1761 u97 97),(R Z1761 u97 97)⟩,(R u120 Z2815 120),Z5126⟩,⟨⟨(R Z962 u17 17),Z6154,(R Z962 u17 17),(R Z962 u17 17)⟩,Z1975,(R u124 Z3080 124),Z5275⟩,⟨⟨(R u93 Z1286 93),Z6560,(R u93 Z1286 93),(R u93 Z1286 93)⟩,(R u109 Z2326 109),Z3455,(R (R (R (R Z5396 u20 20) u39 39) u84 84) u103 103)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z40 1),Z5443,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1356,(R (R Z6632 u44 44) u108 108),Z1356,Z1356⟩,(R u109 Z2365 109),Z3547⟩,⟨⟨Z298,Z5606,Z298,Z298⟩,⟨(R u93 Z1530 93),(R (R Z7017 u44 44) u108 108),(R u93 Z1530 93),(R u93 Z1530 93)⟩,(R u113 Z2617 113),Z3882⟩,⟨⟨(R u45 (R u29 Z628 29) 45),Z5996,(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨Z1828,(R (R Z7614 u44 44) u108 108),Z1828,Z1828⟩,(R (R u120 Z2890 120) u128 128),(R (R Z5166 u39 39) u103 103)⟩,⟨⟨Z1119,(R (R Z6374 u44 44) u108 108),Z1119,Z1119⟩,Z2156,(R Z3205 u128 128),(R (R Z5321 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u1 Z89 1),Z5472,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1407,Z6723,Z1407,Z1407⟩,Z2435,Z3632⟩,⟨⟨(R u8 Z357 8),Z5674,(R u8 Z357 8),(R u8 Z357 8)⟩,⟨(R u29 Z1567 29),(R (R Z7145 u44 44) u108 108),(R u29 Z1567 29),(R u29 Z1567 29)⟩,(R u113 Z2714 113),(R (R Z5074 u20 20) u84 84)⟩,⟨⟨(R Z747 u16 16),(R (R Z6074 u44 44) u108 108),(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R Z1868 u108 108),(R (R Z7716 u44 44) u108 108),(R Z1868 u108 108),(R Z1868 u108 108)⟩,Z2979,(R (R Z5207 u20 20) u84 84)⟩,⟨⟨Z1169,Z6454,Z1169,Z1169⟩,(R Z2210 u44 44),(R u64 (R (R Z3285 u56 56) u60 60) 64),(R (R (R (R Z5344 u20 20) u39 39) u84 84) u103 103)⟩⟩,⟨⟨⟨(R u65 Z127 65),(R (R Z5513 u39 39) u103 103),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u124 (R u76 Z1458 76) 124),Z6892,(R u124 (R u76 Z1458 76) 124),(R u124 (R u76 Z1458 76) 124)⟩,(R u49 Z2523 49),Z3756⟩,⟨⟨Z478,Z5736,Z478,Z478⟩,⟨Z1723,Z7324,Z1723,Z1723⟩,(R u120 Z2772 120),Z5100⟩,⟨⟨(R (R Z906 u17 17) u20 20),Z6132,(R (R Z906 u17 17) u20 20),(R (R Z906 u17 17) u20 20)⟩,Z1960,(R u124 Z3028 124),(R (R Z5239 u39 39) u103 103)⟩,⟨⟨Z1203,(R (R Z6508 u44 44) u108 108),Z1203,Z1203⟩,(R u109 Z2314 109),Z3357,(R (R Z5375 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u65 Z233 65),Z5549,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R u93 Z1497 93),Z6971,(R u93 Z1497 93),(R u93 Z1497 93)⟩,(R u49 Z2578 49),Z3821⟩,⟨⟨(R u76 Z545 76),Z5801,(R u76 Z545 76),(R u76 Z545 76)⟩,⟨(R (R Z1788 u33 33) u39 39),Z7503,(R (R Z1788 u33 33) u39 39),(R (R Z1788 u33 33) u39 39)⟩,(R u120 Z2822 120),Z5136⟩,⟨⟨(R (R Z985 u81 81) u84 84),Z6184,(R (R Z985 u81 81) u84 84),(R (R Z985 u81 81) u84 84)⟩,(R u8 Z2043 8),(R (R u124 (R Z3099 u108 108) 124) u128 128),Z5284⟩,⟨⟨(R Z1304 u81 81),(R (R Z6574 u44 44) u108 108),(R Z1304 u81 81),(R Z1304 u81 81)⟩,(R u45 Z2331 45),Z3462,(R (R Z5410 u20 20) u84 84)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z5421,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1316,Z6588,Z1316,Z1316⟩,(R u45 Z2336 45),Z3495⟩,⟨⟨(R u8 Z263 8),(R (R Z5560 u39 39) u103 103),(R u8 Z263 8),(R u8 Z263 8)⟩,⟨(R u29 Z1502 29),Z6976,(R u29 Z1502 29),(R u29 Z1502 29)⟩,(R u49 Z2590 49),Z3861⟩,⟨⟨Z564,(R (R Z5817 u39 39) u103 103),Z564,Z564⟩,⟨(R (R Z1812 u97 97) u103 103),(R (R Z7539 u44 44) u108 108),(R (R Z1812 u97 97) u103 103),(R (R Z1812 u97 97) u103 103)⟩,(R u120 Z2870 120),Z5141⟩,⟨⟨(R u93 Z1076 93),Z6242,(R u93 Z1076 93),(R u93 Z1076 93)⟩,(R u120 Z2073 120),(R (R u124 (R Z3104 u108 108) 124) u128 128),Z5297⟩⟩,⟨⟨⟨(R u65 Z63 65),Z5454,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1368,(R (R Z6648 u44 44) u108 108),Z1368,Z1368⟩,(R u45 Z2386 45),Z3589⟩,⟨⟨(R u8 Z305 8),Z5619,(R u8 Z305 8),(R u8 Z305 8)⟩,⟨(R u93 Z1535 93),Z7055,(R u93 Z1535 93),(R u93 Z1535 93)⟩,(R (R Z2652 u20 20) u60 60),Z3892⟩,⟨⟨(R u109 (R u93 Z664 93) 109),Z6016,(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨Z1845,(R (R Z7660 u44 44) u108 108),Z1845,Z1845⟩,(R u113 Z2927 113),Z5178⟩,⟨⟨Z1140,Z6414,Z1140,Z1140⟩,Z2179,(R u64 Z3216 64),(R (R Z5329 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u1 Z100 1),Z5480,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1412,(R (R Z6757 u44 44) u108 108),Z1412,Z1412⟩,(R u49 Z2490 49),Z3642⟩,⟨⟨(R u8 Z366 8),Z5708,(R u8 Z366 8),(R u8 Z366 8)⟩,⟨(R u93 Z1583 93),(R (R Z7220 u44 44) u108 108),(R u93 Z1583 93),(R u93 Z1583 93)⟩,Z2734,(R (R (R (R Z5080 u20 20) u39 39) u84 84) u103 103)⟩,⟨⟨(R u80 Z759 80),Z6088,(R u80 Z759 80),(R u80 Z759 80)⟩,⟨(R u109 Z1917 109),(R (R Z7750 u44 44) u108 108),(R u109 Z1917 109),(R u109 Z1917 109)⟩,(R u124 Z2987 124),Z5213⟩,⟨⟨Z1182,Z6464,Z1182,Z1182⟩,(R Z2236 u108 108),Z3320,(R (R (R (R Z5355 u20 20) u39 39) u84 84) u103 103)⟩⟩,⟨⟨⟨Z141,Z5531,Z141,Z141⟩,⟨(R u93 Z1486 93),Z6909,(R u93 Z1486 93),(R u93 Z1486 93)⟩,(R u49 Z2530 49),Z3763⟩,⟨⟨(R u76 Z497 76),Z5759,(R u76 Z497 76),(R u76 Z497 76)⟩,⟨(R Z1736 u33 33),Z7330,(R Z1736 u33 33),(R Z1736 u33 33)⟩,Z2777,Z5108⟩,⟨⟨(R (R Z930 u81 81) u84 84),(R (R Z6142 u44 44) u108 108),(R (R Z930 u81 81) u84 84),(R (R Z930 u81 81) u84 84)⟩,Z1966,(R u124 Z3033 124),Z5258⟩,⟨⟨Z1229,Z6538,Z1229,Z1229⟩,(R u109 Z2319 109),Z3417,(R (R (R (R Z5382 u20 20) u39 39) u84 84) u103 103)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z5425,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1335,(R (R Z6604 u44 44) u108 108),Z1335,Z1335⟩,(R u109 Z2357 109),Z3505⟩,⟨⟨Z290,Z5570,Z290,Z290⟩,⟨(R u29 Z1506 29),Z6995,(R u29 Z1506 29),(R u29 Z1506 29)⟩,(R u113 Z2604 113),Z3874⟩,⟨⟨(R u80 (R u76 Z597 76) 80),(R (R Z5837 u39 39) u103 103),(R u80 (R u76 Z597 76) 80),(R u80 (R u76 Z597 76) 80)⟩,⟨(R (R Z1817 u97 97) u103 103),(R (R Z7550 u44 44) u108 108),(R (R Z1817 u97 97) u103 103),(R (R Z1817 u97 97) u103 103)⟩,(R u120 Z2878 120),Z5155⟩,⟨⟨(R u93 Z1088 93),(R (R Z6266 u44 44) u108 108),(R u93 Z1088 93),(R u93 Z1088 93)⟩,(R u109 Z2110 109),(R u109 (R u93 Z3147 93) 109),(R (R Z5313 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u65 Z67 65),Z5458,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1383,Z6676,Z1383,Z1383⟩,(R u109 Z2409 109),Z3613⟩,⟨⟨(R (R Z348 u72 72) u103 103),(R (R Z5631 u39 39) u103 103),(R (R Z348 u72 72) u103 103),(R (R Z348 u72 72) u103 103)⟩,⟨(R u29 Z1554 29),(R (R Z7088 u44 44) u108 108),(R u29 Z1554 29),(R u29 Z1554 29)⟩,(R u120 Z2660 120),Z5062⟩,⟨⟨(R Z695 u16 16),Z6055,(R Z695 u16 16),(R Z695 u16 16)⟩,⟨Z1854,(R (R Z7670 u44 44) u108 108),Z1854,Z1854⟩,Z2946,(R (R Z5195 u20 20) u84 84)⟩,⟨⟨Z1145,(R (R Z6422 u44 44) u108 108),Z1145,Z1145⟩,(R Z2184 u108 108),(R Z3260 u128 128),(R (R Z5334 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u1 Z104 1),Z5488,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R u76 Z1442 76),(R (R Z6822 u44 44) u108 108),(R u76 Z1442 76),(R u76 Z1442 76)⟩,(R u113 Z2506 113),Z3649⟩,⟨⟨(R (R u8 Z375 8) u16 16),Z5718,(R (R u8 Z375 8) u16 16),(R (R u8 Z375 8) u16 16)⟩,⟨(R u93 Z1594 93),(R (R Z7258 u44 44) u108 108),(R u93 Z1594 93),(R u93 Z1594 93)⟩,(R Z2757 u56 56),Z5088⟩,⟨⟨(R u80 (R u76 Z810 76) 80),Z6114,(R u80 (R u76 Z810 76) 80),(R u80 (R u76 Z810 76) 80)⟩,⟨Z1937,(R (R Z7779 u44 44) u108 108),Z1937,Z1937⟩,Z2991,Z5225⟩,⟨⟨Z1195,Z6472,Z1195,Z1195⟩,(R Z2240 u108 108),Z3328,(R (R (R (R Z5365 u20 20) u39 39) u84 84) u103 103)⟩⟩,⟨⟨⟨(R u76 Z182 76),Z5535,(R u76 Z182 76),(R u76 Z182 76)⟩,⟨(R u93 Z1490 93),Z6953,(R u93 Z1490 93),(R u93 Z1490 93)⟩,(R u113 Z2554 113),Z3794⟩,⟨⟨Z512,(R (R Z5767 u39 39) u103 103),Z512,Z512⟩,⟨Z1755,(R (R Z7346 u44 44) u108 108),Z1755,Z1755⟩,Z2787,Z5118⟩,⟨⟨Z936,Z6148,Z936,Z936⟩,Z1972,Z3042,Z5267⟩,⟨⟨(R (R Z1248 u72 72) u84 84),Z6548,(R (R Z1248 u72 72) u84 84),(R (R Z1248 u72 72) u84 84)⟩,(R u109 Z2323 109),Z3451,(R (R Z5389 u20 20) u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z5434,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1353,Z6614,Z1353,Z1353⟩,(R u109 Z2362 109),Z3536⟩,⟨⟨(R Z295 u72 72),Z5586,(R Z295 u72 72),(R Z295 u72 72)⟩,⟨(R u29 Z1510 29),Z7004,(R u29 Z1510 29),(R u29 Z1510 29)⟩,(R u113 Z2614 113),Z3879⟩,⟨⟨(R u76 Z605 76),Z5964,(R u76 Z605 76),(R u76 Z605 76)⟩,⟨Z1822,(R (R Z7598 u44 44) u108 108),Z1822,Z1822⟩,(R (R u120 Z2887 120) u128 128),Z5159⟩,⟨⟨Z1111,Z6354,Z1111,Z1111⟩,(R u109 Z2122 109),(R u64 Z3169 64),(R (R Z5318 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z5465 u39 39) u103 103),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1404,Z6713,Z1404,Z1404⟩,(R u109 Z2421 109),Z3618⟩,⟨⟨(R Z352 u103 103),Z5656,(R Z352 u103 103),(R Z352 u103 103)⟩,⟨(R u29 Z1564 29),(R (R Z7121 u44 44) u108 108),(R u29 Z1564 29),(R u29 Z1564 29)⟩,(R u49 Z2682 49),Z5071⟩,⟨⟨Z722,Z6068,Z722,Z722⟩,⟨Z1863,(R (R Z7705 u44 44) u108 108),Z1863,Z1863⟩,(R u124 Z2975 124),(R (R (R (R Z5200 u20 20) u39 39) u84 84) u103 103)⟩,⟨⟨Z1155,Z6436,Z1155,Z1155⟩,(R Z2188 u108 108),(R u64 Z3268 64),(R (R Z5341 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u65 Z118 65),Z5508,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u76 Z1451 76),(R (R Z6856 u44 44) u108 108),(R u76 Z1451 76),(R u76 Z1451 76)⟩,(R u113 Z2515 113),Z3710⟩,⟨⟨(R u65 Z440 65),(R (R Z5726 u39 39) u103 103),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R Z1627 u16 16),Z7320,(R Z1627 u16 16),(R Z1627 u16 16)⟩,Z2768,Z5093⟩,⟨⟨(R u80 (R u76 Z822 76) 80),Z6124,(R u80 (R u76 Z822 76) 80),(R u80 (R u76 Z822 76) 80)⟩,⟨Z1950,(R (R Z7821 u44 44) u108 108),Z1950,Z1950⟩,Z3018,Z5229⟩,⟨⟨Z1199,Z6484,Z1199,Z1199⟩,(R u45 Z2300 45),Z3339,(R (R Z5372 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u65 Z221 65),Z5542,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u93 Z1494 93),(R (R Z6964 u44 44) u108 108),(R u93 Z1494 93),(R u93 Z1494 93)⟩,(R u113 Z2558 113),Z3811⟩,⟨⟨(R u76 Z541 76),(R (R Z5794 u39 39) u103 103),(R u76 Z541 76),(R u76 Z541 76)⟩,⟨(R Z1762 u97 97),(R (R Z7378 u44 44) u108 108),(R Z1762 u97 97),(R Z1762 u97 97)⟩,(R u120 Z2817 120),Z5129⟩,⟨⟨Z980,Z6156,Z980,Z980⟩,Z1976,(R u124 Z3082 124),Z5276⟩,⟨⟨(R u93 Z1287 93),Z6564,(R u93 Z1287 93),(R u93 Z1287 93)⟩,(R u109 Z2328 109),Z3456,(R (R Z5403 u20 20) u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z42 1),Z5445,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1357,(R (R Z6634 u44 44) u108 108),Z1357,Z1357⟩,Z2381,Z3564⟩,⟨⟨(R Z299 u72 72),(R (R Z5609 u39 39) u103 103),(R Z299 u72 72),(R Z299 u72 72)⟩,⟨(R u93 Z1531 93),(R (R Z7018 u44 44) u108 108),(R u93 Z1531 93),(R u93 Z1531 93)⟩,Z2628,Z3884⟩,⟨⟨(R u45 (R u29 Z634 29) 45),(R (R Z6002 u44 44) u108 108),(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨Z1830,(R (R Z7616 u44 44) u108 108),Z1830,Z1830⟩,(R (R u120 Z2891 120) u128 128),(R (R Z5170 u39 39) u103 103)⟩,⟨⟨Z1124,(R (R Z6376 u44 44) u108 108),Z1124,Z1124⟩,(R Z2158 u44 44),(R Z3206 u128 128),(R (R Z5325 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u1 Z90 1),(R (R Z5473 u39 39) u103 103),(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z1408,(R (R Z6724 u44 44) u108 108),Z1408,Z1408⟩,(R (R Z2457 u16 16) u44 44),Z3633⟩,⟨⟨(R u8 Z359 8),Z5679,(R u8 Z359 8),(R u8 Z359 8)⟩,⟨(R u29 Z1568 29),(R (R Z7152 u44 44) u108 108),(R u29 Z1568 29),(R u29 Z1568 29)⟩,(R u113 Z2719 113),(R (R Z5076 u20 20) u84 84)⟩,⟨⟨(R Z748 u16 16),(R (R Z6076 u44 44) u108 108),(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R Z1869 u108 108),(R (R Z7734 u44 44) u108 108),(R Z1869 u108 108),(R Z1869 u108 108)⟩,(R u124 Z2983 124),Z5208⟩,⟨⟨Z1172,Z6456,Z1172,Z1172⟩,(R Z2212 u44 44),(R u64 (R (R Z3286 u56 56) u60 60) 64),(R (R Z5350 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u65 Z128 65),Z5521,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R u29 Z1477 29),Z6893,(R u29 Z1477 29),(R u29 Z1477 29)⟩,(R u49 Z2524 49),Z3758⟩,⟨⟨(R Z483 u12 12),Z5737,(R Z483 u12 12),(R Z483 u12 12)⟩,⟨Z1729,(R (R Z7325 u44 44) u108 108),Z1729,Z1729⟩,(R u120 Z2773 120),Z5101⟩,⟨⟨(R (R Z907 u17 17) u20 20),Z6134,(R (R Z907 u17 17) u20 20),(R (R Z907 u17 17) u20 20)⟩,Z1961,(R u124 Z3029 124),Z5246⟩,⟨⟨(R u8 Z1204 8),Z6512,(R u8 Z1204 8),(R u8 Z1204 8)⟩,(R u109 Z2315 109),Z3359,(R (R Z5376 u20 20) u84 84)⟩⟩,⟨⟨⟨Z244,Z5550,Z244,Z244⟩,⟨(R u93 Z1498 93),Z6972,(R u93 Z1498 93),(R u93 Z1498 93)⟩,(R u49 Z2579 49),Z3823⟩,⟨⟨(R u76 Z547 76),Z5802,(R u76 Z547 76),(R u76 Z547 76)⟩,⟨(R Z1789 u33 33),(R (R Z7505 u44 44) u108 108),(R Z1789 u33 33),(R Z1789 u33 33)⟩,Z2831,Z5137⟩,⟨⟨(R (R Z986 u81 81) u84 84),Z6196,(R (R Z986 u81 81) u84 84),(R (R Z986 u81 81) u84 84)⟩,(R u8 Z2045 8),(R (R u124 Z3100 124) u128 128),(R (R Z5286 u39 39) u103 103)⟩,⟨⟨Z1307,(R (R Z6576 u44 44) u108 108),Z1307,Z1307⟩,(R u45 Z2332 45),Z3463,(R (R Z5411 u20 20) u84 84)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z20 65),Z5422,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1321,Z6592,Z1321,Z1321⟩,(R u45 Z2338 45),Z3496⟩,⟨⟨Z267,(R (R Z5561 u39 39) u103 103),Z267,Z267⟩,⟨(R u29 Z1503 29),(R (R Z6985 u44 44) u108 108),(R u29 Z1503 29),(R u29 Z1503 29)⟩,(R u49 Z2591 49),Z3866⟩,⟨⟨(R u80 (R u76 Z592 76) 80),(R (R Z5822 u39 39) u103 103),(R u80 (R u76 Z592 76) 80),(R u80 (R u76 Z592 76) 80)⟩,⟨(R (R Z1813 u97 97) u103 103),(R (R Z7546 u44 44) u108 108),(R (R Z1813 u97 97) u103 103),(R (R Z1813 u97 97) u103 103)⟩,(R u120 Z2872 120),Z5146⟩,⟨⟨(R u93 Z1077 93),Z6244,(R u93 Z1077 93),(R u93 Z1077 93)⟩,(R (R Z2078 u72 72) u103 103),(R u45 (R u29 Z3115 29) 45),Z5298⟩⟩,⟨⟨⟨(R u65 Z64 65),Z5455,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1369,Z6656,Z1369,Z1369⟩,(R u45 Z2394 45),Z3591⟩,⟨⟨(R u8 Z306 8),Z5624,(R u8 Z306 8),(R u8 Z306 8)⟩,⟨(R u93 Z1536 93),Z7059,(R u93 Z1536 93),(R u93 Z1536 93)⟩,(R (R (R Z2653 u20 20) u56 56) u60 60),(R (R Z5057 u20 20) u84 84)⟩,⟨⟨(R Z692 u16 16),Z6020,(R Z692 u16 16),(R Z692 u16 16)⟩,⟨Z1848,(R (R Z7667 u44 44) u108 108),Z1848,Z1848⟩,(R u113 Z2933 113),Z5182⟩,⟨⟨Z1142,Z6416,Z1142,Z1142⟩,Z2180,Z3237,(R (R Z5330 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u1 Z101 1),(R (R Z5482 u39 39) u103 103),(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z1413,(R (R Z6799 u44 44) u108 108),Z1413,Z1413⟩,(R u49 Z2491 49),Z3644⟩,⟨⟨(R u8 Z369 8),(R (R Z5709 u39 39) u103 103),(R u8 Z369 8),(R u8 Z369 8)⟩,⟨(R u93 Z1590 93),(R (R Z7231 u44 44) u108 108),(R u93 Z1590 93),(R u93 Z1590 93)⟩,Z2742,(R (R Z5082 u20 20) u84 84)⟩,⟨⟨Z776,Z6092,Z776,Z776⟩,⟨(R (R Z1920 u97 97) u103 103),(R (R Z7752 u44 44) u108 108),(R (R Z1920 u97 97) u103 103),(R (R Z1920 u97 97) u103 103)⟩,(R u124 Z2988 124),Z5216⟩,⟨⟨Z1184,(R (R Z6466 u44 44) u108 108),Z1184,Z1184⟩,(R Z2237 u108 108),Z3323,(R (R Z5357 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u8 Z148 8),Z5532,(R u8 Z148 8),(R u8 Z148 8)⟩,⟨(R u93 Z1487 93),(R (R Z6910 u44 44) u108 108),(R u93 Z1487 93),(R u93 Z1487 93)⟩,(R u113 Z2551 113),Z3765⟩,⟨⟨(R u76 Z500 76),Z5760,(R u76 Z500 76),(R u76 Z500 76)⟩,⟨Z1749,Z7334,Z1749,Z1749⟩,Z2778,Z5109⟩,⟨⟨(R (R Z931 u81 81) u84 84),(R (R Z6143 u44 44) u108 108),(R (R Z931 u81 81) u84 84),(R (R Z931 u81 81) u84 84)⟩,Z1967,(R u124 Z3034 124),Z5259⟩,⟨⟨(R u120 Z1231 120),Z6540,(R u120 Z1231 120),(R u120 Z1231 120)⟩,(R u109 Z2320 109),Z3422,(R (R Z5383 u20 20) u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z5429,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1342,Z6606,Z1342,Z1342⟩,(R u109 Z2358 109),Z3506⟩,⟨⟨Z292,Z5571,Z292,Z292⟩,⟨(R u29 Z1507 29),Z6996,(R u29 Z1507 29),(R u29 Z1507 29)⟩,(R u113 Z2605 113),Z3875⟩,⟨⟨(R u76 Z599 76),Z5856,(R u76 Z599 76),(R u76 Z599 76)⟩,⟨Z1818,(R (R Z7571 u44 44) u108 108),Z1818,Z1818⟩,(R u120 Z2879 120),Z5156⟩,⟨⟨Z1095,(R (R Z6268 u44 44) u108 108),Z1095,Z1095⟩,(R u109 Z2115 109),(R u109 (R u93 Z3150 93) 109),(R (R Z5314 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u65 Z68 65),Z5462,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1394,Z6680,Z1394,Z1394⟩,(R u109 Z2411 109),Z3614⟩,⟨⟨(R (R Z349 u72 72) u103 103),Z5653,(R (R Z349 u72 72) u103 103),(R (R Z349 u72 72) u103 103)⟩,⟨(R u29 Z1555 29),(R (R Z7100 u44 44) u108 108),(R u29 Z1555 29),(R u29 Z1555 29)⟩,(R u124 Z2662 124),Z5064⟩,⟨⟨Z696,Z6056,Z696,Z696⟩,⟨Z1856,(R (R Z7671 u44 44) u108 108),Z1856,Z1856⟩,Z2952,(R (R Z5196 u20 20) u84 84)⟩,⟨⟨Z1147,(R (R Z6424 u44 44) u108 108),Z1147,Z1147⟩,(R Z2185 u108 108),(R Z3261 u128 128),(R (R Z5335 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u65 Z115 65),Z5492,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u124 Z1443 124),(R (R Z6832 u44 44) u108 108),(R u124 Z1443 124),(R u124 Z1443 124)⟩,(R u113 Z2507 113),Z3651⟩,⟨⟨(R (R u8 Z377 8) u16 16),Z5723,(R (R u8 Z377 8) u16 16),(R (R u8 Z377 8) u16 16)⟩,⟨(R u93 Z1595 93),(R (R Z7265 u44 44) u108 108),(R u93 Z1595 93),(R u93 Z1595 93)⟩,(R u120 Z2762 120),Z5090⟩,⟨⟨(R u80 Z813 80),Z6118,(R u80 Z813 80),(R u80 Z813 80)⟩,⟨Z1940,(R (R Z7797 u44 44) u108 108),Z1940,Z1940⟩,Z2997,Z5226⟩,⟨⟨Z1196,Z6476,Z1196,Z1196⟩,Z2241,Z3333,(R (R Z5367 u20 20) u84 84)⟩⟩,⟨⟨⟨(R (R Z190 u72 72) u84 84),Z5536,(R (R Z190 u72 72) u84 84),(R (R Z190 u72 72) u84 84)⟩,⟨(R u93 Z1491 93),Z6954,(R u93 Z1491 93),(R u93 Z1491 93)⟩,(R u113 Z2555 113),Z3795⟩,⟨⟨Z531,Z5773,Z531,Z531⟩,⟨(R Z1759 u97 97),(R (R Z7355 u44 44) u108 108),(R Z1759 u97 97),(R Z1759 u97 97)⟩,(R Z2809 u56 56),(R (R Z5119 u39 39) u103 103)⟩,⟨⟨(R (R Z959 u17 17) u20 20),Z6150,(R (R Z959 u17 17) u20 20),(R (R Z959 u17 17) u20 20)⟩,Z1973,Z3044,(R (R Z5269 u39 39) u103 103)⟩,⟨⟨(R u29 Z1255 29),Z6552,(R u29 Z1255 29),(R u29 Z1255 29)⟩,(R u109 Z2324 109),Z3452,(R (R (R (R Z5392 u20 20) u39 39) u84 84) u103 103)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),(R (R Z5435 u39 39) u103 103),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1354,Z6616,Z1354,Z1354⟩,(R u109 Z2363 109),Z3540⟩,⟨⟨(R Z296 u72 72),Z5598,(R Z296 u72 72),(R Z296 u72 72)⟩,⟨(R u93 Z1527 93),(R (R Z7009 u44 44) u108 108),(R u93 Z1527 93),(R u93 Z1527 93)⟩,(R u113 Z2615 113),Z3880⟩,⟨⟨(R u80 (R u76 Z608 76) 80),Z5984,(R u80 (R u76 Z608 76) 80),(R u80 (R u76 Z608 76) 80)⟩,⟨Z1824,(R (R Z7605 u44 44) u108 108),Z1824,Z1824⟩,(R (R u120 Z2888 120) u128 128),Z5163⟩,⟨⟨Z1114,Z6362,Z1114,Z1114⟩,(R Z2133 u97 97),Z3183,(R (R (R (R Z5319 u20 20) u39 39) u84 84) u103 103)⟩⟩,⟨⟨⟨Z87,Z5467,Z87,Z87⟩,⟨Z1405,Z6714,Z1405,Z1405⟩,(R u109 Z2424 109),Z3619⟩,⟨⟨(R u8 Z354 8),(R (R Z5664 u39 39) u103 103),(R u8 Z354 8),(R u8 Z354 8)⟩,⟨(R u29 Z1565 29),(R (R Z7130 u44 44) u108 108),(R u29 Z1565 29),(R u29 Z1565 29)⟩,(R u113 Z2708 113),Z5072⟩,⟨⟨Z724,Z6070,Z724,Z724⟩,⟨(R Z1865 u108 108),(R (R Z7712 u44 44) u108 108),(R Z1865 u108 108),(R Z1865 u108 108)⟩,(R u124 Z2976 124),(R (R Z5202 u20 20) u84 84)⟩,⟨⟨Z1158,Z6440,Z1158,Z1158⟩,Z2189,(R u64 Z3274 64),(R (R Z5342 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u65 Z125 65),Z5510,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R u124 Z1452 124),(R (R Z6863 u44 44) u108 108),(R u124 Z1452 124),(R u124 Z1452 124)⟩,(R u113 (R (R Z2521 u81 81) u97 97) 113),Z3715⟩,⟨⟨Z455,(R (R Z5730 u39 39) u103 103),Z455,Z455⟩,⟨(R u80 Z1640 80),Z7322,(R u80 Z1640 80),(R u80 Z1640 80)⟩,Z2770,(R (R Z5094 u39 39) u103 103)⟩,⟨⟨(R u80 (R Z827 u72 72) 80),Z6128,(R u80 (R Z827 u72 72) 80),(R u80 (R Z827 u72 72) 80)⟩,Z1954,(R Z3023 u60 60),Z5233⟩,⟨⟨Z1200,Z6500,Z1200,Z1200⟩,(R u45 Z2302 45),Z3352,(R (R Z5373 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u65 Z226 65),(R (R Z5543 u39 39) u103 103),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R u93 Z1495 93),Z6965,(R u93 Z1495 93),(R u93 Z1495 93)⟩,Z2575,Z3813⟩,⟨⟨(R u76 Z542 76),(R (R Z5795 u39 39) u103 103),(R u76 Z542 76),(R u76 Z542 76)⟩,⟨(R Z1763 u97 97),(R (R Z7381 u44 44) u108 108),(R Z1763 u97 97),(R Z1763 u97 97)⟩,(R u120 Z2818 120),(R (R Z5130 u39 39) u103 103)⟩,⟨⟨(R (R Z983 u81 81) u84 84),Z6160,(R (R Z983 u81 81) u84 84),(R (R Z983 u81 81) u84 84)⟩,Z2030,(R u124 Z3087 124),(R (R Z5277 u39 39) u103 103)⟩,⟨⟨(R u93 Z1292 93),Z6570,(R u93 Z1292 93),(R u93 Z1292 93)⟩,Z2329,Z3458,(R (R Z5406 u20 20) u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),(R (R Z5446 u39 39) u103 103),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1359,(R (R Z6636 u44 44) u108 108),Z1359,Z1359⟩,Z2382,Z3566⟩,⟨⟨Z300,Z5616,Z300,Z300⟩,⟨(R u93 Z1532 93),(R (R Z7020 u44 44) u108 108),(R u93 Z1532 93),(R u93 Z1532 93)⟩,(R (R Z2649 u56 56) u60 60),Z3885⟩,⟨⟨(R u109 (R u93 Z654 93) 109),(R (R Z6004 u44 44) u108 108),(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨Z1831,(R (R Z7636 u44 44) u108 108),Z1831,Z1831⟩,(R (R u120 Z2892 120) u128 128),(R (R Z5171 u39 39) u103 103)⟩,⟨⟨Z1133,Z6404,Z1133,Z1133⟩,(R Z2159 u44 44),(R Z3207 u128 128),(R (R Z5326 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u1 Z91 1),Z5474,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1409,Z6736,Z1409,Z1409⟩,(R u80 Z2470 80),Z3635⟩,⟨⟨(R u8 Z360 8),(R (R Z5682 u39 39) u103 103),(R u8 Z360 8),(R u8 Z360 8)⟩,⟨(R u29 Z1569 29),(R (R Z7153 u44 44) u108 108),(R u29 Z1569 29),(R u29 Z1569 29)⟩,(R u113 Z2720 113),(R (R Z5077 u20 20) u84 84)⟩,⟨⟨Z750,Z6080,Z750,Z750⟩,⟨(R Z1870 u108 108),(R (R Z7741 u44 44) u108 108),(R Z1870 u108 108),(R Z1870 u108 108)⟩,(R u124 Z2984 124),Z5209⟩,⟨⟨Z1175,Z6458,Z1175,Z1175⟩,Z2229,Z3317,(R (R Z5351 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u65 Z129 65),(R (R Z5524 u39 39) u103 103),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R u29 Z1483 29),(R (R Z6894 u44 44) u108 108),(R u29 Z1483 29),(R u29 Z1483 29)⟩,(R u49 Z2525 49),Z3759⟩,⟨⟨(R u76 Z488 76),Z5738,(R u76 Z488 76),(R u76 Z488 76)⟩,⟨Z1730,Z7326,Z1730,Z1730⟩,(R u120 Z2774 120),Z5103⟩,⟨⟨Z926,Z6136,Z926,Z926⟩,Z1962,(R u124 Z3030 124),(R (R Z5250 u39 39) u103 103)⟩,⟨⟨(R u8 Z1209 8),Z6520,(R u8 Z1209 8),(R u8 Z1209 8)⟩,(R u109 Z2316 109),Z3392,(R (R Z5377 u20 20) u84 84)⟩⟩,⟨⟨⟨Z247,(R (R Z5551 u39 39) u103 103),Z247,Z247⟩,⟨(R u93 Z1499 93),Z6973,(R u93 Z1499 93),(R u93 Z1499 93)⟩,(R u49 Z2587 49),Z3830⟩,⟨⟨(R u76 Z548 76),Z5806,(R u76 Z548 76),(R u76 Z548 76)⟩,⟨(R (R Z1791 u33 33) u39 39),(R (R Z7515 u44 44) u108 108),(R (R Z1791 u33 33) u39 39),(R (R Z1791 u33 33) u39 39)⟩,(R Z2839 u103 103),Z5138⟩,⟨⟨(R Z988 u81 81),Z6200,(R Z988 u81 81),(R Z988 u81 81)⟩,(R u8 Z2048 8),(R (R u124 (R Z3101 u108 108) 124) u128 128),(R (R Z5290 u39 39) u103 103)⟩,⟨⟨Z1309,Z6580,Z1309,Z1309⟩,(R u45 Z2333 45),Z3464,(R (R Z5417 u20 20) u84 84)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p18487 ok18487)
