import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H4_R1_H3_R1_H3_R1_H1_R1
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
private def s21154 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 963853888912736280) (lf 57349) (lf 57349)) (node (lf 1035920284480454790) (lf 13154607172) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 128107668906121) (lf 8781695123058330501190) (lf 128107668906121) (lf 128107668906121)) (lf 909359)) (node (node (lf 9740205152082650513412) (lf 7379508369780556333096) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 12282388627) (lf 1130538759688732742) (lf 12282388627) (lf 12282388627)) (lf 102762974726248130400632900) (lf 1139548160517701820)) (node (node (lf 46732801155093) (lf 15033172014) (lf 46732801155093) (lf 46732801155093)) (node (lf 11511025036863824265240) (lf 9002947931467330224136) (lf 11511025036863824265240) (lf 11511025036863824265240)) (lf 8389369885) (lf 3506479)) (node (node (lf 972861642219094152) (lf 16845438984) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 1663171) (lf 114361557975096) (lf 1663171) (lf 1663171)) (lf 15906676901) (lf 3285391))) (node (node (node (lf 1335443) (lf 756690504942682140) (lf 1335443) (lf 1335443)) (node (lf 128104447402149) (lf 16509788278) (lf 128104447402149) (lf 128104447402149)) (lf 59928820162573) (lf 893009)) (node (node (lf 1006739467) (lf 9371864816135868874792) (lf 1006739467) (lf 1006739467)) (node (lf 103916265447589) (lf 1130534363923857512) (lf 103916265447589) (lf 103916265447589)) (lf 135804250415303) (lf 3187075)) (node (node (lf 30238650343447) (lf 123157516910646) (lf 30238650343447) (lf 30238650343447)) (node (lf 1548467) (lf 135249326424076) (lf 1548467) (lf 1548467)) (lf 17114603743) (lf 3227973)) (node (node (lf 10478164998020038606860) (lf 16845471756) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 98531217821732469624815622) (lf 127556637229126) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (lf 15638257863) (lf 13087473688))) (node (node (node (lf 13221568645) (lf 8265105201110486532124) (lf 13221568645) (lf 13221568645)) (node (lf 3154485291) (lf 1130537658029604902) (lf 3154485291) (lf 3154485291)) (lf 8707800064226900869260) (lf 134706416615604)) (node (node (lf 13758603405) (lf 9371846803936382615596) (lf 13758603405) (lf 13758603405)) (node (lf 31339772698647) (lf 91268592222216) (lf 31339772698647) (lf 31339772698647)) (lf 12691760790363645214744) (lf 3522835)) (node (node (lf 118208171532435) (lf 9298077857433082495048) (lf 118208171532435) (lf 118208171532435)) (node (lf 4362575901) (lf 118757188632596) (lf 4362575901) (lf 4362575901)) (lf 106994141370981130044981282) (lf 3440975)) (node (node (lf 303139) (lf 10403086356) (lf 303139) (lf 303139)) (node (lf 48933166964745) (lf 134156257230956) (lf 48933166964745) (lf 48933166964745)) (lf 128108541313192) (lf 1335360))) (node (node (node (lf 4765048839) (lf 7527172388865490616350) (lf 4765048839) (lf 4765048839)) (node (lf 12684992653) (lf 1044942876092203076) (lf 12684992653) (lf 12684992653)) (lf 663625) (lf 1112522164304265398)) (node (node (lf 14026907785) (lf 5637668910) (lf 14026907785) (lf 14026907785)) (node (lf 135801968320663) (lf 8560117987306438590472) (lf 135801968320663) (lf 135801968320663)) (lf 1827019) (lf 3178789)) (node (node (lf 31337759285257) (lf 15033172052) (lf 31337759285257) (lf 31337759285257)) (node (lf 4362592287) (lf 107763145932836) (lf 4362592287) (lf 4362592287)) (lf 1876069) (lf 3490139)) (node (node (lf 8412490009117514285188) (lf 16845553686) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 110514274869385) (lf 9002902928456405270596) (lf 110514274869385) (lf 110514274869385)) (lf 68726792233005) (lf 15033983072)))) (node (node (node (node (lf 1106053) (lf 83568521379864) (lf 1106053) (lf 1106053)) (node (lf 31338833174565) (lf 16845946950) (lf 31338833174565) (lf 31338833174565)) (node (lf 8560262138234951729288) (lf 9076870055333542608976) (lf 8560262138234951729288) (lf 8560262138234951729288)) (lf 139654017663206)) (node (node (lf 10268778631) (lf 900812289283194920) (lf 10268778631) (lf 10268778631)) (node (lf 64324987412517) (lf 1130533262801600592) (lf 64324987412517) (lf 64324987412517)) (lf 48934106587207) (lf 1148555360443678942)) (node (node (lf 99516071190675) (lf 100067638165556) (lf 99516071190675) (lf 99516071190675)) (node (lf 101717040857256) (lf 8707908112678497615880) (lf 101717040857256) (lf 101717040857256)) (lf 16980353229) (lf 3424567)) (node (node (lf 237595) (lf 1130512367248523272) (lf 237595) (lf 237595)) (node (lf 46734412128261) (lf 130854232637496) (lf 46734412128261) (lf 46734412128261)) (lf 1892455) (lf 3252619))) (node (node (node (lf 1409359877) (lf 9297933718055750565916) (lf 1409359877) (lf 1409359877)) (node (lf 101716168335497) (lf 972867689868099620) (lf 101716168335497) (lf 101716168335497)) (lf 100344827939109294114947084) (lf 7852679251)) (node (node (lf 7453250302387237781643) (lf 138549740404776) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 134702591025301) (lf 1130537662727225452) (lf 134702591025301) (lf 134702591025301)) (lf 9076798002144061571270) (lf 3293443)) (node (node (lf 84022336846697872777953286) (lf 13422362688) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 1564851) (lf 107761669537806) (lf 1564851) (lf 1564851)) (lf 17114587295) (lf 3162439)) (node (node (lf 990895282651873420) (lf 1130517865075179532) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 1035937878814244998) (lf 118761215164496) (lf 1035937878814244998) (lf 1035937878814244998)) (lf 16040911015) (lf 13087522846))) (node (node (node (lf 11074183301) (lf 139648446742556) (lf 11074183301) (lf 11074183301)) (node (lf 1053936882281627786) (lf 1130517868027969592) (lf 1053936882281627786) (lf 1053936882281627786)) (lf 7449747527) (lf 69826975260759)) (node (node (lf 1171471) (lf 117659287601196) (lf 1171471) (lf 1171471)) (node (lf 101717107957927) (lf 114358336749576) (lf 101717107957927) (lf 101717107957927)) (lf 1008925627905540248) (lf 3277079)) (node (node (lf 6715326495144419672198) (lf 1144024264971288648) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 8389107765) (lf 7969822183543728963604) (lf 8389107765) (lf 8389107765)) (lf 1876163) (lf 3424597)) (node (node (lf 1368227) (lf 1130504671472320532) (lf 1368227) (lf 1368227)) (node (lf 44535120437257) (lf 6789149506826970382372) (lf 44535120437257) (lf 44535120437257)) (lf 15906726091) (lf 13423108168))) (node (node (node (lf 13355786375) (lf 112160789856286) (lf 13355786375) (lf 13355786375)) (node (lf 8707709974640019669132) (lf 1130537660042870852) (lf 8707709974640019669132) (lf 8707709974640019669132)) (lf 14027432137) (lf 1024123)) (node (node (lf 1204243) (lf 918844280247222318) (lf 1204243) (lf 1204243)) (node (lf 9076626847213796245654) (lf 8560172030501967134728) (lf 9076626847213796245654) (lf 9076626847213796245654)) (lf 1728667) (lf 3326245)) (node (node (lf 10330573028832560988180) (lf 123159664394326) (lf 10330573028832560988180) (lf 10330573028832560988180)) (node (lf 4228243487) (lf 129753378816036) (lf 4228243487) (lf 4228243487)) (lf 7047258149) (lf 3408225)) (node (node (lf 25841275035655) (lf 1130512368188047382) (lf 25841275035655) (lf 25841275035655)) (node (lf 128107668906183) (lf 8781623064364780814404) (lf 128107668906183) (lf 128107668906183)) (lf 139104127590573) (lf 17046986878)))) (node (node (node (node (lf 1597573) (lf 112160387203096) (lf 1597573) (lf 1597573)) (node (lf 57728185999399) (lf 15570526312) (lf 57728185999399) (lf 57728185999399)) (lf 630859) (lf 7449976937)) (node (node (lf 13490004101) (lf 7527172394363048755240) (lf 13490004101) (lf 13490004101)) (node (lf 64325255864341) (lf 1130538760359821392) (lf 64325255864341) (lf 64325255864341)) (lf 65426780905495) (lf 1040509)) (node (node (lf 99516071190661) (lf 123157382692916) (lf 99516071190661) (lf 99516071190661)) (node (lf 101716906541208) (lf 90169349013516) (lf 101716906541208) (lf 101716906541208)) (lf 794719) (lf 3391803)) (node (node (lf 1286299) (lf 1130533257969762312) (lf 1286299) (lf 1286299)) (node (lf 125907840344261) (lf 118760409858116) (lf 125907840344261) (lf 125907840344261)) (lf 7047274535) (lf 3219847))) (node (node (node (lf 2483134469) (lf 1134992876326207516) (lf 2483134469) (lf 2483134469)) (node (lf 15637749925) (lf 891803996086911014) (lf 15637749925) (lf 15637749925)) (lf 121510062301381) (lf 16577880275)) (node (node (lf 9887797112474035109892) (lf 98967589650476) (lf 9887797112474035109892) (lf 9887797112474035109892)) (node (lf 9002857885867424759972) (lf 1130538762775740532) (lf 9002857885867424759972) (lf 9002857885867424759972)) (lf 9076798002144061472918) (lf 3547567)) (node (node (lf 118207768879251) (lf 14362001472) (lf 118207768879251) (lf 118207768879251)) (node (lf 1466539) (lf 127552879132686) (lf 1466539) (lf 1466539)) (lf 123709890961617) (lf 3375437)) (node (node (lf 10551960982613777399822) (lf 1130537656284774412) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 44535120453701) (lf 135253889826896) (lf 44535120453701) (lf 44535120453701)) (lf 9076870068535266164902) (lf 918826688060915747))) (node (node (node (lf 1105927) (lf 94568603549726) (lf 1105927) (lf 1105927)) (node (lf 11068532865973856059428) (lf 1130534360702631992) (lf 11068532865973856059428) (lf 11068532865973856059428)) (lf 7449665551) (lf 140204310421719)) (node (node (lf 10671480971) (lf 138550008840236) (lf 10671480971) (lf 10671480971)) (node (lf 101717107859607) (lf 130851011411976) (lf 101717107859607) (lf 101717107859607)) (lf 1007709) (lf 3440925)) (node (node (lf 7896026205551489900678) (lf 13690896460) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 12685058221) (lf 114359276273686) (lf 12685058221) (lf 12685058221)) (lf 1892547) (lf 3473751)) (node (node (lf 88255274378863047984037892) (lf 1130522263658627092) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 57730333810761) (lf 8560118003799113007142) (lf 57730333810761) (lf 57730333810761)) (lf 9224444023324234301610) (lf 1144024269602144328))) (node (node (node (lf 11208417415) (lf 123155906297886) (lf 11208417415) (lf 11208417415)) (node (lf 11142328850567594852366) (lf 1130522267014070342) (lf 11142328850567594852366) (lf 11142328850567594852366)) (lf 7718215763) (lf 2056435)) (node (node (lf 10134659219) (lf 963882476215304238) (lf 10134659219) (lf 10134659219)) (node (lf 35737953558581) (lf 7674737322161552801800) (lf 35737953558581) (lf 35737953558581)) (lf 1810525) (lf 3309863)) (node (node (lf 101715094462601) (lf 139654889193596) (lf 101715094462601) (lf 101715094462601)) (node (lf 139650796011678) (lf 107763280150566) (lf 139650796011678) (lf 139650796011678)) (lf 7852564517) (lf 3195235)) (node (node (lf 88858040197222780681601030) (lf 1130534358420930582) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 128107132035269) (lf 9076870048736472842308) (lf 128107132035269) (lf 128107132035269)) (lf 1135037413930598572) (lf 85772107743256)))) (node (node (node (node (lf 1597575) (lf 139648178307096) (lf 1597575) (lf 1597575)) (node (lf 57727112224777) (lf 16846274670) (lf 57727112224777) (lf 57727112224777)) (lf 1679437) (lf 7449944145)) (node (node (lf 13490266249) (lf 9371846801737359360040) (lf 13490266249) (lf 13490266249)) (node (lf 93091568025198314593337364) (lf 1130534362850115672) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (lf 135804250415315) (lf 1024097)) (node (node (lf 810731505810817156) (lf 7527172402059630149686) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 417835) (lf 114358605185036) (lf 417835) (lf 417835)) (lf 6376054815) (lf 3408193)) (node (node (lf 1286173) (lf 1130481581190922252) (lf 1286173) (lf 1286173)) (node (lf 1026930679425286276) (lf 134153572876356) (lf 1026930679425286276) (lf 1026930679425286276)) (lf 7986798631) (lf 3383707))) (node (node (node (lf 4630814725) (lf 10469507100) (lf 4630814725) (lf 4630814725)) (node (lf 12416524425) (lf 1130522264866586662) (lf 12416524425) (lf 12416524425)) (lf 130306960629957) (lf 139104664461493)) (node (node (lf 112710479093899) (lf 918828887084367916) (lf 112710479093899) (lf 112710479093899)) (node (lf 9002857885867424645268) (lf 81372987424776) (lf 9002857885867424645268) (lf 9002857885867424645268)) (lf 48934106603545) (lf 3326217)) (node (node (lf 100615582834823) (lf 16912449600) (lf 100615582834823) (lf 100615582834823)) (node (lf 2056347) (lf 8781388847497343172622) (lf 2056347) (lf 2056347)) (lf 123709958062288) (lf 3490125)) (node (node (lf 999886538786652302) (lf 1130522263255973902) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 48933703852103) (lf 129757942218856) (lf 48933703852103) (lf 48933703852103)) (lf 128108541542600) (lf 109955995140131))) (node (node (node (lf 4764803079) (lf 100066161770526) (lf 4764803079) (lf 4764803079)) (node (lf 15906218155) (lf 1130512371275055172) (lf 15906218155) (lf 15906218155)) (lf 12322920488879407022094) (lf 140204310192311)) (node (node (lf 1171593) (lf 1008906378532012078) (lf 1171593) (lf 1171593)) (node (lf 135801968418983) (lf 8560027915313891016712) (lf 135801968418983) (lf 135801968418983)) (lf 1810635) (lf 3408159)) (node (node (lf 31337759301653) (lf 123158993305676) (lf 31337759301653) (lf 31337759301653)) (node (lf 16980091053) (lf 7305658333195195957270) (lf 16980091053) (lf 16980091053)) (lf 1925283) (lf 3359067)) (node (node (lf 125906229469349) (lf 1130534358286712852) (lf 125906229469349) (lf 125906229469349)) (node (lf 99135754527527676485877828) (lf 7969885260326791331908) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (lf 7315693645) (lf 14362001475))) (node (node (node (lf 1122313) (lf 92363272077352) (lf 1122313) (lf 1122313)) (node (lf 3691421747) (lf 1071965570347876379) (lf 3691421747) (lf 3691421747)) (lf 64327403610181) (lf 139104664527037)) (node (node (lf 7748434236364146507923) (lf 688174) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 35737953542185) (lf 8781541966586139164680) (lf 35737953542185) (lf 35737953542185)) (lf 8389369941) (lf 3506477)) (node (node (lf 119307280490633) (lf 1130481580922486792) (lf 119307280490633) (lf 119307280490633)) (node (lf 614467) (lf 130853024677926) (lf 614467) (lf 614467)) (lf 15638241477) (lf 3211625)) (node (node (lf 100616656707719) (lf 11141341222) (lf 100616656707719) (lf 100616656707719)) (node (lf 128106595131529) (lf 8560262136579375169606) (lf 128106595131529) (lf 128106595131529)) (lf 1135037413527748780) (lf 6715371531134182948888))))) (node (node (node (node (node (lf 155653) (lf 10200924184) (lf 155653) (lf 155653)) (node (lf 8486322021408760414342) (lf 13154345028) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 8560262142083443769540) (lf 9076870049835984470086) (lf 8560262142083443769540) (lf 8560262142083443769540)) (lf 8523735147)) (node (node (lf 79791760605869319544422404) (lf 810740297540993064) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 16308920467) (lf 1130522267685158992) (lf 16308920467) (lf 16308920467)) (lf 102762089264516544363790356) (lf 9335178535360133824700)) (node (node (lf 46732801187861) (lf 1144037459110920238) (lf 46732801187861) (lf 46732801187861)) (node (lf 101717107974297) (lf 8560262102494514708488) (lf 101717107974297) (lf 101717107974297)) (lf 15101305037) (lf 3522863)) (node (node (lf 7969822186296669536392) (lf 1130494775062216712) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 1728707) (lf 118759604551736) (lf 1728707) (lf 1728707)) (lf 16443547845) (lf 3375473))) (node (node (node (lf 1597587) (lf 7527046286976412385308) (lf 1597587) (lf 1597587)) (node (lf 12416524455) (lf 16846340214) (lf 12416524455) (lf 12416524455)) (lf 59928551661581) (lf 860241)) (node (node (lf 9597722763) (lf 11274977320) (lf 9597722763) (lf 9597722763)) (node (lf 103916265447573) (lf 1130537662458789992) (lf 103916265447573) (lf 103916265447573)) (lf 119311441649815) (lf 3195139)) (node (node (lf 47830836387863) (lf 138550679928886) (lf 47830836387863) (lf 47830836387863)) (node (lf 1548459) (lf 82472901722126) (lf 1548459) (lf 1548459)) (lf 15101321375) (lf 3260741)) (node (node (lf 85837127663780156267462668) (lf 1130494775330652172) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 127008023044231) (lf 129755660517446) (lf 127008023044231) (lf 127008023044231)) (lf 15638257831) (lf 85766403784732))) (node (node (node (lf 10000375941) (lf 123155772080156) (lf 10000375941) (lf 10000375941)) (node (lf 3154468875) (lf 1130538757541249062) (lf 3154468875) (lf 3154468875)) (lf 8707854109071898132620) (lf 1135041812513980596)) (node (node (lf 13758734477) (lf 918828887621337132) (lf 13758734477) (lf 13758734477)) (node (lf 65424767508519) (lf 101164197019656) (lf 65424767508519) (lf 65424767508519)) (lf 123709622509769) (lf 3277077)) (node (node (lf 100615985488007) (lf 9371864833728054919240) (lf 100615985488007) (lf 100615985488007)) (node (lf 8389140541) (lf 127553281785876) (lf 8389140541) (lf 8389140541)) (lf 1892581) (lf 3457359)) (node (node (lf 319523) (lf 738675560972320788) (lf 319523) (lf 319523)) (node (lf 57729259986953) (lf 135255768875116) (lf 57729259986953) (lf 57729259986953)) (lf 128108407095464) (lf 548928))) (node (node (node (lf 9597689991) (lf 109961766567966) (lf 9597689991) (lf 9597689991)) (node (lf 15906349229) (lf 1130531062973005892) (lf 15906349229) (lf 15906349229)) (lf 794705) (lf 1144050110474928310)) (node (node (lf 1712269) (lf 117653516058670) (lf 1712269) (lf 1712269)) (node (lf 7010591510958326464662) (lf 7305793433487435923464) (lf 7010591510958326464662) (lf 7010591510958326464662)) (lf 2056415) (lf 3195173)) (node (node (lf 48929945329673) (lf 1144037459110920276) (lf 48929945329673) (lf 48929945329673)) (node (lf 4228309039) (lf 108862657576996) (lf 4228309039) (lf 4228309039)) (lf 7315726437) (lf 3539291)) (node (node (lf 8412526037914533249156) (lf 1130494776001740822) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 119311039013063) (lf 8560226106682844512324) (lf 119311039013063) (lf 119311039013063)) (lf 139104127639757) (lf 16912769148)))) (node (node (node (node (lf 1138821) (lf 963853888912883736) (lf 1138821) (lf 1138821)) (node (lf 22542605918217) (lf 13959913552) (lf 22542605918217) (lf 22542605918217)) (node (lf 8560262142083443769480) (lf 8707908156658962727000) (lf 8560262142083443769480) (lf 8560262142083443769480)) (lf 16040935654)) (node (node (lf 13490004103) (lf 918826688061112360) (lf 13490004103) (lf 13490004103)) (node (lf 33538930286629) (lf 1071971067906097179) (lf 33538930286629) (lf 33538930286629)) (lf 65426915254343) (lf 1148555360443547838)) (node (node (lf 99516339626131) (lf 12080119860) (lf 99516339626131) (lf 99516339626131)) (node (lf 101717040857240) (lf 8781695088973470040072) (lf 101717040857240) (lf 101717040857240)) (lf 14832738461) (lf 3178809)) (node (node (lf 253979) (lf 1130517864806744072) (lf 253979) (lf 253979)) (node (lf 97926090784102505085681668) (lf 135252279214136) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (lf 7449944167) (lf 3342711))) (node (node (node (lf 2483101701) (lf 918820090991198236) (lf 2483101701) (lf 2483101701)) (node (lf 128105521160359) (lf 1130504672680280102) (lf 128105521160359) (lf 128105521160359)) (lf 114912724082885) (lf 7852679219)) (node (node (lf 1155085) (lf 139649252048936) (lf 1155085) (lf 1155085)) (node (lf 134702859460773) (lf 1130537662861443182) (lf 134702859460773) (lf 134702859460773)) (lf 8191327264458147414166) (lf 3350935)) (node (node (lf 84023517546404981246148614) (lf 13690830912) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 1564843) (lf 108861181181966) (lf 1564843) (lf 1564843)) (lf 1843297) (lf 3211591)) (node (node (lf 34636696838159) (lf 1130531059214909452) (lf 34636696838159) (lf 34636696838159)) (node (lf 8486466154191170060422) (lf 127557308317776) (lf 8486466154191170060422) (lf 8486466154191170060422)) (lf 16577781959) (lf 92363272028195))) (node (node (node (lf 13221666949) (lf 7379454321087469649950) (lf 13221666949) (lf 13221666949)) (node (lf 1417261) (lf 1130522266074546232) (lf 1417261) (lf 1417261)) (lf 5436399631) (lf 69826975260727)) (node (node (lf 25840603750411) (lf 9298122878036193493036) (lf 25840603750411) (lf 25840603750411)) (node (lf 101717107957911) (lf 118756383326216) (lf 101717107957911) (lf 101717107957911)) (lf 123159866687640) (lf 3424537)) (node (node (lf 7895918115861830975622) (lf 123158724870216) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 4094009373) (lf 8781695095570539806740) (lf 4094009373) (lf 4094009373)) (lf 1876131) (lf 3359063)) (node (node (lf 1400995) (lf 1130511268542185492) (lf 1400995) (lf 1400995)) (node (lf 57730333745221) (lf 8560036937906308562980) (lf 57730333745221) (lf 57730333745221)) (lf 15906726059) (lf 13423370312))) (node (node (node (lf 10134610055) (lf 9298077834343338311710) (lf 10134610055) (lf 10134610055)) (node (lf 61027123585063) (lf 1130538759554515012) (lf 61027123585063) (lf 61027123585063)) (lf 15101206733) (lf 1040507)) (node (node (lf 1543675923) (lf 13422362670) (lf 1543675923) (lf 1543675923)) (node (lf 9076653869361651826838) (lf 8707745983091911983112) (lf 9076653869361651826838) (lf 9076653869361651826838)) (lf 2056395) (lf 3162407)) (node (node (lf 84122774184073) (lf 139652339056726) (lf 84122774184073) (lf 84122774184073)) (node (lf 12819292319) (lf 130852890460196) (lf 12819292319) (lf 12819292319)) (lf 7315693637) (lf 3440993)) (node (node (lf 56628003282983) (lf 1130522263792844822) (lf 56628003282983) (lf 56628003282983)) (node (lf 119310502125705) (lf 8707908145663846449220) (lf 119310502125705) (lf 119310502125705)) (lf 130307497500845) (lf 17046683715)))) (node (node (node (node (lf 1138823) (lf 963853888913047576) (lf 1138823) (lf 1138823)) (node (lf 57727112241161) (lf 16846225512) (lf 57727112241161) (lf 57727112241161)) (lf 15772262603) (lf 909421)) (node (node (lf 110511187370117) (lf 900812290088566824) (lf 110511187370117) (lf 110511187370117)) (node (lf 64325524299813) (lf 1044953871208480856) (lf 64325524299813) (lf 64325524299813)) (lf 103366625961301253300994070) (lf 8523849793)) (node (node (lf 99516339626117) (lf 138550545711156) (lf 99516339626117) (lf 99516339626117)) (node (lf 499755) (lf 91268860657676) (lf 499755) (lf 499755)) (lf 6510338079) (lf 3506491)) (node (node (lf 1302683) (lf 1130534357481406472) (lf 1302683) (lf 1302683)) (node (lf 1026932878649893058) (lf 127556503011396) (lf 1026932878649893058) (lf 1026932878649893058)) (lf 7449927751) (lf 3391869))) (node (node (node (lf 4630618117) (lf 98966515908636) (lf 4630618117) (lf 4630618117)) (node (lf 101716168319113) (lf 1130512369261789222) (lf 101716168319113) (lf 101716168319113)) (lf 130306155323589) (lf 2007157)) (node (node (lf 9887797121270128132100) (lf 9297969755648862617644) (lf 9887797121270128132100) (lf 9887797121270128132100)) (node (lf 9002857885867424759956) (lf 76974940848136) (lf 9002857885867424759956) (lf 9002857885867424759956)) (lf 1777753) (lf 3178761)) (node (node (lf 87421443301511) (lf 1144031961552699456) (lf 87421443301511) (lf 87421443301511)) (node (lf 1466523) (lf 130851414065166) (lf 1466523) (lf 1466523)) (lf 1013431976714764496) (lf 3391821)) (node (node (lf 86441664369572064459407374) (lf 16845488142) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 48933166964805) (lf 127557845188696) (lf 48933166964805) (lf 48933166964805)) (lf 1908841) (lf 918841537642201128))) (node (node (node (lf 1006706695) (lf 9297933719155262193694) (lf 1006706695) (lf 1006706695)) (node (lf 11068532865973856059404) (lf 1130537659237564472) (lf 11068532865973856059404) (lf 11068532865973856059404)) (lf 12322920488879407054918) (lf 140204310421687)) (node (node (lf 10671480967) (lf 139649520484396) (lf 10671480967) (lf 10671480967)) (node (lf 135802102669479) (lf 135249057988616) (lf 135802102669479) (lf 135802102669479)) (lf 104576584825608356753915930) (lf 3473693)) (node (node (lf 7896026205551422750854) (lf 1135019264605585484) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 12685058205) (lf 127553416003606) (lf 12685058205) (lf 12685058205)) (lf 1892515) (lf 3539287)) (node (node (lf 88255274414891845003001860) (lf 1044920335634071572) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 48933703852041) (lf 7969876236634862157862) (lf 48933703852041) (lf 48933703852041)) (lf 1941613) (lf 13690830915))) (node (node (node (lf 13355901063) (lf 138549069316126) (lf 13355901063) (lf 13355901063)) (node (lf 11142328850567594819598) (lf 1044943975603830854) (lf 11142328850567594819598) (lf 11142328850567594819598)) (lf 5704933395) (lf 2056427)) (node (node (lf 12013707411) (lf 13690830894) (lf 12013707411) (lf 12013707411)) (node (lf 31339772813337) (lf 7969885227341442498568) (lf 31339772813337) (lf 31339772813337)) (lf 6510321741) (lf 3326247)) (node (node (lf 119307280507017) (lf 137999849668635) (lf 119307280507017) (lf 119307280507017)) (node (lf 1441187619047702584) (lf 114360350015526) (lf 1441187619047702584) (lf 1441187619047702584)) (lf 6778560549) (lf 3309923)) (node (node (lf 88859811084653856798556166) (lf 1130537656955863062) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 114912455598217) (lf 7969930297422576746566) (lf 114912455598217) (lf 114912455598217)) (lf 1067481769849749676) (lf 7895918115857467949080)))) (node (node (node (node (lf 1204363) (lf 86871887822876) (lf 1204363) (lf 1204363)) (node (lf 57728185999369) (lf 16846323828) (lf 57728185999369) (lf 57728185999369)) (lf 42336231399437) (lf 909393)) (node (node (lf 110512261243017) (lf 918826688598081576) (lf 110512261243017) (lf 110512261243017)) (node (lf 101716973740197) (lf 1130537661385048152) (lf 101716973740197) (lf 101716973740197)) (lf 119311441748119) (lf 1024065)) (node (node (lf 810733704834072708) (lf 112162400469046) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 1007659) (lf 127552744914956) (lf 1007659) (lf 1007659)) (lf 1040479) (lf 3547567)) (node (node (lf 10478020865789331144716) (lf 1130484879725854732) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 1026932878448541828) (lf 135253084520516) (lf 1026932878448541828) (lf 1026932878448541828)) (lf 6912794663) (lf 3473791))) (node (node (node (lf 9463472261) (lf 1134992876326354972) (lf 9463472261) (lf 9463472261)) (node (lf 15637881001) (lf 1130531060959739942) (lf 15637881001) (lf 15637881001)) (lf 130305886822541) (lf 138554908754148)) (node (node (lf 10537246853) (lf 11543248940) (lf 10537246853) (lf 10537246853)) (node (lf 1499191) (lf 6124994647185017716744) (lf 1499191) (lf 1499191)) (lf 53332287348761) (lf 3195149)) (node (node (lf 118207768879239) (lf 17046683712) (lf 118207768879239) (lf 118207768879239)) (node (lf 9224227824150015983770) (lf 7969876223440722624526) (lf 9224227824150015983770) (lf 9224227824150015983770)) (lf 123709823844560) (lf 3539277)) (node (node (lf 999903581552459926) (lf 1044920335231418382) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 57729796874311) (lf 130857453863016) (lf 57729796874311) (lf 57729796874311)) (lf 128108541542568) (lf 109964249595968))) (node (node (node (lf 2617368583) (lf 9297978755151535980574) (lf 2617368583) (lf 2617368583)) (node (lf 12684992677) (lf 1130517868833275972) (lf 12684992677) (lf 12684992677)) (lf 1712209) (lf 1144050111280365782)) (node (node (lf 14026924169) (lf 12214255662) (lf 14026924169) (lf 14026924169)) (node (lf 135801968418967) (lf 6789149491433807593480) (lf 135801968418967) (lf 135801968418967)) (lf 2056413) (lf 3473695)) (node (node (lf 48929945346069) (lf 138552156323916) (lf 48929945346069) (lf 48929945346069)) (node (lf 16980091037) (lf 8707908120375079010326) (lf 16980091037) (lf 16980091037)) (lf 1990851) (lf 3391835)) (node (node (lf 125906229502117) (lf 1130537656821645332) (lf 125906229502117) (lf 125906229502117)) (node (lf 114912455614661) (lf 8560181070686570725444) (lf 114912455614661) (lf 114912455614661)) (lf 8389501005) (lf 14362894422))) (node (node (node (lf 40134926082057) (lf 900812289283047464) (lf 40134926082057) (lf 40134926082057)) (node (lf 12282405043) (lf 1071965571220619334) (lf 12282405043) (lf 12282405043)) (lf 48933972254741) (lf 1139548161054703836)) (node (node (lf 1220629) (lf 1008923970718318638) (lf 1220629) (lf 1220629)) (node (lf 35737953542169) (lf 9002902895471056437256) (lf 35737953542169) (lf 35737953542169)) (lf 6241820701) (lf 3522861)) (node (node (lf 119309428007061) (lf 1130484879457419272) (lf 119309428007061) (lf 119309428007061)) (node (lf 680003) (lf 135251071254566) (lf 680003) (lf 680003)) (lf 15638241445) (lf 3260777)) (node (node (lf 127005875314855) (lf 16845684774) (lf 127005875314855) (lf 127005875314855)) (node (lf 128107668971721) (lf 8707836089169320017990) (lf 128107668971721) (lf 128107668971721)) (lf 1957999) (lf 7379454317788934766616))))) (node (node (node (node (node (lf 90119) (lf 98966247473176) (lf 90119) (lf 90119)) (node (lf 1035927981061849222) (lf 16845930564) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 7969930299079227113608) (lf 8560262142076933308496) (lf 7969930299079227113608) (lf 7969930299079227113608)) (lf 8523735087)) (node (node (lf 9740205152083657170950) (lf 98967321215016) (lf 9740205152083657170950) (lf 9740205152083657170950)) (node (lf 1482805) (lf 1044949473161969744) (lf 1482805) (lf 1482805)) (lf 102762974726248130400632852) (lf 2089087)) (node (node (lf 83418980840614172431630340) (lf 16912449582) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 101717107875993) (lf 8707836055084459556872) (lf 101717107875993) (lf 101717107875993)) (lf 16980386013) (lf 3391797)) (node (node (lf 972878684850667656) (lf 1130504670667014152) (lf 972878684850667656) (lf 972878684850667656)) (node (lf 46734412161093) (lf 127555697705016) (lf 46734412161093) (lf 46734412161093)) (lf 16443547813) (lf 3482023))) (node (node (node (lf 7158066364012550996100) (lf 8264916049926136627228) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 11342766217) (lf 882795697320525860) (lf 11342766217) (lf 11342766217)) (lf 100344827939109294114947140) (lf 1657385143260479568)) (node (node (lf 13624254603) (lf 1134999473396285480) (lf 13624254603) (lf 13624254603)) (node (lf 101716973625493) (lf 1130538761970434152) (lf 101716973625493) (lf 101716973625493)) (lf 135804250415255) (lf 3219847)) (node (node (lf 47832447000599) (lf 139650191573046) (lf 47832447000599) (lf 47832447000599)) (node (lf 1548443) (lf 90169483231246) (lf 1548443) (lf 1548443)) (lf 17114587351) (lf 3293509)) (node (node (lf 990878240020267148) (lf 1130504670935449612) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 1035945575462789314) (lf 130855172161606) (lf 1035945575462789314) (lf 1035945575462789314)) (lf 16577847527) (lf 10469531676))) (node (node (node (lf 11074117765) (lf 9371954881531346681884) (lf 11074117765) (lf 11074117765)) (node (lf 7181033515) (lf 1130511270958104632) (lf 7181033515) (lf 7181033515)) (lf 8707854107422429315212) (lf 138554908639412)) (node (node (lf 112711552966797) (lf 112161729380396) (lf 112711552966797) (lf 112711552966797)) (node (lf 65424633159703) (lf 107761266884616) (lf 65424633159703) (lf 65424633159703)) (lf 123709622509721) (lf 3162391)) (node (node (lf 118208171532423) (lf 13422461000) (lf 118208171532423) (lf 118208171532423)) (node (lf 4094074925) (lf 130851816718356) (lf 4094074925) (lf 4094074925)) (lf 1925349) (lf 3539279)) (node (node (lf 352291) (lf 747682760227078164) (lf 352291) (lf 352291)) (node (lf 48933703852101) (lf 135255903092846) (lf 48933703852101) (lf 48933703852101)) (lf 7449976939) (lf 1597504))) (node (node (node (lf 10134560903) (lf 9298059819944828796958) (lf 10134560903) (lf 10134560903)) (node (lf 15906218125) (lf 1130533261996294212) (lf 15906218125) (lf 15906218125)) (lf 5436448841) (lf 9372058511608756486326)) (node (node (lf 1712265) (lf 524334) (lf 1712265) (lf 1712265)) (node (lf 9076653869361651925158) (lf 7674728314962298044424) (lf 9076653869361651925158) (lf 9076653869361651925158)) (lf 1826971) (lf 3227941)) (node (node (lf 48932092846101) (lf 16912449620) (lf 48932092846101) (lf 48932092846101)) (node (lf 4228309023) (lf 114360215797796) (lf 4228309023) (lf 4228309023)) (lf 7852597349) (lf 3318163)) (node (node (lf 8412526040113556504708) (lf 1130504671606538262) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 128107132035271) (lf 8560262135479863541828) (lf 128107132035271) (lf 128107132035271)) (lf 139104127639725) (lf 16912449603)))) (node (node (node (node (lf 1204357) (lf 10201071640) (lf 1204357) (lf 1204357)) (node (lf 57727112241189) (lf 14496784472) (lf 57727112241189) (lf 57727112241189)) (node (lf 8560262142083443753096) (lf 8781695132953935151192) (lf 8560262142083443753096) (lf 8560262142083443753096)) (lf 17047609578)) (node (node (lf 92919001325703) (lf 92364614402088) (lf 92919001325703) (lf 92919001325703)) (node (lf 31339638464533) (lf 1130534362313244752) (lf 31339638464533) (lf 31339638464533)) (lf 48934106488855) (lf 1148555359906676926)) (node (node (lf 86321931657349) (lf 1135006070465888308) (lf 86321931657349) (lf 86321931657349)) (node (lf 833265998702641304) (lf 9003074032256896827400) (lf 833265998702641304) (lf 833265998702641304)) (lf 16980353181) (lf 3211577)) (node (node (lf 221203) (lf 1130522262853320712) (lf 221203) (lf 221203)) (node (lf 97926681079912863791333380) (lf 108864805060676) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (lf 7986815079) (lf 3449251))) (node (node (node (lf 4630585349) (lf 1008892084880785436) (lf 4630585349) (lf 4630585349)) (node (lf 12416524453) (lf 882796796832153638) (lf 12416524453) (lf 12416524453)) (lf 130305886871749) (lf 16577896691)) (node (node (lf 42333143932933) (lf 11543101484) (lf 42333143932933) (lf 42333143932933)) (node (lf 134702322458773) (lf 1108016360619688046) (lf 134702322458773) (lf 134702322458773)) (lf 9076798002144061571222) (lf 3449251)) (node (node (lf 87421443301523) (lf 117653516222528) (lf 87421443301523) (lf 87421443301523)) (node (lf 1564827) (lf 114358739402766) (lf 1564827) (lf 1564827)) (lf 12986944728738600517712) (lf 3293511)) (node (node (lf 10551960965571011592206) (lf 1130533258238197772) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 1035945575395639430) (lf 129756331606096) (lf 1035945575395639430) (lf 1035945575395639430)) (lf 16577781927) (lf 900812289283219496))) (node (node (node (lf 13221798021) (lf 92369580261406) (lf 13221798021) (lf 13221798021)) (node (lf 24741897609229) (lf 1130531062167699512) (lf 24741897609229) (lf 24741897609229)) (lf 7449747471) (lf 69826975031351)) (node (node (lf 3154239499) (lf 123156845821996) (lf 3154239499) (lf 3154239499)) (node (lf 105015777091751) (lf 127552476479496) (lf 105015777091751) (lf 105015777091751)) (lf 119311374549144) (lf 3375389)) (node (node (lf 7896026205551489900690) (lf 138551887888456) (lf 7896026205551489900690) (lf 7896026205551489900690)) (node (lf 8389107757) (lf 101165136543766) (lf 8389107757) (lf 8389107757)) (lf 1925351) (lf 3408215)) (node (node (lf 1466531) (lf 1130512368053829652) (lf 1466531) (lf 1466531)) (node (lf 48933166948361) (lf 8560118002699601379364) (lf 48933166948361) (lf 48933166948361)) (lf 16040943819) (lf 1135017070347386952))) (node (node (node (lf 11208351879) (lf 10603888670) (lf 11208351879) (lf 11208351879)) (node (lf 61026049777679) (lf 1130517868967493702) (lf 61026049777679) (lf 61026049777679)) (lf 15101206729) (lf 2072827)) (node (node (lf 5570224147) (lf 1135017065582231598) (lf 5570224147) (lf 5570224147)) (node (lf 9076653868811560468630) (lf 8781532959386884407304) (lf 9076653868811560468630) (lf 9076653868811560468630)) (lf 1663131) (lf 3211559)) (node (node (lf 101715094462613) (lf 138553498501216) (lf 101715094462613) (lf 101715094462613)) (node (lf 17114325175) (lf 135250937036836) (lf 17114325175) (lf 17114325175)) (lf 7315693605) (lf 3514795)) (node (node (lf 30239724199943) (lf 1130531059885998102) (lf 30239724199943) (lf 30239724199943)) (node (lf 128106595147913) (lf 8781695121958818873412) (lf 128106595147913) (lf 128106595147913)) (lf 139104127393965) (lf 17047249022)))) (node (node (node (node (lf 1204359) (lf 123155503644696) (lf 1204359) (lf 1204359)) (node (lf 31338833158153) (lf 16846258284) (lf 31338833158153) (lf 31338833158153)) (lf 13758980235) (lf 7449976913)) (node (node (lf 11342651529) (lf 109962437656616) (lf 11342651529) (lf 11342651529)) (node (lf 64324987297813) (lf 1130531064315183192) (lf 64324987297813) (lf 64324987297813)) (lf 103367511432038939215151126) (lf 1040481)) (node (node (lf 702645114753925252) (lf 139650057355316) (lf 702645114753925252) (lf 702645114753925252)) (node (lf 1007677) (lf 101164465455116) (lf 1007677) (lf 1007677)) (lf 778327) (lf 3350935)) (node (node (lf 1269907) (lf 1130537656016338952) (lf 1269907) (lf 1269907)) (node (lf 918844288368394372) (lf 129755526299716) (lf 918844288368394372) (lf 918844288368394372)) (lf 7449927719) (lf 3416479))) (node (node (node (lf 2483200005) (lf 100066027552796) (lf 2483200005) (lf 2483200005)) (node (lf 128105521160357) (lf 1130517866820010022) (lf 128105521160357) (lf 128105521160357)) (lf 114912724033677) (lf 68727329169461)) (node (node (lf 10537246859) (lf 100067101294636) (lf 10537246859) (lf 10537246859)) (node (lf 9002839869819446395028) (lf 78074452492296) (lf 9002839869819446395028) (lf 9002839869819446395028)) (lf 53332287348821) (lf 3211529)) (node (node (lf 100615985504407) (lf 15033172032) (lf 100615985504407) (lf 100615985504407)) (node (lf 2056371) (lf 135249460641806) (lf 2056371) (lf 2056371)) (lf 123709958095064) (lf 3440973)) (node (node (lf 105014031999119) (lf 1130511268139532302) (lf 105014031999119) (lf 105014031999119)) (node (lf 57729259987013) (lf 130856380121176) (lf 57729259987013) (lf 57729259987013)) (lf 7047028777) (lf 900814488306475052))) (node (node (node (lf 1543577607) (lf 10603577374) (lf 1543577607) (lf 1543577607)) (node (lf 11611234469) (lf 1130538758749208632) (lf 11611234469) (lf 11611234469)) (lf 12322848423588385046542) (lf 140204310323415)) (node (node (lf 86871016292486) (lf 12080021550) (lf 86871016292486) (lf 86871016292486)) (node (lf 135802102669463) (lf 6125057697579801018376) (lf 135802102669463) (lf 135802102669463)) (lf 1827037) (lf 3522845)) (node (node (lf 1253401) (lf 117661435084876) (lf 1253401) (lf 1253401)) (node (lf 16980091061) (lf 130851950936086) (lf 16980091061) (lf 16980091061)) (lf 1990891) (lf 3178841)) (node (node (lf 125905692598437) (lf 1130531059751780372) (lf 125905692598437) (lf 125905692598437)) (node (lf 57729796874249) (lf 8781695115361749106744) (lf 57729796874249) (lf 57729796874249)) (lf 8389501035) (lf 1144026468625399884))) (node (node (node (lf 13356032135) (lf 139648580960286) (lf 13356032135) (lf 13356032135)) (node (lf 1417385) (lf 1130531063107223622) (lf 1417385) (lf 1417385)) (lf 1089988771729391762) (lf 8389566573)) (node (node (lf 14161191059) (lf 1144026463994478638) (lf 14161191059) (lf 14161191059)) (node (lf 35737953558553) (lf 8560181037701221892104) (lf 35737953558553) (lf 35737953558553)) (lf 6510321693) (lf 3391789)) (node (node (lf 119309428007063) (lf 138003205521435) (lf 119309428007063) (lf 119309428007063)) (node (lf 565315) (lf 118758396592166) (lf 565315) (lf 565315)) (lf 15906709733) (lf 3342691)) (node (node (lf 88859811120682653817520134) (lf 1130538756467507222) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 128107668906181) (lf 8560226107782356140102) (lf 128107668906181) (lf 128107668906181)) (lf 1135037413930401964) (lf 86871619387416)))) (node (node (node (node (lf 1335435) (lf 6641584557038233780252) (lf 1335435) (lf 1335435)) (node (lf 11342766245) (lf 16509747227) (lf 11342766245) (lf 11342766245)) (lf 59928820162629) (lf 893033)) (node (node (lf 7379454317793297612932) (lf 112161460944936) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 134702591025331) (lf 1130538760896692312) (lf 134702591025331) (lf 134702591025331)) (lf 122610110881991) (lf 794689)) (node (node (lf 810733705035423876) (lf 9298077847537477845046) (lf 810733705035423876) (lf 810733705035423876)) (node (lf 94905178124558540946620442) (lf 129751768203276) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (lf 778271) (lf 3178821)) (node (node (lf 10478164980977407000588) (lf 1130485979237498892) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 1630279) (lf 114362497499206) (lf 1630279) (lf 1630279)) (lf 16040927463) (lf 3506559))) (node (node (node (lf 10000343173) (lf 112160655638556) (lf 10000343173) (lf 10000343173)) (node (lf 15637749897) (lf 1130533259983028262) (lf 15637749897) (lf 15637749897)) (lf 8707854109071898132676) (lf 1135041812513980596)) (node (node (lf 11610988677) (lf 900814489111822380) (lf 11610988677) (lf 11610988677)) (node (lf 31339772796967) (lf 7305586267904576503816) (lf 31339772796967) (lf 31339772796967)) (lf 53332287332377) (lf 3244301)) (node (node (lf 118209782161559) (lf 918844280784126024) (lf 118209782161559) (lf 118209782161559)) (node (lf 4362575925) (lf 8781587005880947834894) (lf 4362575925) (lf 4362575925)) (lf 843877) (lf 3359055)) (node (node (lf 999903581552459918) (lf 1130531059349127182) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 44535120453641) (lf 135255500439656) (lf 44535120453641) (lf 44535120453641)) (lf 1049465172316979368) (lf 112155286855744))) (node (node (node (lf 2617434119) (lf 900806791725056030) (lf 2617434119) (lf 2617434119)) (node (lf 11611185293) (lf 972885282054144068) (lf 11611185293) (lf 11611185293)) (lf 5436448841) (lf 1144050111280365750)) (node (node (lf 1712271) (lf 1144014369366392878) (lf 1712271) (lf 1712271)) (node (lf 105015642742935) (lf 7305658325498614562824) (lf 105015642742935) (lf 105015642742935)) (lf 1810587) (lf 3490079)) (node (node (lf 31337759301641) (lf 139651667968076) (lf 31337759301641) (lf 31337759301641)) (node (lf 4362592311) (lf 91270471270436) (lf 4362592311) (lf 4362592311)) (lf 1990819) (lf 3440987)) (node (node (lf 6641602578041397330052) (lf 1130538756333289492) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 119310502125765) (lf 8707755023276515573828) (lf 119310502125765) (lf 119310502125765)) (lf 8389500973) (lf 15033720928))) (node (node (node (lf 9740061028098481635332) (lf 1008898681950552104) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 12148170899) (lf 1130534361642156102) (lf 12148170899) (lf 12148170899)) (lf 64327403610133) (lf 1139548161054703804)) (node (node (lf 29139004497941) (lf 14362001454) (lf 29139004497941) (lf 29139004497941)) (node (lf 31339638497305) (lf 7969930263337716285448) (lf 31339638497305) (lf 31339638497305)) (lf 8389369933) (lf 3359023)) (node (node (lf 119309428007049) (lf 1130485978969063432) (lf 119309428007049) (lf 119309428007049)) (node (lf 1614019) (lf 107764488110136) (lf 1614019) (lf 1614019)) (lf 16443613413) (lf 3309929)) (node (node (lf 819747502366670982) (lf 12349300792) (lf 819747502366670982) (lf 819747502366670982)) (node (lf 119311039013001) (lf 8781623065464292442182) (lf 119311039013001) (lf 119311039013001)) (lf 1040495) (lf 92369177608216))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 100065759117336) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 1384489) (lf 13288824902) (lf 1384489) (lf 1384489)) (node (lf 8560226109437932765320) (lf 9003074071839315427408) (lf 8560226109437932765320) (lf 8560226109437932765320)) (lf 139654017663206)) (node (node (lf 9740205152083657170948) (lf 100066832859176) (lf 9740205152083657170948) (lf 9740205152083657170948)) (node (lf 31339638579237) (lf 1130531063778312272) (lf 31339638579237) (lf 31339638579237)) (lf 1761367) (lf 115457101795695841518534718)) (node (node (lf 86321931657363) (lf 17046683694) (lf 86321931657363) (lf 86321931657363)) (node (lf 101716973658265) (lf 8781623031379431981064) (lf 101716973658265) (lf 101716973658265)) (lf 15101304989) (lf 3408183)) (node (node (lf 972878684850651272) (lf 1130511267736879112) (lf 972878684850651272) (lf 972878684850651272)) (node (lf 55531042086981) (lf 129754720993336) (lf 55531042086981) (lf 55531042086981)) (lf 15369543845) (lf 3162487))) (node (node (node (lf 872488965) (lf 94568469331996) (lf 872488965) (lf 872488965)) (node (lf 15637749927) (lf 891802896575283236) (lf 15637749927) (lf 15637749927)) (lf 100344237589254090412032012) (lf 7986913395)) (node (node (lf 13624270987) (lf 117659019165736) (lf 13624270987) (lf 13624270987)) (node (lf 134702591025317) (lf 1130534364192292972) (lf 134702591025317) (lf 134702591025317)) (lf 135804116066455) (lf 3260675)) (node (node (lf 47832447049751) (lf 918844280247222336) (lf 47832447049751) (lf 47832447049751)) (node (lf 2056381) (lf 101164599672846) (lf 2056381) (lf 2056381)) (lf 14967038111) (lf 3342661)) (node (node (lf 990895282651873428) (lf 1130512367516958732) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 963880284776317062) (lf 135253218738246) (lf 963880284776317062) (lf 963880284776317062)) (lf 16040911047) (lf 10603749406))) (node (node (node (lf 13221601413) (lf 138548935098396) (lf 13221601413) (lf 13221601413)) (node (lf 15772000427) (lf 1130512370469748792) (lf 15772000427) (lf 15772000427)) (lf 8707854109071898083468) (lf 2023543)) (node (node (lf 7527046286980775231620) (lf 11543412780) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 93696104730989123407855638) (lf 108860778528776) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (lf 123709622395033) (lf 3211543)) (node (node (lf 118209782210711) (lf 1135017065582329928) (lf 118209782210711) (lf 118209782210711)) (node (lf 4094074909) (lf 135249863294996) (lf 4094074909) (lf 4094074909)) (lf 1990885) (lf 3391829)) (node (node (lf 1351843) (lf 1130494775867523092) (lf 1351843) (lf 1351843)) (node (lf 57729796874309) (lf 135256305746036) (lf 57729796874309) (lf 57729796874309)) (lf 16040960235) (lf 138546787147840))) (node (node (node (lf 11208302727) (lf 9371846796239801221150) (lf 11208302727) (lf 11208302727)) (node (lf 130303739076749) (lf 1130534361507938372) (lf 130303739076749) (lf 130303739076749)) (lf 6510223437) (lf 2056315)) (node (node (lf 114358739894408) (lf 139646432968750) (lf 114358739894408) (lf 114358739894408)) (node (lf 9076653869361651925142) (lf 7969876220142187741192) (lf 9076653869361651925142) (lf 9076653869361651925142)) (lf 2056403) (lf 3309861)) (node (node (lf 48932092846089) (lf 17046683732) (lf 48932092846089) (lf 48932092846089)) (node (lf 8523341879) (lf 127554355527716) (lf 8523341879) (lf 8523341879)) (lf 7047258181) (lf 3375457)) (node (node (lf 1368103) (lf 1130511268676403222) (lf 1368103) (lf 1368103)) (node (lf 114912455614601) (lf 8707836088069808390212) (lf 114912455614601) (lf 114912455614601)) (lf 130307900154029) (lf 16913031292)))) (node (node (node (node (lf 1335429) (lf 900803493995544600) (lf 1335429) (lf 1335429)) (node (lf 31338833174537) (lf 16846094424) (lf 31338833174537) (lf 31338833174537)) (node (lf 1663051) (lf 9076870068527682142312) (lf 1663051) (lf 1663051)) (lf 17047609574)) (node (node (lf 10268778629) (lf 11274813480) (lf 10268778629) (lf 10268778629)) (node (lf 64325255864357) (lf 1130537660848177232) (lf 64325255864357) (lf 64325255864357)) (lf 65426915254295) (lf 9408965512754617893054)) (node (node (lf 99516339658901) (lf 112162266251316) (lf 99516339658901) (lf 99516339658901)) (node (lf 101717040758936) (lf 9076870015751124008968) (lf 101717040758936) (lf 101717040758936)) (lf 6510338135) (lf 3277113)) (node (node (lf 221195) (lf 1130531058946473992) (lf 221195) (lf 221195)) (node (lf 97926681115941660810297348) (lf 114362363281476) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (lf 7047274567) (lf 3187075))) (node (node (node (lf 1409392645) (lf 10469359644) (lf 1409392645) (lf 1409392645)) (node (lf 11342749833) (lf 1130511269750145062) (lf 11342749833) (lf 11342749833)) (lf 130305886871693) (lf 16443662547)) (node (node (lf 42334217805837) (lf 810742495222071340) (lf 42334217805837) (lf 42334217805837)) (node (lf 6936804533563976614036) (lf 1130538762373087342) (lf 6936804533563976614036) (lf 6936804533563976614036)) (lf 9076770979996205891734) (lf 3482023)) (node (node (lf 100615582834835) (lf 688192) (lf 100615582834835) (lf 100615582834835)) (node (lf 2056383) (lf 118756785979406) (lf 2056383) (lf 2056383)) (lf 123710025179345) (lf 3408201)) (node (node (lf 10551960982613777399830) (lf 1130534357749841932) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 1646665) (lf 130855843250256) (lf 1646665) (lf 1646665)) (lf 15503777959) (lf 900827139132686376))) (node (node (node (lf 7231862348606289805445) (lf 7527046288075924013086) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 59926403915789) (lf 1130533261190987832) (lf 59926403915789) (lf 59926403915789)) (lf 5033746447) (lf 13798700558169410289718)) (node (node (lf 3154370575) (lf 9371954890327439704108) (lf 3154370575) (lf 3154370575)) (node (lf 105015777091735) (lf 129751499767816) (lf 105015777091735) (lf 105015777091735)) (lf 123159866572952) (lf 3391773)) (node (node (lf 7896026202252887867526) (lf 139651399532616) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 8389107741) (lf 108861718052886) (lf 8389107741) (lf 8389107741)) (lf 1990887) (lf 3424599)) (node (node (lf 88253503491431971867082756) (lf 1130517865612050452) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 57729259970569) (lf 8781695104366632828964) (lf 57729259970569) (lf 57729259970569)) (lf 16040943787) (lf 1144024264971190339))) (node (node (node (lf 13355835527) (lf 117658348077086) (lf 13355835527) (lf 13355835527)) (node (lf 11142328842320922066958) (lf 972886381565771846) (lf 11142328842320922066958) (lf 11142328842320922066958)) (lf 5839167571) (lf 2089211)) (node (node (lf 82814444134824463330082835) (lf 1144024264971190318) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 1515577) (lf 9002893888271801679880) (lf 1515577) (lf 1515577)) (lf 9224371956932425629850) (lf 3260711)) (node (node (lf 119307280507029) (lf 139653010145376) (lf 119307280507029) (lf 119307280507029)) (node (lf 17114325151) (lf 101166210285606) (lf 17114325151) (lf 17114325151)) (lf 7852564549) (lf 3162467)) (node (node (lf 56628540203047) (lf 1130533258909286422) (lf 56628540203047) (lf 56628540203047)) (node (lf 119311039013061) (lf 9003074065242245660740) (lf 119311039013061) (lf 119311039013061)) (lf 1135037413930598604) (lf 1144052852273938499)))) (node (node (node (node (lf 1335431) (lf 138548666662936) (lf 1335431) (lf 1335431)) (node (lf 57728185999397) (lf 15973179502) (lf 57728185999397) (lf 57728185999397)) (lf 1053954476615417994) (lf 909417)) (node (node (lf 13490135177) (lf 9298059825442386935848) (lf 13490135177) (lf 13490135177)) (node (lf 93089501971846011145191444) (lf 1130533263338471512) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (lf 119311441748167) (lf 1040449)) (node (node (lf 810733705035423890) (lf 12214337590) (lf 810733705035423890) (lf 810733705035423890)) (node (lf 516139) (lf 107761535320076) (lf 516139) (lf 516139)) (lf 8523604055) (lf 3375425)) (node (node (lf 1269899) (lf 1130538755527983112) (lf 1269899) (lf 1269899)) (node (lf 8412634141899923931268) (lf 130855037943876) (lf 8412634141899923931268) (lf 8412634141899923931268)) (lf 7986798663) (lf 3441021))) (node (node (node (lf 4630683653) (lf 85767544635420) (lf 4630683653) (lf 4630683653)) (node (lf 128104447385737) (lf 972868789379727398) (lf 128104447385737) (lf 128104447385737)) (lf 130306155323533) (lf 139104664576181)) (node (node (lf 11610988683) (lf 9297978762848117375020) (lf 11610988683) (lf 11610988683)) (node (lf 9002857884217955877012) (lf 7305550239107557474312) (lf 9002857884217955877012) (lf 9002857884217955877012)) (lf 48934106603593) (lf 3293449)) (node (node (lf 118208171548823) (lf 1135030259721961536) (lf 118208171548823) (lf 118208171548823)) (node (lf 2056363) (lf 8560027918612425900046) (lf 2056363) (lf 2056363)) (lf 123709958095056) (lf 3457357)) (node (node (lf 855771350710796430) (lf 1130517865209397262) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 40136939708425) (lf 135254426697816) (lf 40136939708425) (lf 40136939708425)) (lf 13282128667113555558440) (lf 13087719478))) (node (node (node (lf 2617319431) (lf 1144001175226794014) (lf 2617319431) (lf 2617319431)) (node (lf 11611234445) (lf 891820488761327684) (lf 11611234445) (lf 11611234445)) (lf 12322920488879407054862) (lf 140204310323383)) (node (node (lf 1171597) (lf 963870381587218478) (lf 1171597) (lf 1171597)) (node (lf 100617327796375) (lf 6789140484234552836104) (lf 100617327796375) (lf 100617327796375)) (lf 1810643) (lf 3359007)) (node (node (lf 13745439023113) (lf 9298122895628379537484) (lf 13745439023113) (lf 13745439023113)) (node (lf 12684992669) (lf 135249997512726) (lf 12684992669) (lf 12684992669)) (lf 1925315) (lf 3277145)) (node (node (lf 99517145063557) (lf 1130533258775068692) (lf 99517145063557) (lf 99517145063557)) (node (lf 57730333745161) (lf 7674737355146901635140) (lf 57730333745161) (lf 57730333745161)) (lf 68726792478765) (lf 688195))) (node (node (node (lf 7305658333200028598407) (lf 7379472340983537303592) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 1409192) (lf 1130533262130511942) (lf 1409192) (lf 1409192)) (lf 64327135158341) (lf 114852565098911132447113276)) (node (node (lf 14161207443) (lf 123151745450030) (lf 14161207443) (lf 14161207443)) (node (lf 31339772715033) (lf 8707754990291166740488) (lf 31339772715033) (lf 31339772715033)) (lf 6241820749) (lf 3457325)) (node (node (lf 101715094446217) (lf 1130480481410842632) (lf 101715094446217) (lf 101715094446217)) (node (lf 581699) (lf 127554489745446) (lf 581699) (lf 581699)) (lf 16443580645) (lf 3178857)) (node (node (lf 88859811120685952352403462) (lf 11007123492) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 119310502109321) (lf 8781587036667273412678) (lf 119310502109321) (lf 119310502109321)) (lf 9298226494919463764140) (lf 6641584554839210524696)))) (node (node (node (node (lf 1597579) (lf 756690503600504860) (lf 1597579) (lf 1597579)) (node (lf 101716168335525) (lf 16510050422) (lf 101716168335525) (lf 101716168335525)) (lf 44535388872717) (lf 7315726417)) (node (node (lf 1138699) (lf 9298077839840896450600) (lf 1138699) (lf 1138699)) (node (lf 134702322573477) (lf 1130533264412213352) (lf 134702322573477) (lf 134702322573477)) (lf 122610110881943) (lf 3162371)) (node (node (lf 1237015) (lf 12214501430) (lf 1237015) (lf 1237015)) (node (lf 1564861) (lf 130851279847436) (lf 1564861) (lf 1564861)) (lf 15101321431) (lf 3195205)) (node (node (lf 10478164998020038606868) (lf 10403020812) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 5839069255) (lf 118760544075846) (lf 5839069255) (lf 5839069255)) (lf 16577798375) (lf 10201096216))) (node (node (node (lf 11074084997) (lf 9298077833243826683932) (lf 11074084997) (lf 11074084997)) (node (lf 8560118005452542083208) (lf 1130534359494672422) (lf 8560118005452542083208) (lf 8560118005452542083208)) (lf 8117504253868195217548) (lf 138554908754100)) (node (node (lf 11611119757) (lf 109962706092076) (lf 11611119757) (lf 11611119757)) (node (lf 34638441930791) (lf 90169080578056) (lf 34638441930791) (lf 34638441930791)) (lf 48933972287513) (lf 3490067)) (node (node (lf 100615985488019) (lf 112163608428616) (lf 100615985488019) (lf 100615985488019)) (node (lf 4362575917) (lf 101165002326036) (lf 4362575917) (lf 4362575917)) (lf 843843) (lf 3408207)) (node (node (lf 8191210140077751713934) (lf 1130534357884059662) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 57730333745223) (lf 130857722298476) (lf 57730333745223) (lf 57730333745223)) (lf 1049465172316979368) (lf 524323))) (node (node (node (lf 4764917767) (lf 10603724830) (lf 4764917767) (lf 4764917767)) (node (lf 15906218149) (lf 1130522266879852612) (lf 15906218149) (lf 15906218149)) (lf 663629) (lf 1144050111280234678)) (node (node (lf 1155209) (lf 109955995140142) (lf 1155209) (lf 1155209)) (node (lf 135802505322663) (lf 8560036922513145774088) (lf 135802505322663) (lf 135802505322663)) (lf 1827027) (lf 3522847)) (node (node (lf 48929945346057) (lf 14362001492) (lf 48929945346057) (lf 48929945346057)) (node (lf 4362592303) (lf 101166076067876) (lf 4362592303) (lf 4362592303)) (lf 8929278100447367282850) (lf 3473755)) (node (node (lf 8412526040113757855906) (lf 10403102742) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 128106595147973) (lf 8781541999571487998020) (lf 128106595147973) (lf 128106595147973)) (lf 7315497005) (lf 15033172035))) (node (node (node (lf 9740205143286557491204) (lf 11274666024) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 16308936883) (lf 1130537660177088582) (lf 16308936883) (lf 16308936883)) (lf 64327135043605) (lf 1139548161054572732)) (node (node (lf 46731190542357) (lf 1144031961552699438) (lf 46731190542357) (lf 46731190542357)) (node (lf 35737953443865) (lf 8560226073697495678984) (lf 35737953443865) (lf 35737953443865)) (lf 6241755165) (lf 3408175)) (node (node (lf 828746454143238280) (lf 10402988040) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 1630403) (lf 108863999754296) (lf 1630403) (lf 1630403)) (lf 15906676933) (lf 3342697)) (node (node (lf 1035927981128999074) (lf 16845832248) (lf 1035927981128999074) (lf 1035927981128999074)) (node (lf 128107132035209) (lf 8707908146763358076998) (lf 128107132035209) (lf 128107132035209)) (lf 8523735087) (lf 94568200896536))))))
set_option maxRecDepth 524288 in
private def p21154 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x34662d083a986fe01a41d4478b841e015c2cc878a8e17083c161870b1955345e0bc8d15807a027266dc57919b533b667686609a0b12346824d138aea021a688c5550c1534161bb820f0b363414687c2c119bd1d56394878f0eaa1302686c37f0b420fb41d44d0b839224323c5ccab0c4e193c3c586f29a1305ac04e4cfd80c233f2683c57719190e661be83989a0b333c1d04d038b7634062a2860a8d8b1e3c3624cff858207d2679c37d008e33ca67ec597199e32ae0e18caa99f7121c32f4cf981d604aa65dc5a106fe0fa465d4cf78aa2154c0124cf586ee0b142488cdf199f333c3964cf388760e5a16fc0590b2d0b6616c82df06751e2e38a878a9907098c64147718f221dc42a046798bde17cc33c8c828407072410147878f1e1e1a678c5a107be15e42df4cef8e3e01fa676c5470b7533ae0e180571957166465540878b8e17ca042c0850002021a674c2d30405339e1ba802d071d33962e3860a98c705b46314ce18b4615d46704cdb86fa336a64cc6cf0db11c7e64c871e99c700b42584cdb8096336a670c2270b75337e0e1859b03e931ce2d18c7299bb16743054cdb87ea0e6266cc59f0b75165e1bb859709160e8266bc36f0a5206ea5a0c77d0b6d0a4616082910e162d02381c00900321c0a66ac26104ae0cea669cc3f0e5533461548118999f1d943784c2f8ac616da24fc5a5185e199224dc49f093613ba258c3750ade11e41c744af895e137c258479b80ea1e6a666c47b071d32462c18c9099970df4381400380aa04ac001808299930b145a044918b2e12441d04cc7996e0164662c77d1987020c660c7650d6d32fe0b9806501390bae2d5806907550ba6174832905d532f62bb85be990307046404b4183862d0265dc4a3075532e6004814a987b070c10781f3193e020a5a0c59100ba07d21d2c37f07491e060e180eb02b20b040fa812b0dde1b263c086c8857301bc1d442b585720c8415a490d80ea30f2459c1370a4e12b2457c4a107490d36459890d069a22ba459c343067a0cfc459415182a22cfc0b18b8282a305840b38b40829b054400a814c8c8b191465c8b67042a2e1265cc21904362d7a322cacd1586085c55f463f900a0bfc48545f98c8a151c31f40b9803602e460e45f58bf215142fa46f78f0a1bda37dc71b0df532de2c785b6996b09041384c338b0e07920dec325063e148c0de420586d608123bfc7150efd198e2bf8c3283a30704018824f03a118b631686408cbf197c2a78662984b064c61284ee996716b4102453b86fa140c1cd45398a76135429c47098f1a1c22658c65d0cb60b842554caf85aa12aa0d4c191035132b6291853299570b0c0fa4ca9802e157a653c37700c20e82652c2b70621328e0258114994307242d4855e993f183c3594c9d81ee126c23a4c9b81021b8e3718c998f221ad264bc60f0eed32560408c938e521e3c35947978f2e1d263c6874899230df41fb80410731323e2af86710c6213ba646c59d0b751a7e00386e10f1e1a7a1c6c3750719322e3c7872899131374276843e990f07040e847f9858a1fe2317c6710c5d32161ba8567078e0e32372c6bd0dc9320e12c833a8c5f18bc2774c81851a15a401a81d298ff159c1e585b68e170c04375878f0e1531f6078811498f714a41b7868c826b0dac09a4c798cde149432c868a8243062c1b28121035d06c60c58369019e06c20ddc19303751a062848680823b19b433f86810c5a15f42af4117822e003408e4233838e00fc2c282a70466078a63bc04b07291a9635a86a3800e1a9435143ad80e60eb2365c78d0d950eb61bf84a70b560eb263ac579072531ce0e482d10456080a638c56903a131be0e485a3044e0802636c27b05c931ae02581188557160c026825b05560792386cc5b0e1931a600d814a98cf0d541ac81e498cb1e3c3bb4c6381e2053a347c66f0d1d1c3e3c0870e98b30dfc62c4c6187be315262fc5b718b61de262ec587009a0e5a62dc7910dc5316625183e3074d315e1f28c558b423122407c47b101d314e079833a8dd3012415681188d571aac37440a9832e02a23abc7810ead31461bf83a698930dfc1d4479b86fe314236bcc490dad1b6e35786da8e871e6c3a14c518b5e0ea2627c5ad040531360e48204989703c40a44c498f321d9a623c37f07591e260e485af04091af63c486bc8e7b1e6439e46c38f021b0a622c62d0c75310e2828355188319b43404c3f8f221c7a61ec5af04051d2e3cc874a98771b3c3b446af8d5e1d0a37ac7950de91ab6356874e986b064461a47258e4a1d9437340c58a16031261ac50d186930e62db8c378e3e1e443bc4c3586b606a2619c5c70be1170e2cf85b88b8317042a185c29863153c617c5550c0d30b62a185450c0d30ae2d2865c9853072c0e6833a984f1c64367c7950d9d309607b81ba8e0b1e543824c2387020e0c2774c2188de125260fc1890a02067a087c353021e069a60ec1a9034a0d4c08c431984e20c641634c1b860a061209ac193026a06ea3b7c5770b711c0e2c183988c1f1e3c375460d8c1a153430746b18d621c0a350c6a10ede15023cdc7850f350236182808d0272061237ec7990df930660788024982f064c0de47938f2a1e4a60ac71718271e6436b46dd8eda1b72062c191018a0d5c0d44c118aaa15340c981bb026e04d433041a78322069a04dc09b030d) (ReplayFast.packedGroup 6 0x2026e9c0f1054a04626e8c4a307ba30726e7c22d054e078a6e6c04d0731372e3be8cc1010137262158431093b127424b84ee968333045a04dc784da35aa6e2c1670109370e0ab80829b8315e41f887649b7f012c6654765808e1d926dec2211af936ee11a857b1b730a940f14db780ea31826d8c28f1b6136d60398c549b6715cc1c64d9d8b42367264fc595004e327a6d8c57103a534e62b98d389b5f15ec2dd4dad87e216f26d5c4130ba136a62d085bc9b4f1c9c35c80809b4b009c03e470d8e1a0c026d1c59503e536862ca8057193f09b40408c9f03e5367e1fd85c09b3b0f9415c45bf8b420fa42df4d9b875e17026ccc0711af9365e6ca87910a86078c0f0829b04aa0cec16681fc9b2b096c15081dc9b27095419d4d9180ce02726c7c037051a074a6c6c05d058234ca6c5cd6f0ef136262a18c488883030c2204d8780ca05c404e4237846e36160338d7c9b0715ec0f04d8188f60e3a6bfc573190e1c941c74d7d8b4634aa6bdc58703c535e62c381e09aef09740f04d7582b61e3c24687549ae716446b8cc770ad2317a6b7cc5b03a534360348d0c9adb15a42db4d6b8b22084c0f94d538d7e1c1c163444780ae084c696444188821364223438b806e0e2a692c5671a4a346a094c0eb02b204a23c7c05f0f1d343e13d82ae990b15342f74c318b4a30c25b1c59d16c52cde20e8c84964b2c946878b36871711ec1c54d0f88962d925b1c5750b752cde6a98b3707da2d8a59cc36d06752cde5928d0f00d22d946b58b370c3235a459c472980ba1ca26b5c06916ca113462385a716d535a62d38c469acf0dbc6b2c529182d358e2b385b69ac30aec0fa4d1b8066346a6afc56f071d357609283a09ab7138429b4cd38066163c68d8cd307413566281843f1aaf13842994d55844a019c61e4d53964a352c6874d518a4606e2687cd0f16c9352e0348c50837f14a40df4d39883e0e32693c5a70755333e6678c9c9a37107c6424d0f88962d8a682c57f072d33d605a8024986330c432d4cc78a46305a658c50706a606a2638c2bb0cc9069628381a4987b16a469546c38d86001a60ec5af07551e662d083aa8197032c35146798afa19e207bcc2301ed1e562d68cb08f23088c695478b80ae30f23c2c3c3198d1dd60c88c1c8ee7164469c470b80ae1c2a3b6c0611a091d961be8d4a8ec70efc69347618b3a346a3afc2c30f151ce60308cf489230ddc248471b80c2343a0e0c1c118e1067e0c4819e8cef19a433b41cf8382073a0e9c1c103a506860c481a0834706240d1419b8312066a0cec18903390e2e1ba838a8367062c0d941af831606ba0d6c18b035907de0e181f683e3070c0f843a186ee0e820f9c1c303e51a1e335868681df1c6c07746df8e361b7a36ac71b0da91c463b687108d4f1db435347158eda1ce235cc7150d711aa63b286a88e5b1d9439647378f0a1cda360c7950d811afe3ca86be8e671e5439947138f321c4a35dc7910d7515063ba85408ebb1dcc2a044d38ec6134a3adc75d09a51d663af84d28e271d6426947118ec2134a360c75b09a50c76389831c8d7f1c4418e40ef8d8203ba353c6bf01dd001e35380068d531aa40034d4f8b4e0e9266fc507195932760308cde85bf0f0416f42b986fe0ae2102c1c9040930ce0e38c3283a315b40e84c8187063272340c66d0d0106c628e81b098ef085c6404c7586fa31da155c1c7055531660398c5898cf071c633424986fa31d207cc19501f1072e0e582488d1319bc344468b8cde1a2a346c66f0d1907fe0e481fe882f0e0420b41a5832206920f2c1c703c9078e0e381e283bf071c0ef41e1838e07820fec1c903f90e561be839487370df41cd45d18ce6174233fc66d0cfd19f6336867c8cf719b433d43ab86fe0eaa23ac38308e907760e381dc8373064c0dc41bf832606fa0dbc193036d1a0e3368682872f0df41cb439386fa0e4a627c071189d34762d58d1c98e701c46394d4d80da31ba63cc36d18f131ee3378c7a8f1301d43c44c5d86fa31726a5c435072d08060128551040104b609680249a770f2c69d41f58b22070c64b81f499a303c46684d4980ce0724112820099ff134c18e8cff0ec133361e58ccc874f0dfc24383a69a8f01a46a2c5a718910bae1f5837f09420baa632c5c70bdd1bae2c786eb18ca32da679c57f19e533fe3b687128de71c543794729842233fa375c1c306ee1bac39481f507420aec243814e9a870dac1874d4185920cea69fc04107ee32fa69ec69d101934ee01b8c7f186e3332148c21105211d3e269874f092934e61088cab192f325c2db4c4f83920b846274d3783920b4c2d681fe9a57072410040b98a1602e2674c1c919d122be2d588ae8e8f1e543a34ccd86ea159c666490d844624323bfc0570b6e1dfc6964c27984e0dca3c7c3771a551ade3c786ea8c5f1df43b286b7010903de31784ef01ee11d21c7c375071d34d62b285b69a67070c0fa4cff8386164467f478f8f1e1acc0424d3184460b441874d2f8b4a3392659c07103920b84659490d83922432696c02902c6020a695c48d07411e36269874f8e9e1e343ae490d85a22432694c06f188d349e2b28cb699d316b46744d25986e32da3bfc77f0d71348e38f80829a2b05dc68a4d21840e170268fc6f30a821c543ba4cbb80e632ea68ec37f00e6129c1d5478180ba1e0268dc23d0b79)) (q (ReplayFast.packedGroup 6 0xfc47444a25941a058466186e6901f058c4074a0d8ae6363a505c6e10d8a04aa503c567071927e61ed8e8893a70f6c4e949f78b4e182a4e9c43318b9024e0228092937701244e24813809a2712361c0d501cd186e02586c282e305c44bf44e98b5233920bbc9fd043628420b8c9f7043228420a4c5a314dd024e2c0826703c100ee049803b19c227e201dc03b13fa081c1048148812700ec10389fd1422085c0a4403b840e1394274803b02aa05dc0be81711026024c0e48ce91d3e12b46708097183a295c4ef8a07141a27045008a1f00be3a5a049c8130076081c30d85750b82024c67b85ba9027022401d461b840e28940a4c81313ed00ee1038813007606540c989df00ca052c0a482d505a227dc30d8a24902700fc4e2461b8b82139427483ed080212a201dc03b0b8e0394505861b142d13762ba85f282b715d46d4403b93a6002401d803d007e010410384ed09ca1374072809101b210fc40985370b820c3c26789bb0b5633a40ad49bb823e0cb419982ed0b5e26ec52b8a0b140e267c5068a0100be1234669481393a600f401f8207064a0ccc513857d1949056e0ad8812944f0c9419985ef194a003c00886390621274e10389d3145233dc51685bb040e33dc6958a26945b06540cb8ea29453019c4e9820701161704513c9f7144b27e41068a1093772a14539844b1375274e10389c493871694305415b89d2139408f84ab1386274c512815b145208345494a2594e6083451349d3944a083453049c393a608344e149c584be383a409c4e909ca047c2558a37146228b44e2815b891a11ec0ad88129d671c7c6964dcf8b0a373a2dec5a10af608c42de46e38dc631da74cc5831d313ac6065807c9d5f15cc01c8c9b9936321a756c20b01013a760ca81971d393aae0388ea985a207f23aac06f0ea93a9e00480d48d8706540c88114820b1b0c0824ea58b4e3392750c41b0e2529be2ba85bc8edb0f043b64a5d82be12347014a5794ae3a841da83cb14dd295e52b8a61077e2972750cea114e53a8e2a4854b00493a162bf804107e63a1273fce7f14013a861d98a928f2f04043cb4cdd8b8e337274fc195032e0df402080249d3b071c01f80249d37168c2dd4e9987de0e4a115c5a304553a5e23d8596845708ac2dd4e158aea38542f946e58dca02ca738c0491ce13a562438e8c9d2716743034d6399821df46b14e8f8afe3a3a748c3ef08660e4a747c433010d3a3602c83a09d170ab408d4e898afe3a12743c58d0b6d35ae6b580809d0b10cc1cb4e83841e059c0414cf7832a065c67b45f78a9a17da6ffcdff03a13a061f18d449cff281c1da8a109cfb369c1c64cf9890e0aec02a815719f139ee25082e68eab065c0c980d4835b048c0d6459789161d542cb4e798b5e01d46954e77815e068273ac6730b9a13ba739c4f51c2d051661a80431ca505060a08145004939c61568e628c7318dc31c855e9cdf0dac2938147037539b62a785430c8139ae20684050b42311a734c527026e06e222ac4550d5e1d42733c527026e06ea0dbc36b028606da5f1cbe315fe0edc5fa479789f218d433b8797090939961ad867e890b11bc25c84849c8b14347224e538a1a394a731c58503c93986292868a9cbf11bc389494588f2251272ec4110e25396e283810e9cb3030461a4e578a0a395629085369ca70d6c0d3443786b630d421b86809ca3147c26285329c9f16b40ff4e4d80da07f2725c2410bbe02bc1294e499a3a30741724e0f8b020782706c3690c02147420880cf1c1d115e067827184e2383422b4deb8afa37ac2f946318c6211d2625c2d100e2312a36ec6dd04e11c0603881fc8dbb1b743804e478482094a722c35b1881390e04a8307030d39062be80869c7f1aa43ae4e0988d6382271ec0d90151389e28283590a420db4620868b0d1a17947134e3b88d6140c2994e39817a02dc0124e3784f60aca71ac4e1088538ce21f8e318afe0e62717c5050cfd38b620884249c57148429a4e298b5207fa712c3571c49389e2d2811c9c4b141c7034e238a3a033c0d94e21817e30d270fc51f098a14d270ec41108ad355e6ab84429c371b6c22b4e198a4604d2707ce0f08ad385e07e819e9c2b15342dc479d882210a2388c7110f39384e1cf8c0283470d1427b80af0206068a708c59d0b79383e36d81b29c1b1ac43a24e0b8e6e1b4a704c41709dd381e05f81a89c0b01240ee4b598a0e06a255ec07318a12aee5ac8abd00c2017c55d4abd96b22b7402e8abc96b3015402b805916b1380e02b83c10b36020c64983a09c0336c4147870c9bff1b8c0424c1980d630626fec59b03e535ae660877d1a691bfe2b4802b0d6a1acc62d860f0382074c6b5834504821bfa6fdc05701011bfe2c880571ad634cc13c83630d7e1bfc1384df98a421a2a6fbc06f1a89348e69184b0999b00a4696871f1999357e23f8d5e9beb1abc3ac47658b0e0fbc3b24df380da30f26f8c5910b6d37be2c88c7e9bdb121c1d24deb8aaa1902688c23b1b3d14fe2a78d1083e300a41e68d80825301140f040cb8d661b1430786b50386363416080eb0a7e07c406581289bd30a340e74dcd8b0e37326f3c57b046a32326ddc0491b7537960248585055a078a6f1c047072937861ee83989bbf00a40b087849bbb161c026839a9bb700b40414dd98aaa15143204dd7804e02026eac02700a6) (q (ReplayFast.packedGroup 6 0x386e0678e1a9dc301b46be4ca9843232a205cc19101710a5601a8294845715dc1154e73868e39ca37fc2130dfd1bae03086ea9c9301cc7244d37894634da75dc5ab0cc908060098009018d07260e482009d07160c1cd4e3f86c233a269bc073075534662d7855e99670ab46594bcd979a0e52496c80b15ce24b45814cb386aa1a0a602c329063e0ac25f9c42316312f9607a811497b3064c71f480b90162f941db8bf897a3202c573892d876a2bca405c3c3079e2f6215acc5d072631d42c182b49013193449844bd86820cfc41344b5896a202425d892c896b12f425a880a979b0134741427f8696346213ec2c3110d073613e833504fe3b42085c353039a0acc15881c7021508162d68cb30409075e0eb804e979709ec1b682e297930da443c45f78a8617da56ccd3715b20c3a59ccee116bd2bf649588bb1c0e20e2570cbf3180a0f0c57e4ad986da1a3a2bfc57f072520a601e8ebb01390d0e1a0833f068620a236bc6d7035d2b5e337827b16712b5656c8ae115ae083410c8ad495c32b6410d821115a92b5e56b821317912b6656c8ae10412085456a4ae197a2082c5704ad9979a2f2c1078ad89d070d44023804b1d053a5e13e810901f130a66148e9706753c262a785430c75334e0608cd29e0f203425e892e9e0b156c2a8866082370054004811a9e07156c2a486408bc70dbc2f14d8f815e177c6c74e419c1e3904722463d8b0a18f2512c02d14491a061b781910cde0d6c61486809a03167468045e3832619bc61485e28a2f07f475a807102fd0d9e1b38516991f16ac64746bf84820d1435f42518dea1afc14482509e030d6419d4efd8b0217ba095c6c902550b1e17982c68d0f24d477e89208bdb0d642f645178a2e1a1a77fc117167d3bf617889109df70f042cd878a8cb30db432c4ef98b42157a6c7ce470da6363a777ceef0da1304663d8ce11822270a139c57b03c509be139831704dd3a1e1a384fb0206067a1b2c3651d0d35ee0268d7a9dc33b845c24a5794ae0ada77bc5a90c0d094e19f82529deb002408a4ef380960aba75fcebf12693bc630e89909dbf15ec2bb82b48aab15542a686608be316042f846878c9a1a1a0a1c143027e0092560c96d12692afe5668ac1041a2afa340c50d0322391476f85c718f5178e28486810bc63b7a777c6cb02d104a67778129055d3bbe157858505653a46039814e9c7f09ec7484adb84822b6a33bc4fd0bb619da0f7c6d304a507b60f781ed1c7d3bb677489349dd710746d94adf8b56197256dc6010db91a96352808295ab2b6c56a821715bd3b367668ac316de084c5c24ee98d2e25ba76bc59d1dad3b8e27d8ee29dcf11245bf4ee589f60d04771c0ff033d3b861068b6e9dbf19b46708c7b0a521694761448581fe121276ec5510aae181a60fc34f183d3b6e1da8af09dab0d4476a4ed9991a16ec76bc59f0d1d3b560ed8577056105de0bb897e9da716b40368d2a9da311d42774ecf9d9e08541078b5c9d9f2b041048abe9d9b3b34108820f15993b365bb821b158133b62cf8cec9d97085c5ae4b2380da01c45914ec988ea39d2101c0670405308625c8c209d8f0d7c480496d8d3625b2762c27d01e20aba18cc52918f633840dd8c170bf6191c08f80c90631196632c868e8ba30d0419f882489db13b42e84ec39846047271ac32b04d107360e68e969acb135471a41338ce6091c19d412d826604b237bc36f01923592369c6f70da53b060388d2a822714a409a410b8216044c0124ebf92420bd440a4ebd8a86340275dc10900493a5e13e80248dbb06c41b486dc8caf195c74b4413882610540e54eb9808a360a46cc35f06ba23622a3c5470a861982741ce83056d3ade60a837285370d4414d8d929d6b019c0fe4ea399c2270c63d4e9f8a520dbc3474e978ca6157a6d5c2471b553a461b5833a9d131b7c2694d77808a35da743c1270a3206ba741c33104d11c5621486f98e2a1be2065c05d0195365e10f8d9699870ed4661480f879a203a73bc0571d0533361e58ccc9a4b0eec6924d998442366264fc05b193d02e600580b88ae3159474342958ae20a523cbc3490f2d06b628c81ac9c2f0d1c70b4def842237ba223c3d7088d37a601a8de89b5b15e46d64dc780ae371a69cc0311a7135fe01c8d7e9b0300dc6c040ef831a03ba353c18d0d4d0a460ac82909c0f0d2c6c741a1869e06826d9c0391b65052611381489bfb01846fe4ce3879a338a6afc0371abd312e0b68c4a86af0d5c7034e658a0a38aa6f0c04b1bc136561168d949ba301cc6e848af86fe22ba248c05f0921099e2c08266994b160c6524d79809a35e2707c50d1cc9307603a8c1c986701346194da98b4a19826c7c4ff1ced346627f8c271ced33de290836d0d150416050802f020933a628c8123035d3386294836f0d15134e20884f709a5068628081a099a7142c0d445ed8bda1a020dfc36f037d10e601f822f1389099e022826703c910b6216843909dd330e01685670f0a163c2b38cb7005a1de43bb8c3f19160e3c25c8e8c840b08140dd44558a2a11bc22a8492995300ac2b48784994b012c1cd4a9387f23462542c0390ae60e3a539c06501e205ac0a74a6f8b4e181a14ac29503a529862bf8e9094af08b41594a37858207d2518c06b01a91c962b980390e4928b601c8573190d28a600c8ca88e4b0e343928c86944f) (ReplayFast.packedGroup 6 0x1ada2fbc67309d60ce427184db14d629641bf8c8e8b631d7c4f189e50b622954001878b01e2081c51f85f70c5e158c2b285f1155118be01383c31be21e143be815502ce33043758dd500d626e22fbc75f13ca16c42fb862f02ce283a2fbcf1b0cda158c2b289b11552097421d85f68c5f081c3af89e313ca16c43c58a3f078618bc6f84a3f878628e40b38a3f004e268c12e8e71148218bc3b14a3f9472059c51f878504be15947388a408f17081c3c589c7005217c451f478b94ae0f0c78d8589040e19bc55d878b078600a44e889cf19fa27742d2844913b12aee52b8f1b0b1230ac0718aba98570f0c337878b8f0a1e2c2b186010c1a2b7e2f88aa694af059c0b089d0947f28e451e8167137f158c3c245b193c616c44fa8a3f089228d41f78dcc8b6327944f18f1b0b0e000c338866d0b621694252863b040e0c9c19a89bf14ae09d46194abb804e00a44cd49bf87863c6c2c480f102de37341f789bf151a2a3c2288565136e01ac37549bf878626fc3bb8d3514df112455549bf8c1e327422582bb0892053c03589be8b63278c1ce8f1b0b6619bc30685b094ab161c529c6710cda18ea4fac66f0c1927964f18587045e1d7c338866d1306279431d8f1b045e26542b28dcd00c20ebc1f787731316265c22485a5132527961178f1b040e26341df8cfd132e16944f249f1809a3a2a4f1cf1b045e278c4c489ef8b4e2796364899293c71d7c78d85f113c628cc53b80570ac6184453e85a513ca2a024f1cf1b0b0e0df433984eb0672138c26d81c7191e169c4f18aaf13d318445e149e39e36169c4f18aa7147e158c02b89e58dde1dca4f1c6110c322a241ed8dcc93930f5c73b475f8ebe08c4526475f8cde17c452786110c1a2942385c5fd11dd15c63378edc8923129c1d3c5ab0cb5000e197833505c608c40018a4d09222954338866f0be230ac1d38a4e895b164402b87770efa183c6458cc1193a0e8409286b6892308bc00189851456015c4f28231149a081c66486f10c1e33043bb8491095a0ebc1e78dcd148912b62b88a531ce227240148dc2892308c40018a4d040e08bc4c2825f149e12b41e18491148d12b63238f2909231ce41d3c61114a10796211838c800708c41178207000612b42488a3b13da015c2cc8ceb02ba1bc466089e314c600b404183af1e2a1c2c14283a704ea398c0f28aa30a8637b43af43a7801201244ea83a70f01278e1188a3b02ba09d461982850e15124600184910be2278c3088a3c93c717c4256820700ae33ac3788cc10c2227bc0ae870b050a278c35b8a6493c717c41038c3304ba36944d64491800612b4103858d0be227a451e89e3147e158c4fa85b70eee322c24889f093eb0f0c4f8c739146527a62f8858d00ae32ac307877713ea27c44f78c2f07861ce44f445f18ce619b42f849f580ae32ac3788cc102ba02140ae805719561bc466086b7075e0f0c79887391b9a299a39cc6730cde29ba256c231045e081c4c7898312fa12b436489930b4e262479587388d9319cc3368611132217c612f85f0895b081c664860f0eee08bc33986710cde071c78d89871e1e26241bf855f0b02264430886071325000e1188335065e0b8c11782070ce219bc00184ad15be265a256c37f0ce613ac338833909c6136c33781c7095a28ec4f18a4300aa05742d58c8f1e3619942c28a2f0942290435b8a390d921ad2256c057095a16ac55289f50e5205743788cc10d6e29ac04286ef875e373235bc3cf1bb512b602b837f0ce619c433781c71e36157c2b085850d6e1bbc55d8665094212b255dca3713e912b633884e30cde139c32e84ac8ddf1adc338866f13da2a945318aa302ba1994016808309421ad454a86c9987e338a35bc6710cde1adc5528a630cca0f342508a948d6f19c433783d7079e29ac52f84a10cc9000e1188335065e0b8c11782070d6e3c6c0018f150d920f0c1e78a588d9308bc795898880072aec338866f000619744cb40038d92000c67d46c98ce219bc32e89f480070b040ae80030e361ca453a40038ce219bc37786f10d9233040018083090e00b43328a6a99f719c43378f1e8d6f08bc55d8231066a0cbc17182070cde162435b8a3b1306278c5198a4307863c843598c8b19f60e82790c15d0786021235bc22f0462081c79085a5154a265c4fa8a8107861ca40ae86b69e4308bc55d8231066a0cbc17182070cde16c479082c112fa27b432f89e90786150c2c486710cda121c1d0872d0efa34d431d89f29e431624118822f040e34cc37786f10d9233043968f21090e3cbc53a89e91312057400183af079e3cc66e68a589e5f08bc1d083af1e560f0c796cdcd1e293cae1d7822f131e0ed46e689869e5328ac4f28a470e722952793c5871bc13c962518abc9e473c8c1dd83c714b13c8e53683b514b53c86337865e9e3f19745214f1d8b56129c3324f1b8ce619c40e3837d0b0e157a78cc58f0b2228ca78bca971d0a2a0a78aca7514c60edc4c74f138ace15945344f118a621272787c567076a32da786c57b0462097c0ef4b5d957e08641098b5c9ddf03fc7778ee295b7033c56d438f805a15ac1c74d0986a204cc305403d80ca00f46844f0b8462329a756c02b1d593ae612e8d78994f097475c459b8b36329a101c2bb04053bd65af8b6f04162b0a64cc0151de9307e60f8c99035d33a670b8c9919d1)))) (q (q (ReplayFast.packedGroup 6 0x11444d941dd85660ffc0ee42b38af60e7400184e309ce261c15989950b8216ec1fd859f131a12a44cb82e388f2122c4af42b38af6294a06dc0db075e0772094c00309d6136c2f88ca7088903a600184eb09b610fc049843c81b7284c06d80e907862602074c0e91411036e06d806301d20ebc07282b305c604a42bd8761066e0ec44db845115190cde4da845114cd0b8e1d18c5c82533c8c09442b381ca03a4159857b0b0e3c8c53a42b381d210e4072803f075e000c27584db03c209742218c5d1e46170453a41dd8006170206dc03f01d20ebc001809d01b60df42a4855103c603941d78327066a0f1479182b3197a29d4094ca6307622a1a06dc3af000600fc04e833709d60c9c19a849101b604a42cc82e31af504a6275833700060ebc01f849101b6006c04e80e9064e0cd40e383c51a2e05f42508e3902520772250c4eb066e38f424840db81c2036c0544491800600fc1d7833509ce071c0128491094116661d7800301d213ac26d83c51af2317406184430b82174c2cc85d714da0efc54345d787a20ee453a459994e22a541dd8f16894303a41d784eb09b610e407280df088631741e2c4a1078a29c41d88a82878b0f141d98a6c8943296452d83b914bd124665f8d1701f10b8e64882b281d303a40c683af05c6373453143a3800613ac26d88131d72110a171c0e9075e0b8a19cc0751d010b8e6e68739020b299c308849081d30dfc33984eb0ce20ce4271832f09b619bc19a81c706ea03a42b383cf05c61284647855f0b12169c082805100e601bc03483a312fa0bb44bc8983132e264c162826d0386235c46e81f70c06192468f410581d20f3c0e382e3075e0f2c1e381050ce219cc1bf89ef0abd15062f88990820b071c1bf8003066e13ac19a84e7007e078408280e515050ace68b817d05650b8e07483cb079e0ebc2c285810a86159c1ba82b91b120144039807500d225f44c1898d132226544bc85910e72264c2e2826d05c60b0c4cb42e38386189c16285410de607da074c18d075e0b8c4c780691b12000c0c682e3131e0ebc034803f06fe0cdc275833509ce071c25081e103c628ec0748a87078a2a54082ccbf1a2e03e40128e391c7903a60e18285013a05541ba833709d60cd427380db01c226f44d580a900b6009441480e901f227540828cbf08f62a520c6c1c70af60632171c3cd07920dd41d78003150e2a54171818f05862a8c552856f0c4e31644f680550bae342c51d82c50b321ce406e89bd1476070c3378aa104da07dc46e86ed0c061dc22ebc2c3065e0cd43cd82ec85c70ebc62c8a4d00060cbc19a89ed0bae28ec17182c1041e000c44345d79a1639ec60e45b180aa057435b458d986e357a253c40d18911286339867106fe346224fc9451329000e10e800284cf0ab41334003845a000a1d3c0491ba50b0e338866f05850e861da8d5e858716ac250865a83ab159c1e78ce6831f19c43368119854e18f2001c231031e04643af8003040e19cc338866f038e0e9c78d8a6306ea0e841bf855f0ac216042c281d5153e2a8c16184a70cb50b0e51d81c3065e19b419a82e5154a16641618ceb0c4e1bcc49188b50bae15021d0c23102320e9c78d8a3b045e081c53a8f1507420766338866f0cb6197424382bb03b10e9e0c78119046228ec02b875f0006081c3378589074216ac2d28a7515420e9c32f82bb1a661bc4660849f1356009c117820701020ebc796449f954229d406b845113790e9e24384a5152a059c7018451004e26f406b89aa874304641188a3b0ebe0cbc19a82e5154a0b0c336866f124a1a4449141d9999e166a0c7c119045e08c44c7418d8ce619c41bf8ef882331d7c001822f040e16c408c8983130e159c0c68989031e016c4bc83ad132e0b0c0ec8df1075e1b246fb899283b308bc4cb8591040e19c433687770f0e076424384a30c9e26343138d3b132a25ec2c286ea83b301cc11789ef188d063e117818d1312164410386710cde063c3bb860f195634cc4cb82bb1e39063e117818d131201cc2b38def131a128c0c789970ee60ebc3648d271325063e338866f074d063611782071e1e159c1da80610ee6265c2c8866f0eee183c6458d3307420aec243849f13261144224897901ba262a08cc5b10ebe000c08f82070cce04641bb858f00b20f0c502802d0ace330c78787790eee1df461f860f1916339c1c683a109ee11bc2088515031a1d6c356849519d627ea0c6c18d031e25cc0e186a8823316c43af8003040e071c08c8a2f14b2015c0ec8ceb0c1e1ddc2c683d507ae296c62c8a5e8b1b164461784918be229920ecca590ce219bc53585f7094e16ac68e85610cca0ebc6b041198ebe000c1038567079e1e2c2c68119187e1de42db8df11e320eb45214119840e000c3af878b0b1a0f3c2b3811919821df46f884908233081c001875f0f1616341e781190c5e07645208d5f138d07661e785670ce219bc02b81f50d6e0aec0b08a57139a129475d41198ace00b41e7820700061d7c3c5858d038e0124078849100ae27240fa86b70576055408c81d9141219cc275833909c6136c1bf8e91191e128c54e44918ce219bc5198491148516361e78567065e0cd4323858d05ca16dc3bc8777187e183c6758a33148201cc6718d5f1472271c25180f102de053a3c5c58514a51bae15686428c5f290c4ee805702c2) (q (ReplayFast.packedGroup 6 0xf452d86730ce2071c30a8a670b3a15c42af403d80c203a400180bf00be03842bd80bf007a0184074800314a619b408c40e1817e00f403080e9000619b40708585020a187c08cca8f08fe22942ed889a820b2a1c551841d08fe226a070c0bf0ad600f401b806101d20ddc06d80030ce619c4336866f038e0384543841d113e1ecc3d888a1071a17542af871d0c2a16243078aa10d4232842d28a3b154a192c64e40e1817e187c05f856b00c2036c0018d771352041408540bf80c203a4339866d017e3bf454440bf807a0184074878b01c204640c180bf153d060e339866d1df90466001841f113611fc5548a6f16c62a8a070c03d0f16036c6928f0f0b1a0382082cc3f0ef23c3a070c0031552024c4d8405f883a227201ec0e100c203a401e805f020a26a40018049023216c4544411980062712082c00300c2024c544806101d20e7406d80030cda35dc12e857b080e225c44885e110ed017e01e806100be037c4d4405f807a0184070805f1512108c082410b8066079202fc003137500f60708105083a107c02f803c817f15ec0018d771359017e02480030af635dc00189c5135900f620f841d0006036c05f810b11260e1c1c4803d00be26ac4bb80591b963c3a02fc003023100f600180db007a017c08cc0931429017e4d289ab00be2672085c41d083e02fc0018de5009201841ce80db0806101c0bc8119021631f406f89a5136226ac4ce856f00bf017c51b84490306268c6f989ae8307112c4cc410b8006379402484db021615241ab81e08233000c26d8e0506ae045a05fc0031bca01841ce80db0cda10f415285811c0a2aa44d68491080605ec05f811682170c9c26d808b021602d40d4410580060184074889c81c301844e780e101d2000c44e40e18006107420f89d70126266a030c78b0bee163c0828061096607741ce80db000619c4336866f038e3c4c0c18a690b6e1ddc3bd8c8b0e1e1e3c4f3811908fa272c0708409130e124416f8e8d050a0a945358487097229140fb83010a8631c208cc4b301b6000c08c41838bee04140308cc30b1e036c0c1847908f626544ed80e118fe27cc3bb8c8b0f1d060e08280031145046644980e50811041603084b303ba0e7406d80030ce219b40728409020a298c4c78059023216146f289d50c86203c0b1847b054e060c2cb8a4d154a083c6278a3a823307740828a6301ca0184259839d0812036c4a28aa2820b039408c8987042628bc22181048233076407286710cda0b8c08c85f100c212cc0ee839d01ca102406d866f05662aa44c884790426252451e84430bfa2a9a159c06109660774072839d08120c3419b82b313290cde06d84eb09b619b423c89470bba176c45e84a112790c3603084b303ba0e742048443061a1844555430d81b62512171c9850be2084c19b8a2b0c22110c52841d983ba0184259839d01ca102406d800309d6136c10d89870a8217c40ec85851bca35dc4bd844512ee11ec211893c83b3261c259839d0812127a070c03f064e136c0b58c7d01c206a2030c0db05c607642cc85f70c06297c5258a9d00c2086c108898d147216b46a4406194962a744ba85650b1e0e74338866709c619bc2738d350ef21ddc3be8c3f0c1e322c66083a1061a27444c684a900c21ca40fa859b13d60aec2438a728c07000c301866d0cde22ac34888a88c07180c1fe85f703b217c430e83368c5f1de43bb877d187e322c660830c8c07036c336866f129e253434989288bef077450945d781ca263a2d8c423113916663c58a1a861b163c0168ce70b623a341c6846f0a2a104427b874e85a701640148161010507de30786730ce219bc3d788990abe16b42d28a2f14ce18146fe41d985c6077406d818f03ee2a8c55882d314820c340ec85a50c2e2aaa186c21301ca26520fbc2e303ba07dc552861d0be22f0a169c6710cde16b4169865c83ef16640ee80db0ce619bc18681f70bee18242eb45f78b4a166406d81dd061a07dc2ebc61d0c2e2b7a0fbc66f14c627546af871d0c1e322c2eb85890b5a169451d8aa100c2166c24381f70cbd175e338866f0cb6197424382d30b3628ea186c1dd01b6000c338866f087a0a940bd8e050ac2150c2c0830d0cb60b4c24380e50bae298c4c78a9f147600b42cd872b187e09741c684231355175e77885d70c3a28f22ebc21303b1166617181dd073a036c001867109c619bc2738a9514be2a742c7818f153616644e8843d0a86196c657865c8b330e7433884e70cde138c3ca8a3900c2357c38e860f1916166c2438c310cbe2a640fbc2bb0c0207da254c7951471124644b88930c6a22021e2c02d01010b8e17181dd0922298c54a8aa10be22a7c2218a3b09520ff44c7802d0ad6036c2cc85db0cea0e34551871d031e183c1e28a4c8b3319b433789710d2e1a54236893689532a7c06d866d129a036c27584db0cde1a442ee85db1182250c250c25d0889124617189f50c3a2b7a221c6730cde3bda171c61705c510f60248db8866f293c10d899085c7077430985f1153d0ace1098a4083bb0acc1fd857b000617c42dd859f14a6077427384e3073a12a45548a65152e0b8c5e141dd85660fec2bd81dd0be2000c64685bb0b3e184c19b43c5841e33aa19bc0db0006299c54c8aa7155e00b42b582df0e5630fc2588d81155637944ec42b381ba000c2bd8e111432) (ReplayFast.packedGroup 6 0x14da2a0c36d0d19142e285837f06fa15442a485bb080e11b4234c4690fc1142e1bf837d08d21f84236823b080d13d65bd8bc504da2cd2275c7a10f52048c3ed44e788a22cb2226c47b089a1124267c44b166512c65d88ba7095311245e2444d88f60dfc5ce8b2b089a2e9221fc0c3087d09f613e87e6894f1edc3f6864d0fb512861b581ba893f1e3461044919d6e38fa1c0c41f083a2c72060c38106fa0302247c46b1cad0b8e17187e6891b2e3c5f98bac89170dfc1be8a13140a0ed4504447f8696363a060c50b018111ee2ab85510c1511a634e87c4874713d41d1423384660dfc1be8b8f173a0ed45d5445387862b92222c39f08a507de1d784cf03ed110e1ac8c40874714b461d8e7287430da4674438986be0dca1c1c241019e1b72060c0c1087d0d5e22f879c866f342434743358a3a062c2378e891c7d0c9e1b78e66861b2dfc56183c317090c061db8acc85d73b3c77a42e58daa134a171c69b0f89026617185510a920dfc1be80990b710ace282866d07020e0c159409988da026420242b383260aca171c37f06fa0b8c236840285c707dc3dd82e31cca1a5c3e842e383ee1eec34d87cc84fb1a443f641f783ee09f2159c52309dd07de072837d06fe0acc0fb82df90160f041eb83cd17b50b161d983bf15d10ace1be837f075e15442a482b317a216e458142b38a9215441d7837f058a0ecc15942c58a9215441d7837d15ce0dfc57183bf0b722ba2161c3cb15e90ace1e585b915e909f61bf81f7003d08ce1bf837d04662e341dd8b9284670ec41e38ba083ef0ebc2a885490b7107961e78eda83bb10845ca4099813216ea0e4c3cf0ace18ba0c7c3ff0b8106361668d408307150c2a685f28253040407e88208233220c40e80ff0fed042e0338d14820b014c1ea808081d3183c6458d5d1a65036e02c802b193502fe2b5810a803f007c5d98ba907762e7a049c5b5109901860308b4f091e2e9a030c48d09162d5a01fc0eb0d3d007e00f8bab077e2e7200fc3d107722e82001c003003d00f61f88dcc8007000c6e684691bb9007e00183a31bb9000e001803d1cf2024c01e818d007e01e400f80db038e01845318a3b005a15ac20e81c300ae0e3438e87270d7202041078a4d031e2a8c0828aa101d2165405f410586fe19cc338866f0b4e30b42af40e9937a113455040bf94c615ac1ba845b00de1ce455085c50d42189c55285ab0586129a030c061012700f40c6837f007e036c3398671038e04645328a9f005a024c55385a70abe161455480bf147a164410980571ad502fe08c803d01262a9c00181048127046400f803d031a186454f403d803e116c074803d0126060c53b4093807a29640498a75003e116c01f8079080e03a406d80030ce619bc20e8891042628cc77b861114f9024e01e8092807f00fc01e818d0127007c22d80e90ce619bc0c18a770c2a077201fc01f007a00fc53a81190c3e29da01fc01f08b603a40e481e5007e060c4c8403f823202fc0498129007e046454b81c70ce219cc1bf8aa70b4e157c2c28aa908f2007c22d80e9083e254208cc01f08b60462094c37f0ce619c40e38a6514ce16042d3855e8127186400f403f807e007c22d80e901b6000c197833507d60bac0948093197e342c20f89e1123227ec1628a228127000c50a8093134107960e4801f08b603a40c18a9e83930184509412980d20fac175809d197e05f4173410580ea30f2030c61f003f00f403081e5003e175c0c681f6803f0794082803d01b6000c1198a5914ea0dd42b5857b003e36ec0c789cd14fe357c38e85bb0b1216742cf85a314fa2a0451985c50c4e070c350401f807a000c1978335148e007c2cf85a3150228cc172820f04f9007e01e8a470af604143398671038e157c00f857b007a296400181291aee1ecc21189a6803f000c0e386710ce615ec2af80110046007c514803d041e07245194233820a06340f287390c262a820fbc0e51311079630e810483bb3a4c53e41d9896230dc63f41058be22852030c0e900c2060c5444061807a29b40c68a8703ee00f439c8a6c80bf176c022c5dd118900f6001806101d204140c181e5007a26a402281e10cde035c4db8451185a2a3201ec06101d200f402f810503b22a1c0ee818303ca2a2400186730cde08cc70282a51492084451a86111dee2a32119c423151e19b44e7847f118617744a941e580c204140ec8a87151207940fbc61115190796082806103ca09744d441e5820a0184544824b00be07645438567007a036c339866f0066108c08587211dee1af451a82131316036407089b683bb19cc3378183151218445468ef7146a084c108898b046629220ecc06101d2060c2bd810500be018407480db000619cc33881c71512076454685930b8a07742af859f0b462a4451a81e5194e26a20f2c1c30ad60ddc337842302161c7464586a10b3619244ae41dd820a018454481d9151a017c2bd80e9000619bc6bb89a9084617f43ea41d98ce616743378606820b27d4082411981d2060a082c4491431038605080b2817f037c4d6405f80c203a4339866d017e298c2bd805f017e298c0308a5b0ce619bc30a8e9314cd02fe0308a5b007a000c224844b14ce26d46f98a2f042603644c3405f8bde299201ec061007a03a4339866d00be3bf4532405f80be018401e8a630c3e296a02fc57b00c2))) (q (ReplayFast.packedGroup 6 0x1f60148053040e08ec1138b8b16f61bcc03e80cb16ae32ec29ec44b174d0a361fa8b351b8234445908b8b005e063c56986f30a7a081c118822716da0a340e7453d8af21caa1f8c03d07e22b4c1fccb3515262e9c2bc83f90ec21b721f8cbb7007a2cd45a3807900a600a40b1855707e2081c11d8231044e2e2c5b6828d039e2ec41e9807f08961ad45d38c5b07be074c2b686e501cd073e5bd8b3500a63704590807d0d6a1acc62d860f039e074c0e8824b0a7a2f0c0f98e8f09e90fc659a85790cba0fc4395ce1119e21c7e5e286ff88a22e9a32ecb351762112c37f4557968e2edc01e8b350012155c5ab8073174e1974139870b8af20fc470886dd88a22f1232ec3c100a6081c11d82311a5a112c5c58b6d0d6a2ec462d8dc1144e37a4590824f1785155e5a38bb702c600a401e8b3500a601e408f81810aae081c11d822717163ac45bd455780f22edc0ad8b6d0aae2dec03b820b0b420f7c3fd8dad07a62ec22abcb350b4601d46d68421974e09ce2258bb082b701e4785815b00ee168c6d680e682b70f7c6e6403d968e00f4035806300de01b45ab8ad3174e2dec0ab80290e1a2db41398bb70cba0f0436e8c930b3500f60ad8b6d007a2edc139c3f50462170201eca23143e056c5b68c61174e36f45bd804d168e0364569802902c60f0411889c51e16360c1398bc31642092c12d82550dba1ad435986bb1916166c030803d17621084059809f01aa06d42ab46dd80ae01fa0adcb4702b635345bd415b81b22b4c105871f174e0f7c3cc8df71b3a121c5e28bb10b2a18545e1815b04762e2c385878107a61b745ab471f8e1e03745d8470f81b22b4c10583bd01ae0b8c2248b210d6a2f1462d8cdd03a22f0a386c0d915a6082c0158579001201ac0378b57174e29745db83f507311c2e06c8ad30056082c02b86f301061acc64584870b361bfe6308ba68de7059c0b08bb719b62d1a375c295178d122e0648a1d1442036456983d50c32122a372ccf317851b762518bb68daf086c569469f8d3e2e2a36ac3eb07fa1b261908ba68d3f085c5b6843917861a4e6aa86738c222f121f3c5b307ce039420143e787ce2ec43398b7b041a2db421c86758c3e2f0a339cd550ce318645e2466781be2c82332c21716d91976035806f00c115d62bb85750cf51326277849d0a5e1322324c02d079a348a217c00d0012053a1d3c21b1bbd0b1602e8648829713ec0a5422987820b120f2c3c703c9042e114810a82db05b41d3418f847a063a052c42f0149179e2f38daa868b0f9c6a3431986c60c62128c34504a107b60e181ec8cb719b4761464b80ae1bfa324c211146d0cce2bf8bcc839b0ccc0e6429b80060a6a31cc0031b2d15761b08bc88ab319b478045538c961f02010c0310dca321a00ec46d098e32b200bc5730b3d003e3e0869d0fba1a5c3f485211cae3994324846d0f92154c2a5846d0b72141400b8c49001e157c1cb801d0ab2105c3368e7f0c721264010855d1da1195e1a084ff033d12461b084908c9f130c29c464b8d361f8a324c5590aa6182c34446438a06355a31ecb5d157e2ddc1058b668c73156400e852f1c1100062b48df103ea1de40008d6e8c5f0a3463b81650e190b1e13c82c68c4f117c70e4613858a2b8a096c013001204b227cc66909f21b02303c5230abd11661cf84588c0730540d8412d8a4604b406981b88bef195432884dc8be30e1421245ef8a4a1a222f0c3550cfd164e29085050d16164c34645d79c3606c22eac5071c5516c623685388b5b0f2417345a98a4218322cfc02d0792015c73e45998146010c0084597982e0c7c0d445938b4a31042e3811c8b1b055c1be458580de31422b8c0531b49157e281846b0a6d144e28986d70a59156e2d4818d03fd02962e480a5082d00460088c188aaf004461441438022050a096c0110259154600886568a93004474e414180220502285c0110c7113ae0088e3889cf0044713411d8022047226ec0110abd0096008802489630f2477544a78b22015c2b482150056129c69984b101060bcc6c58df0896315a45a044a78b2215a410a8c968917015c37f82e288f705bc25183dd099911a610e8e78889b3acc0f8437f80ce089468b437d80560154041433182ce3bea173cd390e3e375a171c0571d590ace1eb889484fb19c433685830c7508ce30085fd11fd07de300870a834f03d4612831f034d067600881450281052e07f819c82530cc419182ae8177004405d8cf482332d345618157167d03063fe888505f6223a04cc1290231008e0068cb8802311a43e280110d2e1fb2008c0990022131423d85210b0900662908688802300443e580190fc202642a880110a9216e41bf837d091608cc73f85310a5e308a00cc52b03ee1f2c008c2e30022030404c846d09860acc00c80d9089900660118019029613ac5a840c180221f84072846308f60dfc5d78b9d01b2139a008c46908da09f41bf837d080e142c2ab80111c4a030426e8e44802314142a8855b0132130c72b865b00460064159814b06fe0df420383af00220454173867f1e0612c425382e904f636f415744b188f60dfc258432188922ec2173c5510ab6196c2a4837f00220df4190831f18ce0b9c2538ba717362b4c5b68b8b168e016410a8a2484fb11ec04c84c30ae209f42c2c68d0d120db478245718a4209f226dc4db09c6) (q (ReplayFast.packedGroup 6 0x2f0c065803f086a10ac21880f501e22c842648b5703a237fc5d380e90dc1015601e8029143e288c11c8ad307ae0f0c1ea8bb7174e2ec40bd803f18ea03d42158431099100f601e8ad300aa2dec03183c300f9018e01a889480ab00f4569802b006a00a46df8bc70aca015c02a815502f62edc1eb8cc51be1015601e8ad3006a01541598bb680ab015401e8ad30052012c50f8a2318ea0e642a1806307860f545d38bb11b920eaa031c029009638c45e18c75007a2b4c02b8591006a287c51187fb019600fc21a842b086203d459084c903a22e9c37080e901e22d5a02ac029009600546358c75022a0a8c669403f809631ac63a8115054610d421881a8807b00a468a8063051900d60148207006a2e2c0178b6d04320834569810b16f500be2c3843c805300f45de802f171601540148035842e0142014c035174e015401f8b5700d200bc5c5803d177a2d1c0148bc7074e0a445698b7b1aaa2f1407283208053015401a8ba7005e2e2c014803d177a2d1c6488ad31b9a0f0c16986e316d90156014803d177a0fbc155403f805e2e2c01e8bbd00d20154332803e80d300f45de856900a100fe01a8ba7005e2e2c014803d177a2d1c02a8b6d18ee1b9c660803f178e324456983c305a500fe0178b8b007a2ef45a3805516da31dc62d8779006a2e9c01f83a71a6a2b4c1dd855680ab00d45d3802f171600a401e8bbd168e0e9c569822f1a7d00d601483dd006a01466e68b6c806b00a41ee802f171600f45de8b47006a085c0288ad319222f1c02a8b57052205645bd8e010b5e089410140559a6e03942d386711761014601f802f171600f45de805116f61084253405180520f743cd403f805e2e2c014803d177a2d1c2c785910b162e9c5bd8bc507ba11a46e88c1d1aaa2db45ab848715a61e2463b805502ae03ac15d8a0a805f00f45de802f0b1e15845d3402f943e288c0178b7b044600fc5b6804d0b0e3654234863903c22e9c0368255166a011e2ad86dc807f00a40178b7b0446011c5698051187a2f1401f83dd07de1b2201fc02f16f6088c014804715a6014461e8bc5007a2ef410c803f164233cc4f44051807a2ef410c8b47005201b403a8071166a2e9c5ab83c3089616345d886b507de316c38186ea808f01041fb817d1b2100fe0178b7b044600a45a3803f178e32445698047013a16346ea8b5716463aa2023c03d177a2d1c02383d50d8e2ec462d853c807f00bc5bd8223005200f45de8b47052a1b84362803f008e2b4c0208068808f0ebc11183c3174e24346858c1d19f22d5a01fcb47052a316c3bc803d1ada2ef2017c051008e2c840e1802f16da00f45de820d0ac600fc56980571bae027601e8bbd0d6a316c29e82aa80a3070c0178b6d007a2ef41068563007e2b4c02b8029143a28840288b21013a2f1c2c1839907ba0fbc5d38bb10892112c3258dd6813b00f45de820d0ad202745a34051805e2db401e8bbd041a158c2b48b4700a22f1c04ecc5f0529014601e8bbd0052160c1cd8399086a0f745d88ba709161ce201fcb47006a00a402083f7192208e406c817d1a7e027406f87ad178e2cd45ab805116420a54050803e8ac700bc5b68029007a2ef42108ad3008208e40344421875e00f45de820d03ce00a402b83c307aa2e9c5d884210012011c7408b210a7a1b8430781f301ba13d229ec02903a229845e1444781c62c82210c9f9178600f45de86730b4e182c2a28398805f1bbc0174069875e05f404e80e500d22ec41dd8ba6805f01341168029007a2ef4017821315a60fdc06c817d013a0a360728b3500d21082017c04d0b0e08b44e28bc31aee2c846e78bc7007a2ef45a3802f051a2b4a017c56500ae00bc6e585b6805300f45de8b47176e14f456983d700522e9c2238b8b0ac2158c5b6804d1b9e11a45e38b7b0aca084c3bf4563807a2ef40148ba7088e2e2c2b08bb70a7a2b4c1eb8b470ad208642b1877f16f5158e01e8bbd0a7a2b4c10c8029174e111c5c58b47176e058c1eb890d00ea088c0c08c3d0ff62f141ed8619176115862c8858b16f62f1403a847d844630f2223c029174e00f45de8bb70a7a2b4c1eb8b470436111c5b684a70c5e2dec15d8788888f00f45de8bb70a7a2b4c10d8029174e0f5c5a3846916f616442238cc10efa30bc5e189d30557188c5d84029968e2edc29e8ad302c600f45de83d700520e742c7847d1716061c10d82d31ae21acc3c28b6d0c1e322c2b085650ac63a345e38bc3090e0184155881304be08745bd8c9d1bfa0aec300814d178a171c331860d0bc617ca23ec03d177a163c5a38bb70a7a2b4c0b183d70052287c32e8b6d009a373c5e3856508fa1e146ba821316ae2dec03886388cbb058c654453d976e14f45b686f3174e00f45de858f0cba15a45a3871f0e562e2c3af872d0efa16dc1068b7b1aaa2f1430c861117623a145e1475f807a2ef42c780410f1e2d5c6c383f30e9f03645d8873988962cd2395c2171ae11c7e10382391ae22e2a379cbb70a7a2db432e803d177a2d1c3798207044a08e45bd8d7317151bce5db853d16da00f45de865d07c2225410686e58f362dea32ec03d177a0f442abc0e5176114f621c8bc3007a0fc65de828d81ca032e30f8bb080fb1e6c5d3403d807a2cd42bc83f107ea01f45698a930ec21c7a03ecb47007a0fc41468bb1166a01f429e85790b7d) (ReplayFast.packedGroup 6 0x30fc62d860f191636cc5428a2d03a636c427b824b050e0a2c01e8bb100c236745d38dfd193a166c12082bf08de14542088cfe80c32f1c2bb824b002a2e6c6d984190c1e00a40288087178602fc223405588e603bc269405196f62f1427a8da2807b00545cd8db3083200a45bd8057005a0b9c2588b211786344c01bc0d7178a368459a403580522dec02b8015173600c410783c4806300a45bd820f002a2e6c01683af076e0f345d38bb70b4232ec5ab876f02ba0b047008bc68053089c0148051007a2b4c00a8b9b00622d1c01b85a31a9a2cd402980550d6a30fc62d8035171601846d78b6c80c3085450640559b3601fa028c03d15a600c45a3816102ae2e2c6398b56807b00545cd8031168e00dc11b8b6d01be2c846a68b350142063c5d8841f1aaa2f1401e80b3049e2f0c0a483ed0dfd00f635e87210c2a34e45e183af029100c601480310b4601441fd83e5007a2eda028c0511b3e2eda028c031090e30742d1803d9d820182018c031005200f456983ff021500f600a8b9b18e62d5c01a87230eae367c1158bb7178e0f340af8479098100d600a8b9b1b3e08ac5db8ce3178d00a65d88ee11cf200a2018c5c1006239e45d340319b0a2b4c5c585a3073a3b846be8ec103fe2cd45ab81b702ba09cc1fd8185095e200406787f280531ce45d3401580522ef400a8ad301b20fe2017c23d15a500a600a8ad300620fcc5d8802900572e9c22580d9166900a600a8ad315260f840188bbc802b00545de802f16ae00a45d3807318c100a60148015177a00ac5b68dbb1716012c0178b571b322dec10780570386336c5db8167038e03ec50e8a2106ee0f0401a8b350b320044590809f004e021435283311c061ad435984890d76183c64e82bf057a1a9c6ee8419016202cc1a58241063900d60158b6d002a2ef42288bc50b3a08c401a402f805200545de8cdb176e00ac5b68dbb1716047c0178ba70eda2dec6de822100da056a017c029002a2ef42bc804b07be0e62015c029002a2ef466d8bb7005e2e9c1ef8db716f636d45ab815f00561c3462a402b805200545de802f174e36dc5bd820b07be36fc5e385a1005600f45d88dad039e08ec1478b8a807b00a400a8bbd005e2e9c6db8b7b00ae082c1ef8dbf178e00ac66d8bb707a6020c35a8c5b19e236c411d8b8a805f00545de802f040e082c5bd8d4d0b462cd401acdad04e500be00a8bbd005e2dec6a68b3508962ec4113870a805f00a400a8bbd19b62edc1e0804b005e2ec46e08a2716422f0c2b6824f01b500be00a8bbd08961c3c59a4015805200c41d7802f16f600f45d3858f002a32945e3803507de2edc0288b6d043232a43b1816702be1ddc5c58b57191601c41688e9518c5014600a8ddc806b01445d84015805e2dec01e8ba7002a00d45d84051805e2dec01e8ba7006b112c59a806d0069005601883af00520fbc21a8433176e2c845e1801516da08646ff815502be01945ab4015886210d401883ef072200bc5bd80790052012c01a8051002a01c40c28775022900be01883af005216441098055005e1ad43598c5b191601a403183ef07b610d42198bb7174e2c845e1878f03a22d5c0b68b6c80c700c4034839100aa00a403e806316d901f65d8806900f2122c30f8bc30876039a034c02f19821df41098031075e00a46528bc70aca37c2017c031075e00bc1718b6c80cb03c4025843508621dd463e402f80aa00bc0144063845a10f202ac21300620ebc0148b8b094e2db40e3806300aa2c8412e8e71178e15941628b570b32038c59a83af1762112c0428ba702ce0f745db40638b2200c41d780290d663304307877d0e5234d45ab8bc701e2329473880c513e1015602b83af1bad014610f843c806b00a40258a1f006a086c10c8b8b0c722db201ac03d174e00c402a8bc508fa2e2c0288bb707de00d202ac03d174e163c01883af0052012c50f8055176e01445c582230c722db47548b5702be1e3c649837c80ab00c41f7832080a300a40b38ca916da161c10e8d7713762c845e18027137d00f601883db176200f4338403f840e30f201ec03107b600d65d884e90ce900c6014804b1b7e2f1c2b28035007a00fc0188ad31b9a2db40158db118b61de47188bc30c222f140288cb7174e01d46a2405187ae0f0c1ea8bb7174e0ce45d8403180a201545db803f007a00d40148dbf178e018c0148dbf178e36c4018866680c7316c3bc876300f9015601f837f005100fe0148dbf178e00f42b28b7b1b9a2db401f82c5094e2d5c569816b00a900fe014803f1b9a2db45bd803d006a36fc5e3806315a60f0c0158ba71b6211ec3708b570c1e1ca2031cb7b005200fc6e68b6d009638c45e1803d006a05e402a8b570e521bb462d81d10ccd015602583990a9603c40328055004900fe5db803f07ae0efc1e88ad3174e2ec474283450ce62f0a01fc03d005236fc5bd8591178e00d469a88950ef21df462d8cc1007e2b4c11780df16da2c840188db0807f37145db403d80522e2c01e8b6d005f08b4017403d971600f401f822316f501560258c75017231f201fcb8b00aa00f401a80291b7e2f1c2b28a1d1442164411c8ad30056015c01f8bb71be207d43bc87770efa316c3078cc10382074c0f9808305120a4c1b1824102be354a01fc03d04722b4c02b859100aa00d4014804b143e288c0bd8c751c62))))) (q (q (q (ReplayFast.packedGroup 6 0x3e007812c8107003c2fb407f801e164a03ec00f033901d600780ba80db003c0a14069801e1542033c00f0cb50196007814080c7003c2854061801e13aa02dc00f09cd0156007811c80a3003c26e4025801e0092024c6050705011e2838e5080870d54320403f86a6334a007c00f0aa500e619684e50d1900de1c08b16804302840104035891a0e040ee403186a22b5a017cc8109dd00ae2848682805338a47278688802b0b7416b833a802300445de8015173600a41e78ad3078e155a014c011177a0aac00a8b9b005600445de856700622e9c2c78c39005e2b4c0188ba700b200ac00a8b9b005a00d4041815500222ef4661858f005210242b38a1d1442075450384f70b6e1ddc0e4841119162e2c746848708de14543ad86ad092a047c2568123024a2dec11184cb0a5e21342508886806b00445de8031174e163c00a8b9b0056358a018c015173600bc569802d005600a40088bbd07c62edc01885890b22162c2b08b7b178a2e2c03a8d2b09d2059c10e8bc316da037459a80530d6e1ad461f8c5b140e177c5164031809200a41f18bb700222ef40158015173600bc569802d03b22f1c2b38b41005e2b4c0158011177a00545cd8053199a2d1c6ea86b7164205540b3815f00862e2c6688b56805f155c0088623177900ae0158bc3006200bc5694031806a2dec1038011177a287c511821b04322e2c0188b6c805f00ac5e18029005e2f140088bbd002a1b541f34035802200d45de402f80222ef40178b7b006b084c1068ad308722db2017c20700222ef450f8a23006a00c46aa8b6d04322b4a015c029002a00445de802f16f6084c56983e707d60ff4015402f80222ef40178b6d04321a4c569402f840e00445de802f187a19ca01ac011177a2e2c34f86d6805f081c0088bbd143e288c009800900da019c03a8b3515a62e9c10d8b8b1b2a00bc12a8046805f36540f085430a8a07fc0e5818c805300a4569802f1446287c1038011177a086c5c5821316f608645b68031178618445e2803f1c52002413b82c9059a36546c940318b02097c4e281df0016002415087910a9a072c0c681fc805f00c400a8b9b00522b4c0168011177a1df4660802f164200d45d8810500a900d6223802f802a2e6c0148ad3005a1df4660802f174e375459a82b90b5e37ec5bd402f802a2e6c0148ad300222ef46618f0f005e2eda018c015173600445de8567196e16dc5d38011177a1644372402f8b1e01643bb877d1916330474686b7090e05542664029805e00a45d3402f8dca00bc5b6803108722f0a018c01107e100be0088bbd041a00c43bc802e806300a45d38015173600e40088bbd041a30fc62d8a070382106412580310eee183c01a8bc3030600dc5d88d1b0ccd00de0f3834505722cd402d8050806b00445de8015173600e461f8b370aad00c60088bbd005f00545cd85671be100a6072874e80230044569802907fe0fb4015c02b176100a62e0802f002300545cd8011171600a41e683c900622eda014c011171600a45bd8015173600d401b8061168e018c6f38b6c80c7015c2b9820b0899018601b803500222e2c0148b7b1b762db4030823b1a0d018600a8b9b178e338c39386b905c500de01a8011171600a45bd8057002a2e6c01b8bc300c2018c6dd854b0aee2db45e3820b08f2338c3248d7f0e3a057c127860f16ae2c842cc805080c72f1401b8bc30b8a00545cd856b00522dec2ca803500222e2c02b802d03860dd450e8a2100c236ec5b6820b00c62f1c23c8ce30c9235fc38e872702be183c35086ab03e634cc31581d304d61afc38382c680c700445c580610476018c2a785ba80c70aa4320406180522dec01a8015173600dc5e1856b168e07c402b802d02c633ba01bc03500222e2c0148b7b00ae00545cd802d006e082c5b68dbb1e1a2d1c1538163178e33bc6af4037806a00445c5802916f6015c00a8b9b006e2db46dd8b47089a15bc5e382a71e1900de0148b7b178a00dc5d880e31642327c024c0dd166900de0148b7b00ae00545cd802d05ce368402a8b20806b00445c5802916f6015c00a8b9b005a2edc01a8b6d041634445d882e71642012401b405581ae2cd2024c011171608ec01ec59d1a0500d60088b8b176e15ec11a85bf174e00445c582350af634445d88c8d095100c66888bb0802300a45bd8057002a2e6c0168a1d1442083c0188b6d006a004437686f1187e33043968e7701062edc0aa816102ba2d1c5ab80f119761ba45d38bc70b3615bc28a838d19ce104427b8477093d00d60188b6d002a2e6c1d783b70b7a2e9a008c02916f6083c02b8015173600b46d3803116da00545cd802d00222e9c01a8b57197601cc5db8c5719c62ec45e3803d0ad62f0c78682ad168e0e2c785841f164100f600a8b9b071a360420e841f168e2f0c1338b20806b00c45b6802916f6083c00a8b9b1b1a16545e28cdd178602fc7858b20802300a45bd820f00ae00545cd802d192a00a45bd820f193a0af46fe871b00622db42cd8011178633743008bc48023145402b8015173600b40e18a1d144215ac1c7838d08de13dc20880110eb61ad43568e7709290046208851516ae071c00a8b9b06ea2874510846f070e13dc3ad86ad092a36045a3805500921a8c04f80cd00222cd2018c02916f6083c02b8015173600b450e8a210ae600c401a86b50d66) (ReplayFast.packedGroup 6 0x7a40f581b6825b24d4096896c8113022401241618a520dbc608412d825a25bc1208161038e0a4c43881451221071e48082850d0e0a4c4388921064e359c4b480c90a2a071c3a087450e121ac40f641618482044c1498870826b033c0e3412d8482117c208812d1206233c19f85df026a211427f80af02c210a209ac5df186a02ac4b18e4709ee1c52096c45f08220a5429483270d02359c09a80c911b204b4466834109fe06241938411015e177c1ab87310e761bec723825311f60c6c14788f6825b2104412882d0a2a04b214ac8cd1202088c438411182120444012410f8a1a043c7228deb1c1d0a4e0ce8900852305b4466428f8a2a397a063c0c701cd0a36346868b0a7e16944e18661093239d203fc35500fd0a2e28a841108ba111205ac5270169088e22f851d04450a261878164846f13e411b42879d0e0be4613416d89fe177c0578e071c160d5a0a2c36f18f633840c9814502d90906120881484e701a4347426784f60ada0f7c34b03dd090611e805b10221ffc13382411005099e282866d03220d6c1338521018a383c722857d0be6171c2e4801909de155424c8e6484d33774134405b80b6099a135c92d05be184a133c80d0d2e206202dc23d06b21414620825f0cfe395c7328a610bca15f402d827508da03946cf830f099a191404181e50ff5090623f87f0847b205c34d880c814b08b434e80a48473305419f83888297014c75740a5847202940fe868103e902960528467107213cc25a89310a1e14b43b387690d9e1d1c0a5892e8473217c27980a508ce24c425d81230a260da447242378e9a125211ac0d7186904a612a8128829706242378ee3029603fc24183151d4108be4048916845b1a74495422b870a38b20fac69d03e9089606082fd0c7d04b6300812c844709041b484110c02115a0f7ce07015e07ba0eecb2f03ba2ed2110c5db0bbe214a10fc5fd10ad085e17a8eee802f082c00b406d86d601b2074c48701d108260fe8ac083db0dbc18c4001841a000204cc1550131029623180a483930d54031867e814b1a74472869d014906fe17d833d06e50296495819d10be1a74052416985ea22d20a2cce10ca2195463d836f03260d640a281c90cfa08242e78dd902660a7c13440a5814a07f20a2c0bd016e07b2052c0a5125607d44068f0718f617ec27985110a5a1d9c3b4876b0e7a1b3c3658217019206fc08f8c7910722bf448b8f07125e03fc0b482f704ea223a05ac06503750296293866d1c8a143461a8145014a021c05a41ff868607fc1a6421d97023b9c5c442178a223872104c60d13863982103c5250cb1059659c816504223b2a0b2cb6704122dda0a8c15115722b0c0b28aca8407150c6424195832a314a0ffc349068e20ea0fec69d0d3224e20fac695127507c60f88ce083e70e4c2c1833283db019466b4137922a07b44b340ef826e149c07788b283e3129466b41ed9d0e21220f2c1e503cf079c1da830083cf2e841e78ac683cb2e345c983c3158907761368b74814f1734053841681630774058891683c3151434581df93861a320eec0b1100e0bec48441d9921624e431a892e83ab09ec17641d38c0a23920e7cbe303ca114c5eb41cb8c0232d20e4c5e90bca01420e3c6010c4d070631884ee836f06dc0e041c384aa096c19d409f813e07b2003c09f000d070604f875c836f027c3544035806a12320d4c0ff183d069e6f18c750349028e1b5806d0146331a0cec51d0c02033c0d886db0c4d066618882e882db16944e18d0904f615520b5c3590bda0e4c2bf85830cf9019e1b686530d1d00e6337868d00720c7c03384ef0b9231020b0c6f91c8d020e04189f70bdd050e03a8c34816b149c0ac81b9016a165a04fc143013d02d605a806482b704bc09c807482b3034c068802482871a743e1414181a606da04fc09f0fbd04b61208270824b11ac656411d813a3a6433d409f813e1f0a085ced70b71041621b8e56813f1a5c3f58521013e157c3e940ef895616ac15c40e98d0a0aec07440bb872615fc2c1867a813f1a5c34d87e50fd6027c22f85211c8a174c70786330fae141c1ba837b06f213dc21287350e9212042598534813f02ec07781050f9e027c22d8e56820b119404fc7eb0216147407787a502160414259818b01760dd4282811d1cae027c501411d89fe0dd41bd837706f21b043ac87130e5e1cdc36684251c0e174c30e8c4107b20d643da410b82161a5c3f5410b88be1e9c1b785210d1a02ec1bb8c171bee03745ce41058d361a5c3f58e650fc903d61a082fb184e385a05dc0bb0f4e11b4291853701ea1f0c28286970d361fba07ac46d1cae1f0c077c69b0fc903ae236864e81d3197c326801081b71d1c24140cd8a46141c29b40cb86b601fa05dc5b1098e1e7c26184b306ea0dec06587470fb2146405d87530dbe38fc06687d701b61e8c27d80ff0905036e28c80bb0ea61b7c71f837506f606647078633090213dc3de8e590f45033626180cb0fb212cc28c80bb0ea61b7c71f87d703160dec1bc84f90f8d032e261851d0e9a12cc05d87d8818b0db403f40bb86f60ddc091849281732df45c283b516fd02c605882f305ea242a058c80505e2203201bc5050d0500d601a803680db148c03681ba813f141404e8c410cf60c7c1aa85830c5a37e204ec4330afd021e0c881a709dd02162be85c900a1)) (q (ReplayFast.packedGroup 6 0x23cc0db8e1911b506de0b0860d0d2e17f422f88f90a4606dc47184c50d2214d42828938836f104428d84f703d606dc46f846d15150b1e1cf88f084d721ec236826a858b208c2ee883e8443088442785dd10d50ae64e0897f02ae277a147c20b0b590a2e5bc821315a1048e1058b791a9a048c5998bb51a420fa40d4c44b1749048e0b3815f171231cc5aa40f58a32048c0d4408f811e03d2120c08f048109ae047887c81830c44060826981322cfa116c8a90d36223a0e8c39f08c22fda070c51d0515027628a846f096e0e7c2494027861a1e6c5618b8507ae2e0c1e78b7d07aa2e041868ecd004e2c9c15c822d0a8608fc02682de804f3b345b78ac3170a0f5c5c183cf16fa0f545c0830d13fa27fc04e86ed0de2009c660823f18ba1d94793843108562c5424e8571157a046204ecdc71712169c6a2860b0012151416f40278d76316c0138b5f03a202745c340279d7235e462e8b150496106401380e083a307440718b14845b2dbc15c85430b563c946f08011169a0ba408c817f0ff108262088df50c4d07f61c28bde836723bc0ce8942824b140c09240a580aa007600e81ad0366395c235816103fa08240528adb02da23ca104c16d121d07f641e881b044620ba0d9c1ad003a14840d9811c83d31a6c43941b38abe1a6c482847f12b506b600e81ad026e1a5c48a89070c0e259c0d1895c835b06b40d8c69710e906b600e869715b6241a09bc697109101560478268803b1a5c00e80550d3605844b84055803a015408e869b11a221cc1b0896503660b1208ec69b108d036e281843e80ab007434d8912803b047400e869700aa245200ec697011e03d4282805512ce212408184fb003a21d409b86cd182606c4483401d92d6003c00e8c510c1a241c4a78601096e0e7c23080db17ee11ac4ae4055811e03d41ac8505188219fc2f28e6d00aa339400c411d9162023c07a811d08d6395c34b88d2823b047434b816111a504760d68851011e03d428288d31cca395c263811d0316232441388bf118e231428c838508de3a1c50182e4835b19ac428818b118e231441384f71d0e1b340f488c88357023c4a54147828e1a6c348893a828f25c434b893881fb17742ed88b881630d8413540a590aa21b40d18868811f14ac0fa869d011e051c485408f8a56082405285ed117602c4126808e816306ac2958209014a142414281fd126231e4292819306de0c9c69e830b0162045c78380fd051a2d220d5c0a50a56396410440a5814a07f44988327011e08b40ce88e481ff0d3c3348123031211bc07f8ee3183e1b34609874b051e06ac0d642bf82de3b7a0fec2f303fa1a7441c81470a1e34f4163890b08c60e8a0fec69d03fa14ac47282e705a10a2e09a86db057d036e237828b070a036c39f42e782c207d2080c2e7127503f607e8101106d02be45a80af12350bce0fe8e59014a07f4087ce211cb2043a115c411051e1cc411542f186d610ba11cc4f7047104b66f1812c849f145412742ed86c20dca173c487045d0b8e28e85d6838713ec24240038006070a0fac1f51dd904761f7811c807300e434442df87de0e6210fc601043d0b4e006817e858703c40a9413d827a306a126cadb11c9068e0d186d3049909ae1ae885a835706ac2278492828f0a140a340a5814a34f2114c92d04d60b7c11482c2859b0ef45fc408f8d3a217a044c08f0111051e16681470a56082434e82d190be0b440ce822c85a317b456d88ba81db033c07642cd8d3a2392164c5471d3d051e0a3869d1215051e0fa816103ea1a7440680a50a56051c10442c789762032162c27511510b0631e8894857f0da471142bd9a023842159caf916160ed4576400d801a00240a942ab81ba359a151c0d91acd0a860358c6914610a7e57f8ae1077e2bc214cc00b00121b0a14bc00b1d4d0a4e13a85f484d303d4104411381e2328a07ac1130bda03d20a2ce4d1d6a039a07aceed01ea044c0a282688523035c6b342879bba00d2134c28710e104b62bf826881eb24d409680f502250a1e149895881eb2564488890106be388407a884284f304bc129412d822617b40964253812a306a128ce6b00e61012126c34b1c9507b631b808483972dac7088b6683370aa433f4113926a23347748253049a044c0a3c3550bc5044e0a388d90226055414885d11d7e0dcc38c81cb031224840cd89108397051c46c82910ba2044c0aa8ebf06e61c5c37e824d0dee072a0a3cee9049a14a40f682910226256428481930ba219b4128835515ae104c277806719ae051c09f847484a3210c763825106e61c643678ee512c1066e07e82790335094617d8910849f118422c41139dd20a1c096811306aa178c43841cb839620b2033c53f00cd044e14382910ba2044c46c868706e61c5c37e88711ace032446c81cb1201044e40a8113049b0a1c438419b8e0a1b3c0cf819b052e0a64268824f049a094214ac11f035f14740d7429186b6334c129428795b62402129c1ed12b108e623285f081eb13fc07a41ed9dd20a4c43886810522210a0f5c3670e860a2a077c0ef1cd107a6208828e838f08e40d8412d92b204b449a41b78cd611bc3888366825b1a5c09641b386820a1a076c60108be10442ed84fd0cd2062c28e83690c4e09c439f87450626090c12287330f261b0436f86b106ae38b433b81b304de00cc2b7862901da) (q (ReplayFast.packedGroup 6 0xac00780c50112073c00388550c02170407440ed8b0600da003c007018a0224015800f039e09d42e0809f01d32eec5668bb31d7a0f341c98b92800f180400385fd120d001e0158e65000e1a6c48240ad8bfa180447a409f8b6a07d202ec3cb079a2c2a003c0890056003c0e7892b018a09d4044802b001e073c00388e1070a08bc49c85051cca183447385fd02d6387c5f484b711c5001e71280c5011200ac00781cf08c209d40aa800706d216d4300851d082204d4067873d04e21e0c0e2862501da174c49c85050885001e230818b0aba222c446881f0f5621e4300851d082204d4706838509f6033c39f874504e21ccc358831b048a090c213823904de082405685d900ba11cc238846f000e027c09540c5801e00ac04480c5039e03a446f819d124d03a60748e650d2e06ca074c0e90205073e23580c30c86356407382971c61040e34d894081d31a6c0ce88ec818b217434b88671cca1a6c432402b811209d402a84c5098e17040e7850506b200ac0628521005205ac620821704be0b042e081e4818b00ac02a8275098a0314064c8ab114e03a444340c5818a16d4081802b00aa131c0078371039e0d64282866d04ea17040448283049e0acc508846b053a04cc33c8c40818b00ac02a84c7001e0dc4262865f039e0d6428282750b82389404480c90022040405280c505660a9c14e81710ab2096462040c59d9a191428b825f196500ae02a84c7005624a413a80551c4a131426381cf06b2031401580c90a0a170404480a50606191412f8c408193222434b88988057073c1ac8055018a09d40648055098e073c1ac80c502060c0c13a85c101120a0c02a84c7001e073c1ac80c502060c0c13d802b04ea1704044828104ea11ac0fa410380aa13147128275014a223c2da80551c4a1314052892f00aa389426280a5039e131c0448275058e170441c88e51276242c15985ff020639b46ec860916162d2c10a8de5179d0b1e02a8e25098a02940e78275098e170441c88e51276242c2ff8103056639b46ec860917aa05ec5a542b386b238ba015cdcd1de600aa141cecd0c8a39e46e681e485032b345d583c91725093e5668bab077a0f245d08b931cf2373431e41cf839e051a115c46b0186181c073829702f1073e02a85210abe058413a84c70b82131404481cf042e08ac0f2824e84db24e4117885e849f070407cc0f9127108be3df888f11ca03b4495422b825a0e4c18f81e0842f22bc6a7801883a7074c30088e683fb05646a841f5913a21340ce887e81c3249c46f80e110b900ae7188395199600aa0efc4d91ab5074605281d882f3140c2af8d6509c238ca00ac0150e0105ce695816481f3249c3dc885d11be03b4444408980aa036406f80e5011207440a3408980aa039429c817302f2036406f850506b214dc620867f09be13842f482590152022407c8e97050619020e8c53902e605e426281cf0a4214dc26b84d90152022407c832905020a0c6fc8da90d19073e290832b048e077c6fc41b79cb600fc12041ad8cd60cd20c7c5050bc1003e0b0800f03e90496159812507860edc5f6412598020f3c5ef40ef88c2073a007c0ef098a029c10b802f02c2003c30681b718a2180434b84c512d6259c1cf81d1180211ac12481fd12b903be0538217005e05840db8601001e05840778c510a72183470c8125189a168c1634125801e05840778c510a721834092822b181a2ff40c780dd01c6170458381bd16b208ec1db81ad056a08ba115c00f02c203bc62885390c1a09b42e08095001e314406e80e3047608c466381bd04562d640c38329049e06b46df82b084db09b460042c798023034136c0e507822c2a127cbdf07822bb2117cbd317d209b459d422b879a0ecc57c8add04da2ada10bc16101de085c0078e19005e029c300860d036e314432f8101181e300c2e08249012a2fc41db8b0e842f386401780a70a0611ac72886010c1a197c2308c09020308bc080893281df131407740a7814e24a20f5ccd71cca33842528216814f029c0d581eb0382058472b846b048107ae05381ab03d6055473781c1042f133473241eb814e0dbc0d5852303260b440e0c69b129903be73480ef09ae037465641b7801e3864306802f036e24ec30081c1098a3144498822f0cbe384a0e0ce19122e148c092892b03d624c407784d70a6906de007860d005e18042308697036e13144b3896b18a207441cf846b14f629e44ae84f70c3a08aa0dbc697005e18040db8095001e1834291869b12e2141429981c112d631441cf8af907ae2ff20e0c0dd1cd106de05380c98b6a223c34b88aa814f24a403ec697129d00be47c88e5013a00bc47e81b7100639bc472802f014e335c08f80c90d36359c0688cd7120a01f441740c9868223ac46d84bf042d029e236864f11f9027634b8906805f239434b8907005e021e2fd8c7a805f23940438e5719ae359c0db860701921454120802f0c4e23ca017c11f0cde145439f87410d9e1ab47728c210c8e3a7c29f80a7005e1a6c418402f8a46064c283802f19bd021e66b811f1ace03240db845b08da11ac12084b9010e104422a839f11d5021e0db846b048212e4236845b19ae047c6b380c90cde121c291819311d20b1c04e84550e9a1d4420786cf0d5e3b94127882b0bf6141c04381c11d3d0b46282828d1cc906de0b089070c0e) (ReplayFast.packedGroup 6 0x4004827500363af40118e57005a0ebc0028c8d175500b675e8275005a38445d5402d800a0f3c1da8ac91a8e2e72002cebd04ea092c0168b19038a00cc5b98051140e1c8439386bd0d7202cc00280a1165a036456482130101014620c8c65006900b612580df04ba035c5648b65165a08640a54023803614fc75e80010cde016c712800704ea039407180dd08d611b41558e11004600b449f801b08d611b400082ab0cde3af429f80e504ea38440038e2500b6038c06e8023005a014401b82190436084c0298b11133e2c4c58a805984aa096c2ad405388da106c43182e311d5014675e82751c22037407180e515662ad40058423159e097c274863d006f09ac0ce884a805b0f3c0f383cb12fe353c2d38acb1e22173402840239c222b3458d8b31005a0f340f38023176500b67088acd00a6092c00584231772097c27481cb0c7a3aba011cd451e4a32640ab401b800209d45d780e501c60374235846d05562b4458f8b3300360f3c2e08bba8037014c125800b08462efc12f8b6b1d5e082c10c8b7902922eea005c8e9019e2182000c00900b609d4306800109c2148c016803700b2006c0518baf08da14bc011811f0016038434b89428147006c01680370c1a016c568824b00da2dac12f8621177d01b61e4872500d3048c10c8bba803700b4306801b175e017620e841f177e099458f401b80b6000428f8523006e00b427284e30c1a001c071852f163e008c00d8423029a0b2c5df82cf1905016623580da806f00b4306824b008100b63068009172d005e20f80168017170402e812518b22c1c1e78c0c80031834004805b04ea092c5cb8a17001600045c48037175e039406e846d00362b445998f2500a62e941db802d16f21c0403882d705ba31bc001864500d100de5c48a1704ea092c01b8ad1079200b45bc8e790e0201c416b82dd18de2e94001864500b201a67578b6a805b00b41258057041e020475786b516d630fc12e825f163e02fc5df4001801600243068b9700b6001c13a824b00022ebc034803781be036401b40698c1a09d4003805b0012002c0008baf1432285c5cb8ad106220c3c69882cb059e2de414d8cd500ae2dac1478b1e8003047c30680e501ba11ac2368ad100d2000462c812b00fa0382000cb97176a058c1e68b4518962de4188830f0b820a1415282bb177600045b540699a86331a005c0090c1a2e5c02d824b16aa01a40058b8880d30574025cad10083039406f80d9175e00de58f8b330066107c05080b30d7a1c8468d8bbb1a1a06a2005c60d00b6001c13a800b01ca008c568853102aa0c440a383510335002e069853680130024005853880472ed4568815f16a9006e5da8b8902ce2b42005c05b1c4a001c13a802300820fdc0058117062201b2005c04107ee008c004800b00b6389413a80370036395c290804b05720464094803100d1012e33780070096186c5f28ca3016e329421680f30b06311478482ad018605ac19b401b80820fdc004800b1c4a001c06480a319463264652801b01861b0a051c03706a201041fb84c30046002402d82750232030468780a30169032601b835100820fdc26180230012002c02d8e2504ea02dc08c8e37018303a406440b786a2001c6518c99003603cc06a82b104ba039a01bc35100820fdc004800b1c4a001c13a80b70c36328c1548c9900360354073825704ca08e401b8146816f001c13a830f001202dc2c180c11cae1484033863a818309d405b8041001600241fb8007061e028c07382971d0617b40a340b7800e09d418780a30012004405ac25f1bba35942af40a3818602f412e8e83002101365c08b7f08962c9a020c04d0082037c0048179072901b6112811880d30314074888e80cb0db403481d50331008e03280071c4a044c13a8d3f0012002c02d84c307ea0534011806d01860a84073406d9bba3a0c1cd80110a8603041888ec115a9019613a8d3f009b0024005822b072a378c14c401186a2099a004c46d08d63174072805b1c4a001c13a8393072a07cc1248543001234ac31e80c08017002c06e846b08da331c0de832b0259002e008804d0a46064c003827500160c3c188806d06d60d4413d804b02660adc2c180651cae073c7848d0880cb181c0058193000e09d4008830f06d60c441a8827b0266105c29181bb009a01b402582b71cde09f406980f68023181c026852300b638940038275001602d413080df017a035c14885390146331c0dc8701065201946f183f500222b5404940b584ea02dc05a80d181a2034e282814681a3148c29b40b5800e036429c80d30016181c02682751cae335c1b78523016a03441c98ed9098610bc67b820515aa08b2068c5451d4502d61b7806d073602d475e82c8816f148c07382430371002e13a800b003602dc06881fd01ce090e69f8538809b148c2c3804d0a7614da11cc30f00620c42117cf25197e03ba10ac00918a203bc06c8cc705e206e202dc00700b50826290855e839f0db413941c59be6355407341b388d614e20b5c31f1c69030608b80c082af2d4c0ab8b4282ab2d540ab8b44826b3b5466c412b9b3e079207ac25d04be0a1a074c2ff05ee245a049c0c5061e31f40498268818b0bfc17a88868023197c080801081270c3c1574089907203d4498402b8b620152003c02b00aa16c402a800f018a001c13a809304ea)))) (q (q (ReplayFast.packedGroup 6 0x51a001c29f15c20f5c1e08bf48003015413a80070006001400085c10c9e14842fd80190a8233b2001c275000e170400280031c4a016c00081d3043e002c32781f504660bfc00a4007800a000c13a8e2500b60024000800703a6087c00581f505fe00440fb864f046600562488341026d0046056809f17562e4c140841f01be2c6a005c0050012077c06d4007800a000c13a800700b6002400085fb0a42002c06f8015002e00440fa8e3b0bce110464485eb07d6096411c81cf018a087200bc00b002a022c0028e5704ea001c000801f002e185c5d586151771005e12c825f0076080c11c8172802b002c0028e57000609d4003805b001200042fd8017003e006c00a82ff04d9006e00b801f0016036406f80051cae000c13a800700b6002407c82ff0035007e00580df0a42001413a8009000217ec2f3844100a617ac0e78eb48037040c01a82590076080c11c83a90099005600a830f040e352c266801e802f001472b800304ea0004016801103ea002c06f8521000a09d4003805b001200042fd85e7088232242f58259039e08e4062801597022e141e38b7c8023180443c400b800a395c290800304ea002400085fb0016004406180db01ce105406a806f080e03bc0164011800217ec13a80050a42002c00181f48017001c13a800b00420514073836d1da61a3a002c00304ea001c02d8009000217ec07280e308d611b42e0800503ea1484005801115b21912008c521001619bc12a825b002205dc00a836d05b21a3a00ac521005100461888eab04720a9415c400b8c7a3b3412f825506220c3c11c81db09da073a002c5c103ee079473c80ad03ea18f403d825f158a2acc2118ace800709d4003805b0002000c07280dd08da0aac66381f70b82074c1b5830f018a009a001c52304ea001c02d80090002002c0e98003037206ec06b80d906d600441878145018a097c58a8b7d17022b0c5b7801716bd000e0058275000e000c039800506220c3c1a8813f00c2004412c801a800b002c00085390006128c13a80071c4a016c1d68f2507d601cc65d8e7903a6005409f836b00c2001412f8010802b03145c086191709000e291800b0a7200040e98275000e016c004800303ee170411782151cde0c3c06280b88007000c005800103a6064c13a80071c4a016c0048023080e037c06c8091002206f4663825904be0ca4197836b002a0a240494023801614e400081d3032609d40038e2500b6100401181bd198e039c194832b065e0dac05e825d002a0c3c17580928047002c29c84010c9e09d40038e2500b6035c03581b51dc2004412c825f04c60014188830f0037136c5ec4011800200242208035015900161758005044a026477f400586a23b14636814e8007002c29c819300020024712800704ea129432f813f06d6050416a82db198e018400180d902b2013c0028407026a045a002c00503ed002e0438000800b1704077400180021484004805b000e09d4002800b0062004401b8023177600cc2bd8b6b00d22b4400d80d9099d00ce50b8ed906560db411c80e91711008e22d8e57000e09d41258ebd191a284403c8c651772107401081c5163600cc05f87210d7a02cc0508b3101b218f40118ecc806f2e5c01e8b9280630ebc0188b97057a2e4a018c3af07920ec400d8ebd0062384456640318ec2351c5d0401b97762b446868ba48023002c00280010012006c0088b96803709d422d8e57005a002475e8c8d0062359c598803701be014400d844b1741004600282750016016c1258bbb00960174125806d16d6097c2bd8bbf1d3615ac2cf8b7880170004002845b1cae19bc004805b04ea092c2d9800b078e159c008804115a2016401684071cf22de402b859f1d5e106407a8b6a80b3285c22d827515a20a2c034821b16d62e2412e825504b606340a24011878e116c72b8275002200b422d85b3078e00440328ebd1cae09d403c8c650102029c02c40818702107412e8acf04322da203cc2750186071402940659d7a395c004827501be0a8c6aa8051005a014c02cc10301f1014e004800704ea1104644825904be08e40b240119d7a0f1c2d9845b1cae002413a824b002200c46b3803701be0144392801b0806130c592825f088207d200dc00904ea3a9400d403784ea002401880e7018607d2018c0d9080e10342d384c31a51004622d85b30012001c13a8021038a004406c84070c7a3b343aa80228043001c13a80df04ae097432281710471004622d8e570a7e3af431d85b30cde38940038275038a039c045809100420594188830f06a200441b68c7d022a019412381948043016c003827504be09542a481e3047200c4074861f170d002e000800508b6395c004800704ea28045cb8ebd0a7e18ec5cc800b158a037c06c8d55162e01445948b71004208341088b6116fa008e12a8238804315940048275049600845b0825f0037110444e400b88b6002c2d9800900f2101c752861f1729002e22d8e570cde002413a802300162b1400d802d91121a6c44b400b9d7a116c06f80d905460144594800b08823a942258b8c80470f541dd8ac51a8e2e32002c0010a4219bc0048275000a28045cb8b8f1d7a039406e846b08da0aac7088ac516522e4c00d802307ae07945c88d4f092e14c473a8082804700dc005401b9402086410d821316c22df402c8b70800b) (q (ReplayFast.packedGroup 6 0x154282800f0002005c0108018802f015428280010042009a00ac055098a0294183804080270044120800300120bbc00980150bb6021c00780010162211c13f88d0802b256c00082410012000c0088045002701542628175098e004c00a8017060e0a4c0e885f91781005e498888f0002245c09385f50b8201bc5ad401585de000425e8361023a0dcc38b871918261b3c00a81a1015e0d94464827f12a900561b0801506ca255c13f88ca802b22dc13f891c8027004c00781e88027003c42f40118012090402a84c7098a000c0bd8e53036e0c240be81a501c6069c11d802700a60152004c0550012004407180588013015400a80eb00aa0054120804d00aa002429c40118a720152004c01500060bbc120800f000203942fa804104760c1c0ff8009010e0884045836106e61c5c38c8c130d9e004407d82950301004632b8010801300240098017027631242a18392802f31d40c040158006090400a80408027004c567805f1745005618380a5001e000442f892b11ca088c45d40139612302c02e8bfe801b31442c2807a80070154120800f0002010404a8017002a11b4263809b030a016c078800d080a000c0a98579002601ac01d80c6802b005c1208041012a005401a805a806317e400085f5010e0764018405b801e061401b8073058500d602a803500a7085c0a3403580aa00042828021809e0e9200ac0170482010404a8055001e000401a802100b60054282804f00a6006401380578aea16e200cc505000a14bc00c831f064a0a3432f860d0202074c6018bf100ae2c3a00cc505009e31047178ce51bd618dc0318661010a172c00c81cd06e204040e98aad0675014e05280470ede014a00ac05b001e090400b8041012a00d40108061004e08c40418027000217d402a81470a4237e43448329063e16743b782b100fe07440438015180d018600080410bea016c007824100aa005c04a8035004214bc0a3806100d32b3c5ca8057174501860078055012a008404380a500d2014a02dc055006a0644283805b01c614bc61a8b59063e0a340a3405b80aa141c72a805b1ca6051a02dc241006a010404a800f002e0084013822702de041c0a38143046a01da01ac0550a7201541208041012a061400b800f006e03c40a980710002018408d82b5006a310c0a3805b0a4201a611880831bf21a24602853f1d7a18ea030c0e300aa016661a85d5028d00d60c18e15006a160411f40178482015400b804d8a0a387a00bc2410082025400b8055098a061409d8037000217d429c846d00a20eb46a28019028d00260048b0515d601a4584400980122f9c0268bea801301b40048c0a80a331d4028401780aa13140c281310276000402c8143002d016602a84c5006e03ec0c2811f001e000402c84f10a0a021c110808b097a0d840cf86cd182606ba02cce1f00a9014602c8af7160a0144575405980b22f9c02e8bdc80b3002402b8bfa809f153c2a18183007900c65f78b0d00c2301a010c39518ea0b4a00ac01517c20164577401580c2013a007c0550a46157c02a800f0042005472b801100aa003c010801500fa395c000869b023a05b4468402f8d362342010c14700aa005429185050a6d0056017860100aa0374235846d1aa20aac30680e5005e2b4400a8ba50f363c946da81dd009a2eea00ac05f00ae2eec1248b96801f0154291802108da11ac07280dd0556003c30681d31aa206f460b836b002a2af421780550202197c0a38b0f180600c402b8bf0802b0154291802101ba305c197846b037a354415581930002051c2828c410cfe14d40c18deb03da0052010c02101a20152010c0551cae24e466b811f06de01f441c81890a46023c49585390d1607c449784b30c8e0084498408f8c0e015203ec05500fa0332045c8270bbe0b12043c00101fa24e2040c6311ce9014e0408052809f2bec0278b008107151c2e14053958a2b340298ac6810302045c980571741020602f806d171901f602a85070a46038c06e859680f7080407340799cae1484000855f08da007c03d8079103621440b6886880f314842af800100f222b400085210abe01e403e88f280ff131400e407d803e05b4417407b82c207aa03ccadb033a231200fc0010baa041400f405b80b62e845d980511725016e03c805b00d22e3203ccb9f00a62e42003c4d9000d00261e6800880df16d4004406d879e0022034c3cb00110196230800880c30f24004405f8786002202ec3c10011016e1df800880b30ef40044057876e0022029c3b5001101461d98008809f0ec4004404d87ae0022025c3f50491006e00d81c8808f063c047402f805e0152021c07f011d01060008276807b3104021867a807711b404b8047021a0e6c128403998a22af40c28c98806f061c0a88240806b00242dc83a5045100ce0d8885e806334140768396805b0e7c0044029897224ba001c40b00060022013c40701de0022011c2290011008623784110a2a08da00fce451c1e15f4065836d0a0a14842f981831c8200e434484990aa9002e18b81ee801324a403e80a710c6002449f819d11d500260d5846b1252395c0e0400789c214d2001c0030012001c0058af280371414047401780be23442ef895a800b19b400240158a62126a008c69b12b5002e00483bb16050026001800707a20ee457a400787aa0f4c16640058cde) (ReplayFast.packedGroup 5 0x62c0558014800b001c28c818b0002015400988391cb230d400f892b000a02ac49d866b125e11bc27b80159cba1cc41ab4013800222ec001834b002624bc77186d10e92070c31980468027000c485892f09f60e84472401180f20152003c00300020d8471f86d918261b3c38b81bf000e00441a08ee509220bd434b88c700262b6c46a401392ce004c48f4011800e000c00080550022209c00f88d3118e06b472c88c48023001c1b080031c7e304c38b81bf0db21bd419f869709220bd40088849106620d4009c36d0085004619f80551c8a30d400f85d30156391c04e400780021a6c4688adb1209000e0078007006601541048002800f001c02a80030a0611ac29b8521001b000434b809d00132b6c469400780aa000c281846b001214dc2908007098e39442d481d300ca24c4472802d019e2fdc2c28b3c801300240008011001a2062008c23d00aa123c001400d8ffe01244014009801e1fd2003c00303660152002c8bb0bbe24aa001c041000601541208001012a0c1400381b70012131c15a800d000a009c1138e150022005c02a4011898e14845e5836d057e042a002c30500aa131c00080e301ba14bc29880050026089c0088bcb028d001602a85310a5e038c18284c7056a025400a813902de04bc00281d7032e0092002c0050002015400c81471886011c027801b0b9203da009c30500aa025400a817f0212004c0fd81f90222065c00c81471886006c2e485cb015100662a0806719ee3b244e14013800208fc5e58e71008e051a006c055098e025400a8305183a003462c88af05d10036000800c8013000c0038055036e09040158055012a00541298e43157a00040048c7500463854028400980aa025418280151c86094c0048c7504f6174c00980179886051a009c36d1c92008c0f0810a801331d4000805509aa148401c80230022051a003c0550482000c04a8015060a001c29085410012023401b8e650baa14e46b48293003a11b400940098006015400385210a8233dc1208095002a0c1400b80a50322141c004817f1386041c040401780aa09042638007000633dc32985210a82025400a80170a62085c6978ebd007a0e4c0438068802f015412084c70006001c67b8305012a395c0188017009637740bf82e1047d005e04a8c7500610056262813c801305bc0ad81a4800f01541208003000e002403f810f028d001e0048305012a01540468279027a00dc0528075021a2d6401283230a72037400380a88027021c0284011809e015a004c001028e043c485892f117624ac47281a31071000e02a82410006002426384c502fa00440098015008208ec02a85050176))) (q (ReplayFast.packedGroup 3 0x1c5c609812111b500160098005001e0004004886f1192071c47e40098576001400780010d2e31e4005800910e9004e003800305ea0014007801310de216463c80328027001c00182f5000a000434b800b15b623240b48c7911a5002e47e88db18f20272003c00f0002217c12688ba800b003c02a8005000e01e40194007801e00140f4885e800b000c28c8007000a24e400588390a0200a407f892e8017002c00080071176001449c85dd000600fc4858797125d002e003892b0002001c45d800512721774243800300aa24bc3cb890b002632c441c800b0111004e003892f08de001449c84fd000222ec2ee86690a32) (q (ReplayFast.packedGroup 1 0xe000800f00650006009800f0002000c42888ad000a12f430182ec800b000402a801f005d000e008869b000a003c439833f0026000c176851d038e) (ReplayFast.packedGroup 0 0x1c00180010019))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok21154 : (runProg 6 (evenMask 217) (s21154,get4 s21154 0) p21154).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H4_R1_H3_R1_H3_R1_H1_R1.H2 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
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
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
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
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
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
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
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
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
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
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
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
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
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
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z741 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z942 := (m.upC 18 0 [19, 22, 2] (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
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
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1056 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1166 := (m.upC 22 0 [18, 30, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1171 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1239 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1318 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1325 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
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
  have Z1365 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1392 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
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
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1427 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1447 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1453 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1461 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1465 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
  have Z1472 := (m.upC 28 0 [29, 60] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
  have Z1477 := (m.upC 28 0 [24, 20] (by decide))
  have Z1481 := (m.upC 28 0 [20, 60] (by decide))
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
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1567 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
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
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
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
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2090 := (m.upC 40 0 [41, 44, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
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
  have Z2323 := (m.upC 44 1 [40, 60] (by decide))
  have Z2324 := (m.upC 44 1 [40, 12] (by decide))
  have Z2325 := (m.upC 44 1 [36, 60] (by decide))
  have Z2326 := (m.upC 44 1 [36, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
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
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2384 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2397 := (m.upC 46 0 [44, 38, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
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
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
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
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2842 := (m.upC 55 0 [54, 53, 63] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2845 := (m.upC 55 0 [54, 51, 63] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2848 := (m.upC 55 0 [54, 63, 39] (by decide))
  have Z2851 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2854 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2857 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2863 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2901 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3043 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3169 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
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
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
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
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z4111 := (m.poolC true [11, 59] [32] 0 0 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4179 := (m.poolC true [13, 59] [32] 0 0 (by decide))
  have Z4243 := (m.poolC true [14, 59] [32] 0 0 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4269 := (m.poolC true [19, 31] [16] 0 0 (by decide))
  have Z4275 := (m.poolC true [19, 35] [32] 0 0 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4277 := (m.poolC true [19, 37] [16] 0 0 (by decide))
  have Z4280 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4331 := (m.poolC true [21, 35] [32] 0 0 (by decide))
  have Z4504 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4513 := (m.poolC true [31, 35] [16] 0 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4541 := (m.poolC true [31, 59] [16] 0 0 (by decide))
  have Z4542 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4543 := (m.poolC true [31, 59] [32] 0 0 (by decide))
  have Z4544 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4547 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4578 := (m.poolC true [35, 59] [16] 1 0 (by decide))
  have Z4580 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4587 := (m.poolC true [35, 62] [32] 0 0 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4611 := (m.poolC true [37, 59] [32] 0 0 (by decide))
  have Z4620 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4663 := (m.poolC true [41, 59] [32] 0 0 (by decide))
  have Z4683 := (m.poolC true [42, 59] [32] 0 0 (by decide))
  have Z4684 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4699 := (m.poolC true [47, 59] [32] 0 0 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4723 := (m.poolC true [59, 61] [32] 0 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [59, 62] [16] 1 0 (by decide))
  have Z4727 := (m.poolC true [59, 62] [32] 0 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4731 := (m.poolC true [61, 62] [32] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5902 := (m.poolC false [18] [12, 60] 0 1 (by decide))
  have Z5926 := (m.poolC false [43] [12, 60] 0 1 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 6] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 15] [12] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 53] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 6] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 15] [12] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6112 := (m.poolC false [6, 15] [60] 0 1 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6140 := (m.poolC false [6, 39] [60] 0 1 (by decide))
  have Z6144 := (m.poolC false [6, 43] [60] 0 1 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6174 := (m.poolC false [9, 15] [12] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6196 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6204 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6220 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 58] [60] 0 1 (by decide))
  have Z6234 := (m.poolC false [10, 15] [12] 1 0 (by decide))
  have Z6236 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [10, 53] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [12] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [12] 1 0 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6306 := (m.poolC false [15, 27] [12] 1 0 (by decide))
  have Z6308 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6310 := (m.poolC false [15, 33] [12] 1 0 (by decide))
  have Z6311 := (m.poolC false [15, 33] [60] 0 0 (by decide))
  have Z6312 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6314 := (m.poolC false [15, 34] [12] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 39] [12] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 43] [12] 1 0 (by decide))
  have Z6324 := (m.poolC false [15, 43] [60] 0 1 (by decide))
  have Z6326 := (m.poolC false [15, 51] [12] 1 0 (by decide))
  have Z6328 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6332 := (m.poolC false [15, 53] [60] 0 1 (by decide))
  have Z6334 := (m.poolC false [15, 54] [12] 1 0 (by decide))
  have Z6336 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 57] [60] 0 1 (by decide))
  have Z6341 := (m.poolC false [15, 58] [12] 0 0 (by decide))
  have Z6342 := (m.poolC false [15, 58] [12] 1 0 (by decide))
  have Z6343 := (m.poolC false [15, 58] [60] 0 0 (by decide))
  have Z6344 := (m.poolC false [15, 58] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 43] [12] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 33] [12] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 34] [12] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 43] [12] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6542 := (m.poolC false [33, 43] [12] 1 0 (by decide))
  have Z6544 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 43] [12] 1 0 (by decide))
  have Z6576 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6585 := (m.poolC false [34, 54] [12] 0 0 (by decide))
  have Z6587 := (m.poolC false [34, 54] [60] 0 0 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6604 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6613 := (m.poolC false [39, 54] [12] 0 0 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6640 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [43, 57] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [43, 58] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [54, 58] [12] 1 0 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 58] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 54, 58] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 58] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 58] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 43] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 58] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [10, 15, 54] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 15, 58] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [10, 51, 53] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 58] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 58] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 58] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 33, 57] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 58] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 34, 53] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 58] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 39, 58] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 43, 58] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 51, 58] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 53, 57] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 53, 58] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 54, 58] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 57, 58] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 54, 58] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 54, 58] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [39, 54, 58] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [51, 54, 58] [] 0 0 (by decide))
  intro h16 h39 h56 h60 h64 h72 h80 h87 h88 h96 h103 h106 h120 h124
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u39 := posOk (f:=f) (i:=39) ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mpr h39)
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u72 := posOk (f:=f) (i:=72) ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mpr h72)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u8 := (R u72 Z353 72)
  have u24 := (R u88 Z1201 88)
  have u29 := Z1466
  have u93 := Z1467
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u128 := (R u64 Z3264 64)
  have good : Claims4 f s21154 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R Z4973 u87 87),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R Z985 u87 87),(R (R Z6310 u16 16) u80 80),(R Z985 u87 87),(R Z985 u87 87)⟩,⟨Z1864,Z7783,Z1864,Z1864⟩,(R u56 (R u39 Z2797 39) 56)⟩,⟨⟨(R Z164 u8 8),Z5342,(R Z164 u8 8),(R Z164 u8 8)⟩,⟨(R u93 Z1292 93),Z6596,(R u93 Z1292 93),(R u93 Z1292 93)⟩,Z2157,(R Z3208 u128 128)⟩,⟨⟨Z475,(R (R (R Z5578 u60 60) u87 87) u124 124),Z475,Z475⟩,⟨(R Z1437 u60 60),Z6860,(R Z1437 u60 60),(R Z1437 u60 60)⟩,(R u45 Z2339 45),Z3542⟩,⟨⟨(R Z613 u80 80),(R (R Z5972 u16 16) u80 80),(R Z613 u80 80),(R Z613 u80 80)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R (R Z7436 u16 16) u80 80),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,(R u113 Z2555 113),Z3823⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z5081 u106 106),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1019,(R (R Z6343 u16 16) u80 80),Z1019,Z1019⟩,Z1940,(R u64 (R u56 Z2854 56) 64)⟩,⟨⟨(R u1 Z195 1),Z5389,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1344,Z6660,Z1344,Z1344⟩,Z2223,Z3318⟩,⟨⟨Z518,(R (R Z5699 u60 60) u124 124),Z518,Z518⟩,⟨(R u93 Z1485 93),(R (R Z6944 u16 16) u80 80),(R u93 Z1485 93),(R u93 Z1485 93)⟩,(R u109 Z2411 109),Z3635⟩,⟨⟨(R Z695 u16 16),(R (R Z6044 u16 16) u80 80),(R Z695 u16 16),(R Z695 u16 16)⟩,⟨Z1789,(R (R Z7455 u16 16) u80 80),Z1789,Z1789⟩,(R u113 Z2604 113),(R (R Z4112 u60 60) u124 124)⟩⟩,⟨⟨⟨(R u65 Z65 65),Z5178,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u29 Z1044 29),Z6440,(R u29 Z1044 29),(R u29 Z1044 29)⟩,Z1973,(R (R Z2996 u106 106) u124 124)⟩,⟨⟨(R u72 Z288 72),Z5472,(R u72 Z288 72),(R u72 Z288 72)⟩,⟨Z1368,(R (R Z6780 u16 16) u80 80),Z1368,Z1368⟩,(R Z2266 u60 60),Z3410⟩,⟨⟨Z551,Z5759,Z551,Z551⟩,⟨(R u29 Z1503 29),(R (R Z7195 u16 16) u80 80),(R u29 Z1503 29),(R u29 Z1503 29)⟩,(R u49 Z2505 49),Z3683⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R (R Z6174 u16 16) u80 80),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1827,(R (R Z7480 u16 16) u80 80),Z1827,Z1827⟩,(R (R Z2679 u120 120) u124 124),(R (R (R Z4542 u60 60) u96 96) u124 124)⟩⟩,⟨⟨⟨(R u1 Z104 1),Z5268,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R u88 Z1135 88),Z6546,(R u88 Z1135 88),(R u88 Z1135 88)⟩,(R u56 (R u39 Z2036 39) 56),(R Z3049 u124 124)⟩,⟨⟨(R u72 Z392 72),(R (R (R Z5535 u87 87) u96 96) u106 106),(R u72 Z392 72),(R u72 Z392 72)⟩,⟨Z1406,Z6833,Z1406,Z1406⟩,(R u109 Z2319 109),Z3488⟩,⟨⟨Z579,(R (R (R Z5844 u60 60) u106 106) u124 124),Z579,Z579⟩,⟨(R u29 Z1556 29),(R (R Z7401 u16 16) u80 80),(R u29 Z1556 29),(R u29 Z1556 29)⟩,Z2522,Z3739⟩,⟨⟨Z932,(R (R Z6236 u16 16) u80 80),Z932,Z932⟩,⟨Z1848,Z7738,Z1848,Z1848⟩,Z2754,(R (R Z4700 u60 60) u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R Z5005 u96 96) u106 106),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z991,(R (R Z6316 u16 16) u80 80),Z991,Z991⟩,⟨Z1868,Z7813,Z1868,Z1868⟩,(R (R Z2835 u87 87) u120 120)⟩,⟨⟨(R u72 Z172 72),(R Z5363 u96 96),(R u72 Z172 72),(R u72 Z172 72)⟩,⟨Z1316,Z6612,Z1316,Z1316⟩,Z2191,(R Z3258 u128 128)⟩,⟨⟨Z488,(R (R Z5595 u60 60) u124 124),Z488,Z488⟩,⟨(R (R Z1461 u96 96) u124 124),Z6869,(R (R Z1461 u96 96) u124 124),(R (R Z1461 u96 96) u124 124)⟩,(R u109 Z2363 109),Z3575⟩,⟨⟨(R u45 (R u29 Z628 29) 45),Z5996,(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨Z1730,(R (R Z7440 u16 16) u80 80),Z1730,Z1730⟩,Z2575,Z3854⟩⟩,⟨⟨⟨(R u1 Z37 1),Z5100,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1023,Z6374,Z1023,Z1023⟩,Z1948,(R u49 Z2901 49)⟩,⟨⟨Z244,(R (R Z5415 u60 60) u124 124),Z244,Z244⟩,⟨Z1349,Z6680,Z1349,Z1349⟩,Z2236,Z3325⟩,⟨⟨Z533,(R (R (R Z5714 u60 60) u96 96) u124 124),Z533,Z533⟩,⟨(R u93 Z1489 93),(R (R Z7072 u16 16) u80 80),(R u93 Z1489 93),(R u93 Z1489 93)⟩,(R u109 Z2424 109),Z3642⟩,⟨⟨(R Z721 u80 80),Z6072,(R Z721 u80 80),(R Z721 u80 80)⟩,⟨(R Z1814 u103 103),(R (R Z7461 u16 16) u80 80),(R Z1814 u103 103),(R Z1814 u103 103)⟩,(R u113 Z2614 113),(R (R Z4244 u60 60) u124 124)⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z5191 u60 60) u124 124),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R Z1091 u87 87),Z6504,(R Z1091 u87 87),(R Z1091 u87 87)⟩,(R u39 Z1983 39),Z3011⟩,⟨⟨Z300,(R (R Z5496 u60 60) u124 124),Z300,Z300⟩,⟨Z1388,(R (R Z6785 u16 16) u80 80),Z1388,Z1388⟩,(R Z2290 u106 106),Z3427⟩,⟨⟨Z559,(R Z5773 u106 106),Z559,Z559⟩,⟨(R u29 Z1507 29),Z7241,(R u29 Z1507 29),(R u29 Z1507 29)⟩,(R u113 Z2509 113),Z3710⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z6192,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1831,Z7490,Z1831,Z1831⟩,(R u113 Z2713 113),(R (R Z4578 u60 60) u124 124)⟩⟩,⟨⟨⟨(R u65 Z118 65),(R (R Z5282 u60 60) u124 124),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1146,Z6560,Z1146,Z1146⟩,(R u72 Z2069 72),(R u45 (R u29 Z3115 29) 45)⟩,⟨⟨Z406,(R Z5542 u87 87),Z406,Z406⟩,⟨Z1410,Z6842,Z1410,Z1410⟩,(R u109 Z2324 109),Z3496⟩,⟨⟨(R Z588 u16 16),(R (R Z5854 u60 60) u124 124),(R Z588 u16 16),(R Z588 u16 16)⟩,⟨(R u29 Z1567 29),(R (R Z7406 u16 16) u80 80),(R u29 Z1567 29),(R u29 Z1567 29)⟩,(R u49 Z2526 49),Z3759⟩,⟨⟨Z942,Z6260,Z942,Z942⟩,⟨Z1852,Z7750,Z1852,Z1852⟩,Z2778,(R (R Z4726 u60 60) u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R Z5026 u60 60) u124 124),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z998,(R (R Z6326 u16 16) u80 80),Z998,Z998⟩,(R u45 (R u39 Z1873 39) 45),(R u56 Z2841 56)⟩,⟨⟨(R u72 Z180 72),Z5373,(R u72 Z180 72),(R u72 Z180 72)⟩,⟨Z1323,Z6624,Z1323,Z1323⟩,Z2209,(R u64 (R u56 Z3266 56) 64)⟩,⟨⟨Z499,(R (R Z5644 u60 60) u124 124),Z499,Z499⟩,⟨(R (R Z1465 u96 96) u124 124),(R (R Z6932 u16 16) u80 80),(R (R Z1465 u96 96) u124 124),(R (R Z1465 u96 96) u124 124)⟩,(R u45 (R u39 Z2384 39) 45),Z3591⟩,⟨⟨(R u109 (R u93 Z654 93) 109),Z6012,(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨Z1750,(R (R Z7446 u16 16) u80 80),Z1750,Z1750⟩,(R u49 Z2579 49),Z3868⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z5113 u87 87),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u88 Z1028 88),Z6414,(R u88 Z1028 88),(R u88 Z1028 88)⟩,Z1961,(R u113 Z2933 113)⟩,⟨⟨(R Z269 u8 8),(R (R Z5440 u60 60) u124 124),(R Z269 u8 8),(R Z269 u8 8)⟩,⟨Z1355,Z6704,Z1355,Z1355⟩,Z2240,Z3339⟩,⟨⟨Z542,(R (R (R Z5740 u60 60) u96 96) u124 124),Z542,Z542⟩,⟨(R u93 Z1493 93),(R (R Z7076 u16 16) u80 80),(R u93 Z1493 93),(R u93 Z1493 93)⟩,Z2472,Z3671⟩,⟨⟨(R Z748 u16 16),Z6092,(R Z748 u16 16),(R Z748 u16 16)⟩,⟨Z1819,(R (R Z7466 u16 16) u80 80),Z1819,Z1819⟩,Z2626,Z4277⟩⟩,⟨⟨⟨Z88,(R (R Z5219 u60 60) u124 124),Z88,Z88⟩,⟨(R Z1117 u24 24),Z6520,(R Z1117 u24 24),(R Z1117 u24 24)⟩,(R u39 Z1996 39),Z3037⟩,⟨⟨(R u72 Z328 72),(R (R Z5506 u60 60) u124 124),(R u72 Z328 72),(R u72 Z328 72)⟩,⟨Z1394,(R (R Z6789 u16 16) u80 80),Z1394,Z1394⟩,(R u45 Z2300 45),Z3454⟩,⟨⟨Z563,(R (R (R Z5799 u60 60) u106 106) u124 124),Z563,Z563⟩,⟨(R u93 Z1531 93),(R (R Z7299 u16 16) u80 80),(R u93 Z1531 93),(R u93 Z1531 93)⟩,(R u113 Z2513 113),Z3721⟩,⟨⟨Z906,Z6208,Z906,Z906⟩,⟨Z1835,Z7582,Z1835,Z1835⟩,Z2731,Z4588⟩⟩,⟨⟨⟨(R u65 Z128 65),(R (R Z5304 u60 60) u124 124),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R Z1172 u24 24),Z6576,(R Z1172 u24 24),(R Z1172 u24 24)⟩,(R u45 Z2089 45),(R u109 (R u93 Z3150 93) 109)⟩,⟨⟨(R u65 Z434 65),(R Z5553 u87 87),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1414,Z6848,Z1414,Z1414⟩,Z2329,Z3505⟩,⟨⟨Z599,(R (R Z5872 u60 60) u124 124),Z599,Z599⟩,⟨(R (R Z1604 u87 87) u96 96),(R (R Z7413 u16 16) u80 80),(R (R Z1604 u87 87) u96 96),(R (R Z1604 u87 87) u96 96)⟩,(R u49 Z2531 49),Z3767⟩,⟨⟨Z957,Z6280,Z957,Z957⟩,⟨Z1856,Z7764,Z1856,Z1856⟩,(R Z2782 u120 120),(R (R Z4918 u60 60) u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R (R Z5055 u60 60) u124 124),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1005,(R (R Z6336 u16 16) u80 80),Z1005,Z1005⟩,Z1924,(R u56 Z2846 56)⟩,⟨⟨(R u72 Z186 72),Z5381,(R u72 Z186 72),(R u72 Z186 72)⟩,⟨Z1330,Z6640,Z1330,Z1330⟩,Z2218,(R u64 (R u56 Z3278 56) 64)⟩,⟨⟨(R Z509 u106 106),Z5663,(R Z509 u106 106),(R Z509 u106 106)⟩,⟨(R u29 Z1477 29),(R (R Z6938 u16 16) u80 80),(R u29 Z1477 29),(R u29 Z1477 29)⟩,(R u45 Z2395 45),Z3615⟩,⟨⟨Z671,Z6032,Z671,Z671⟩,⟨(R Z1762 u106 106),(R (R Z7450 u16 16) u80 80),(R Z1762 u106 106),(R Z1762 u106 106)⟩,(R u49 Z2590 49),Z3881⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R (R Z5145 u60 60) u96 96) u124 124),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u88 Z1032 88),Z6424,(R u88 Z1032 88),(R u88 Z1032 88)⟩,Z1967,Z2990⟩,⟨⟨Z282,(R Z5455 u96 96),Z282,Z282⟩,⟨Z1359,(R (R Z6749 u16 16) u80 80),Z1359,Z1359⟩,Z2246,Z3359⟩,⟨⟨Z546,(R (R (R Z5750 u60 60) u96 96) u124 124),Z546,Z546⟩,⟨(R u93 Z1498 93),Z7091,(R u93 Z1498 93),(R u93 Z1498 93)⟩,(R (R Z2486 u80 80) u128 128),Z3677⟩,⟨⟨(R Z772 u80 80),Z6144,(R Z772 u80 80),(R Z772 u80 80)⟩,⟨Z1823,(R (R Z7474 u16 16) u80 80),Z1823,Z1823⟩,(R (R Z2675 u120 120) u124 124),(R Z4513 u96 96)⟩⟩,⟨⟨⟨(R u1 Z92 1),(R (R Z5255 u60 60) u124 124),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R u88 Z1125 88),Z6536,(R u88 Z1125 88),(R u88 Z1125 88)⟩,(R u39 Z2002 39),Z3044⟩,⟨⟨(R u88 (R u72 Z385 72) 88),(R Z5527 u87 87),(R u88 (R u72 Z385 72) 88),(R u88 (R u72 Z385 72) 88)⟩,⟨Z1401,Z6800,Z1401,Z1401⟩,(R u109 Z2315 109),Z3462⟩,⟨⟨Z568,(R (R Z5808 u60 60) u124 124),Z568,Z568⟩,⟨(R u93 Z1535 93),Z7323,(R u93 Z1535 93),(R u93 Z1535 93)⟩,(R u113 Z2517 113),Z3733⟩,⟨⟨Z924,Z6220,Z924,Z924⟩,⟨Z1839,Z7734,Z1839,Z1839⟩,(R u56 Z2746 56),(R (R Z4683 u60 60) u124 124)⟩⟩,⟨⟨⟨Z141,(R (R Z5329 u87 87) u96 96),Z141,Z141⟩,⟨(R u29 Z1255 29),Z6585,(R u29 Z1255 29),(R u29 Z1255 29)⟩,Z2150,Z3202⟩,⟨⟨Z455,(R (R (R (R Z5569 u60 60) u87 87) u106 106) u124 124),Z455,Z455⟩,⟨Z1424,Z6852,Z1424,Z1424⟩,(R u45 Z2335 45),Z3533⟩,⟨⟨Z606,Z5960,Z606,Z606⟩,⟨(R u49 (R u1 Z1678 1) 49),(R (R Z7419 u16 16) u80 80),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,(R u113 Z2551 113),Z3794⟩,⟨⟨Z970,(R (R Z6298 u16 16) u80 80),Z970,Z970⟩,⟨Z1860,Z7776,Z1860,Z1860⟩,(R Z2786 u120 120),Z4940⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R (R Z4976 u60 60) u87 87) u124 124),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z986,(R (R Z6311 u16 16) u80 80),Z986,Z986⟩,⟨Z1865,Z7792,Z1865,Z1865⟩,(R u39 Z2801 39)⟩,⟨⟨Z165,(R Z5345 u106 106),Z165,Z165⟩,⟨(R u93 Z1299 93),Z6604,(R u93 Z1299 93),(R u93 Z1299 93)⟩,Z2158,Z3209⟩,⟨⟨Z478,(R Z5580 u87 87),Z478,Z478⟩,⟨Z1442,Z6863,Z1442,Z1442⟩,(R u109 Z2357 109),Z3543⟩,⟨⟨Z615,Z5980,Z615,Z615⟩,⟨(R u113 (R u65 Z1705 65) 113),(R (R Z7437 u16 16) u80 80),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,(R u113 Z2556 113),Z3826⟩⟩,⟨⟨⟨(R u65 Z32 65),Z5093,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u88 Z1020 88),(R (R Z6344 u16 16) u80 80),(R u88 Z1020 88),(R u88 Z1020 88)⟩,Z1943,(R u64 (R u56 Z2857 56) 64)⟩,⟨⟨(R u65 Z221 65),(R (R (R Z5400 u60 60) u106 106) u124 124),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1345,Z6664,Z1345,Z1345⟩,Z2224,Z3319⟩,⟨⟨Z519,(R (R Z5705 u60 60) u124 124),Z519,Z519⟩,⟨(R u93 Z1486 93),(R (R Z7053 u16 16) u80 80),(R u93 Z1486 93),(R u93 Z1486 93)⟩,(R u109 Z2412 109),Z3637⟩,⟨⟨Z696,Z6052,Z696,Z696⟩,⟨Z1811,(R (R Z7456 u16 16) u80 80),Z1811,Z1811⟩,(R u113 Z2605 113),(R Z4147 u96 96)⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z5184 u60 60) u124 124),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u29 Z1056 29),Z6444,(R u29 Z1056 29),(R u29 Z1056 29)⟩,Z1974,(R Z2997 u106 106)⟩,⟨⟨(R u72 Z289 72),(R Z5474 u106 106),(R u72 Z289 72),(R u72 Z289 72)⟩,⟨Z1369,(R (R Z6782 u16 16) u80 80),Z1369,Z1369⟩,Z2273,Z3417⟩,⟨⟨Z555,Z5760,Z555,Z555⟩,⟨(R u29 Z1504 29),(R (R Z7196 u16 16) u80 80),(R u29 Z1504 29),(R u29 Z1504 29)⟩,(R u113 Z2506 113),Z3684⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z6178,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1828,(R (R Z7481 u16 16) u80 80),Z1828,Z1828⟩,(R (R Z2680 u120 120) u124 124),(R (R (R Z4543 u60 60) u96 96) u124 124)⟩⟩,⟨⟨⟨(R u65 Z115 65),(R (R Z5274 u60 60) u124 124),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u88 Z1136 88),Z6548,(R u88 Z1136 88),(R u88 Z1136 88)⟩,(R u56 (R u39 Z2038 39) 56),(R Z3050 u124 124)⟩,⟨⟨(R u88 (R u72 Z395 72) 88),(R (R Z5536 u87 87) u96 96),(R u88 (R u72 Z395 72) 88),(R u88 (R u72 Z395 72) 88)⟩,⟨Z1407,Z6839,Z1407,Z1407⟩,(R u109 Z2320 109),Z3489⟩,⟨⟨Z580,(R Z5846 u106 106),Z580,Z580⟩,⟨(R u29 Z1564 29),(R (R Z7402 u16 16) u80 80),(R u29 Z1564 29),(R u29 Z1564 29)⟩,(R u49 Z2523 49),Z3741⟩,⟨⟨Z933,Z6244,Z933,Z933⟩,⟨Z1849,Z7742,Z1849,Z1849⟩,Z2768,(R (R Z4722 u60 60) u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z5006 u96 96),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z992,(R (R Z6318 u16 16) u80 80),Z992,Z992⟩,⟨Z1869,Z7818,Z1869,Z1869⟩,(R (R (R Z2836 u87 87) u103 103) u120 120)⟩,⟨⟨(R u72 Z174 72),(R Z5364 u96 96),(R u72 Z174 72),(R u72 Z174 72)⟩,⟨Z1318,Z6613,Z1318,Z1318⟩,Z2197,(R Z3260 u128 128)⟩,⟨⟨Z491,(R (R (R Z5605 u60 60) u96 96) u124 124),Z491,Z491⟩,⟨(R (R Z1462 u96 96) u124 124),Z6870,(R (R Z1462 u96 96) u124 124),(R (R Z1462 u96 96) u124 124)⟩,(R u109 Z2364 109),Z3581⟩,⟨⟨(R u45 (R u29 Z634 29) 45),Z6000,(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨Z1734,(R (R Z7442 u16 16) u80 80),Z1734,Z1734⟩,(R u49 Z2576 49),Z3857⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z5106 u87 87),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1024,Z6408,Z1024,Z1024⟩,Z1951,(R u49 Z2902 49)⟩,⟨⟨Z247,(R (R Z5416 u60 60) u124 124),Z247,Z247⟩,⟨Z1351,Z6692,Z1351,Z1351⟩,Z2237,Z3328⟩,⟨⟨Z536,(R (R (R Z5722 u60 60) u96 96) u124 124),Z536,Z536⟩,⟨(R u93 Z1490 93),(R (R Z7073 u16 16) u80 80),(R u93 Z1490 93),(R u93 Z1490 93)⟩,Z2435,Z3644⟩,⟨⟨Z741,Z6080,Z741,Z741⟩,⟨Z1815,(R (R Z7462 u16 16) u80 80),Z1815,Z1815⟩,(R u113 Z2615 113),(R Z4269 u96 96)⟩⟩,⟨⟨⟨(R u65 Z70 65),Z5198,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1095,Z6508,Z1095,Z1095⟩,(R u39 Z1984 39),Z3012⟩,⟨⟨Z314,Z5497,Z314,Z314⟩,⟨Z1389,(R (R Z6786 u16 16) u80 80),Z1389,Z1389⟩,(R (R Z2291 u106 106) u124 124),Z3434⟩,⟨⟨Z560,(R (R Z5780 u60 60) u124 124),Z560,Z560⟩,⟨(R u29 Z1508 29),Z7279,(R u29 Z1508 29),(R u29 Z1508 29)⟩,(R u113 Z2510 113),Z3716⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z6196,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1832,Z7495,Z1832,Z1832⟩,(R u113 Z2714 113),(R (R Z4580 u60 60) u124 124)⟩⟩,⟨⟨⟨(R u65 Z125 65),Z5283,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1166,Z6564,Z1166,Z1166⟩,(R u72 Z2071 72),(R u45 (R u29 Z3121 29) 45)⟩,⟨⟨(R u1 Z408 1),(R (R (R Z5548 u60 60) u87 87) u124 124),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1411,Z6843,Z1411,Z1411⟩,(R u109 Z2325 109),Z3498⟩,⟨⟨Z593,(R (R Z5861 u60 60) u124 124),Z593,Z593⟩,⟨(R u93 Z1591 93),(R (R Z7407 u16 16) u80 80),(R u93 Z1591 93),(R u93 Z1591 93)⟩,(R u49 Z2528 49),Z3760⟩,⟨⟨Z943,Z6268,Z943,Z943⟩,⟨Z1853,Z7754,Z1853,Z1853⟩,Z2779,(R (R Z4727 u60 60) u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z5036 u106 106),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z999,(R (R Z6328 u16 16) u80 80),Z999,Z999⟩,(R u109 Z1905 109),(R u64 (R u56 Z2842 56) 64)⟩,⟨⟨Z182,(R Z5375 u106 106),Z182,Z182⟩,⟨Z1325,Z6630,Z1325,Z1325⟩,Z2211,(R u64 Z3268 64)⟩,⟨⟨Z502,(R (R Z5650 u60 60) u124 124),Z502,Z502⟩,⟨(R u29 Z1470 29),(R (R Z6933 u16 16) u80 80),(R u29 Z1470 29),(R u29 Z1470 29)⟩,(R u45 Z2386 45),Z3595⟩,⟨⟨(R u109 (R u93 Z660 93) 109),Z6016,(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R Z1759 u106 106),(R (R Z7447 u16 16) u80 80),(R Z1759 u106 106),(R Z1759 u106 106)⟩,(R u49 Z2587 49),Z3874⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R Z5124 u60 60) u124 124),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1029,Z6416,Z1029,Z1029⟩,Z1962,Z2946⟩,⟨⟨(R Z270 u8 8),Z5441,(R Z270 u8 8),(R Z270 u8 8)⟩,⟨Z1356,(R (R Z6716 u16 16) u80 80),Z1356,Z1356⟩,Z2242,Z3351⟩,⟨⟨Z543,(R Z5742 u96 96),Z543,Z543⟩,⟨(R u93 Z1494 93),(R (R Z7078 u16 16) u80 80),(R u93 Z1494 93),(R u93 Z1494 93)⟩,(R Z2483 u80 80),Z3672⟩,⟨⟨Z750,(R (R Z6112 u16 16) u80 80),Z750,Z750⟩,⟨Z1820,(R (R Z7468 u16 16) u80 80),Z1820,Z1820⟩,Z2628,Z4280⟩⟩,⟨⟨⟨(R u1 Z89 1),Z5220,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R Z1119 u24 24),Z6524,(R Z1119 u24 24),(R Z1119 u24 24)⟩,(R u39 Z1998 39),Z3038⟩,⟨⟨(R u72 Z331 72),(R (R Z5507 u60 60) u124 124),(R u72 Z331 72),(R u72 Z331 72)⟩,⟨Z1395,(R (R Z6791 u16 16) u80 80),Z1395,Z1395⟩,(R u45 Z2312 45),Z3455⟩,⟨⟨Z564,(R Z5800 u106 106),Z564,Z564⟩,⟨(R u93 Z1532 93),(R (R Z7301 u16 16) u80 80),(R u93 Z1532 93),(R u93 Z1532 93)⟩,(R u113 Z2514 113),Z3724⟩,⟨⟨Z907,Z6210,Z907,Z907⟩,⟨Z1836,Z7590,Z1836,Z1836⟩,Z2734,(R (R Z4611 u60 60) u124 124)⟩⟩,⟨⟨⟨(R u65 Z129 65),(R (R Z5310 u60 60) u124 124),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R Z1173 u24 24),Z6578,(R Z1173 u24 24),(R Z1173 u24 24)⟩,(R u45 Z2090 45),(R u109 (R u93 Z3151 93) 109)⟩,⟨⟨(R u65 Z440 65),(R (R (R Z5556 u60 60) u87 87) u124 124),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1416,Z6849,Z1416,Z1416⟩,(R u45 Z2331 45),Z3506⟩,⟨⟨Z600,Z5902,Z600,Z600⟩,⟨(R (R Z1627 u16 16) u24 24),(R (R Z7415 u16 16) u80 80),(R (R Z1627 u16 16) u24 24),(R (R Z1627 u16 16) u24 24)⟩,(R u49 Z2532 49),Z3773⟩,⟨⟨Z959,Z6284,Z959,Z959⟩,⟨Z1857,Z7769,Z1857,Z1857⟩,(R Z2783 u120 120),Z4931⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R (R Z5070 u60 60) u124 124),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1009,(R (R Z6340 u16 16) u80 80),Z1009,Z1009⟩,Z1931,(R u64 (R u56 Z2848 56) 64)⟩,⟨⟨Z187,(R Z5383 u106 106),Z187,Z187⟩,⟨Z1335,Z6644,Z1335,Z1335⟩,Z2219,(R u64 (R u56 Z3279 56) 64)⟩,⟨⟨(R Z510 u106 106),(R (R Z5677 u60 60) u124 124),(R Z510 u106 106),(R Z510 u106 106)⟩,⟨(R u29 Z1481 29),(R (R Z6940 u16 16) u80 80),(R u29 Z1481 29),(R u29 Z1481 29)⟩,(R u45 (R u39 Z2396 39) 45),Z3620⟩,⟨⟨(R Z692 u16 16),Z6036,(R Z692 u16 16),(R Z692 u16 16)⟩,⟨(R Z1763 u106 106),(R (R Z7451 u16 16) u80 80),(R Z1763 u106 106),(R Z1763 u106 106)⟩,(R u49 Z2591 49),Z3884⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z5146 u96 96),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u88 Z1033 88),Z6428,(R u88 Z1033 88),(R u88 Z1033 88)⟩,Z1969,(R (R Z2993 u106 106) u124 124)⟩,⟨⟨(R u72 Z284 72),(R (R (R Z5461 u60 60) u96 96) u124 124),(R u72 Z284 72),(R u72 Z284 72)⟩,⟨Z1360,Z6766,Z1360,Z1360⟩,Z2249,Z3373⟩,⟨⟨Z547,(R (R (R Z5751 u60 60) u96 96) u124 124),Z547,Z547⟩,⟨(R u93 Z1499 93),Z7130,(R u93 Z1499 93),(R u93 Z1499 93)⟩,(R (R Z2487 u80 80) u128 128),Z3679⟩,⟨⟨(R Z773 u80 80),Z6146,(R Z773 u80 80),(R Z773 u80 80)⟩,⟨Z1824,(R (R Z7475 u16 16) u80 80),Z1824,Z1824⟩,(R (R Z2676 u120 120) u124 124),(R Z4516 u96 96)⟩⟩,⟨⟨⟨(R u1 Z100 1),Z5256,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R u88 Z1132 88),Z6540,(R u88 Z1132 88),(R u88 Z1132 88)⟩,Z2030,(R Z3046 u124 124)⟩,⟨⟨(R u72 Z386 72),(R (R (R Z5529 u60 60) u87 87) u124 124),(R u72 Z386 72),(R u72 Z386 72)⟩,⟨Z1402,Z6807,Z1402,Z1402⟩,(R u109 Z2316 109),Z3464⟩,⟨⟨Z569,(R (R Z5814 u60 60) u124 124),Z569,Z569⟩,⟨(R u93 Z1536 93),Z7383,(R u93 Z1536 93),(R u93 Z1536 93)⟩,(R u113 Z2518 113),Z3735⟩,⟨⟨Z927,Z6224,Z927,Z927⟩,⟨Z1845,Z7735,Z1845,Z1845⟩,(R u56 Z2748 56),(R (R Z4684 u60 60) u124 124)⟩⟩,⟨⟨⟨Z161,(R Z5330 u87 87),Z161,Z161⟩,⟨(R u93 Z1281 93),Z6587,(R u93 Z1281 93),(R u93 Z1281 93)⟩,Z2151,(R Z3205 u128 128)⟩,⟨⟨Z459,(R Z5572 u87 87),Z459,Z459⟩,⟨Z1425,Z6853,Z1425,Z1425⟩,(R u45 Z2336 45),Z3534⟩,⟨⟨Z607,Z5964,Z607,Z607⟩,⟨(R u49 (R u1 Z1679 1) 49),(R (R Z7421 u16 16) u80 80),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,(R u113 Z2552 113),Z3797⟩,⟨⟨Z971,(R (R Z6300 u16 16) u80 80),Z971,Z971⟩,⟨Z1861,Z7777,Z1861,Z1861⟩,Z2787,Z4942⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),(R (R Z4988 u60 60) u124 124),(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R Z988 u87 87),(R (R Z6312 u16 16) u80 80),(R Z988 u87 87),(R Z988 u87 87)⟩,⟨Z1866,Z7797,Z1866,Z1866⟩,(R u39 Z2807 39)⟩,⟨⟨(R Z166 u8 8),(R (R Z5349 u60 60) u124 124),(R Z166 u8 8),(R Z166 u8 8)⟩,⟨Z1307,Z6606,Z1307,Z1307⟩,Z2159,Z3211⟩,⟨⟨Z483,(R (R (R Z5584 u60 60) u87 87) u124 124),Z483,Z483⟩,⟨Z1447,Z6864,Z1447,Z1447⟩,(R u109 Z2358 109),Z3564⟩,⟨⟨(R Z616 u80 80),Z5988,(R Z616 u80 80),(R Z616 u80 80)⟩,⟨Z1723,(R (R Z7438 u16 16) u80 80),Z1723,Z1723⟩,(R u113 Z2557 113),Z3830⟩⟩,⟨⟨⟨(R u65 Z34 65),Z5097,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u88 Z1021 88),Z6362,(R u88 Z1021 88),(R u88 Z1021 88)⟩,Z1945,(R u56 (R Z2863 u24 24) 56)⟩,⟨⟨(R u65 Z227 65),(R Z5401 u106 106),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1347,Z6668,Z1347,Z1347⟩,Z2225,Z3320⟩,⟨⟨Z522,(R (R Z5706 u60 60) u124 124),Z522,Z522⟩,⟨(R u93 Z1487 93),(R (R Z7068 u16 16) u80 80),(R u93 Z1487 93),(R u93 Z1487 93)⟩,(R u109 Z2420 109),Z3639⟩,⟨⟨(R Z719 u80 80),Z6060,(R Z719 u80 80),(R Z719 u80 80)⟩,⟨(R Z1812 u103 103),(R (R Z7457 u16 16) u80 80),(R Z1812 u103 103),(R Z1812 u103 103)⟩,(R u113 Z2612 113),(R (R Z4179 u60 60) u124 124)⟩⟩,⟨⟨⟨(R u65 Z67 65),Z5186,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u29 Z1057 29),Z6496,(R u29 Z1057 29),(R u29 Z1057 29)⟩,Z1975,(R (R Z2998 u106 106) u124 124)⟩,⟨⟨Z293,(R (R Z5478 u60 60) u124 124),Z293,Z293⟩,⟨Z1380,(R (R Z6783 u16 16) u80 80),Z1380,Z1380⟩,Z2275,Z3422⟩,⟨⟨Z556,(R (R (R Z5771 u60 60) u106 106) u124 124),Z556,Z556⟩,⟨(R u29 Z1505 29),(R (R Z7198 u16 16) u80 80),(R u29 Z1505 29),(R u29 Z1505 29)⟩,(R u113 Z2507 113),Z3688⟩,⟨⟨(R u49 (R u1 Z849 1) 49),Z6182,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1829,(R (R Z7484 u16 16) u80 80),Z1829,Z1829⟩,(R u49 Z2682 49),(R (R (R Z4544 u60 60) u96 96) u124 124)⟩⟩,⟨⟨⟨(R u65 Z116 65),Z5275,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u88 Z1137 88),Z6552,(R u88 Z1137 88),(R u88 Z1137 88)⟩,(R u56 Z2042 56),Z3051⟩,⟨⟨(R u88 (R u72 Z398 72) 88),(R (R (R (R Z5539 u60 60) u87 87) u96 96) u124 124),(R u88 (R u72 Z398 72) 88),(R u88 (R u72 Z398 72) 88)⟩,⟨Z1408,Z6840,Z1408,Z1408⟩,(R u109 Z2321 109),Z3491⟩,⟨⟨Z581,(R (R (R Z5850 u60 60) u106 106) u124 124),Z581,Z581⟩,⟨(R u29 Z1565 29),(R (R Z7403 u16 16) u80 80),(R u29 Z1565 29),(R u29 Z1565 29)⟩,(R u49 Z2524 49),Z3756⟩,⟨⟨Z934,Z6252,Z934,Z934⟩,⟨Z1850,Z7748,Z1850,Z1850⟩,Z2769,(R (R Z4723 u60 60) u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R (R Z5009 u60 60) u96 96) u124 124),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z993,(R (R Z6322 u16 16) u80 80),Z993,Z993⟩,⟨Z1870,Z7819,Z1870,Z1870⟩,(R (R (R Z2837 u87 87) u103 103) u120 120)⟩,⟨⟨Z175,(R (R Z5366 u96 96) u106 106),Z175,Z175⟩,⟨Z1321,Z6616,Z1321,Z1321⟩,Z2198,(R Z3261 u128 128)⟩,⟨⟨Z496,(R Z5606 u96 96),Z496,Z496⟩,⟨(R Z1463 u124 124),Z6875,(R Z1463 u124 124),(R Z1463 u124 124)⟩,(R u109 Z2365 109),Z3582⟩,⟨⟨(R u45 (R u29 Z637 29) 45),Z6004,(R u45 (R u29 Z637 29) 45),(R u45 (R u29 Z637 29) 45)⟩,⟨Z1735,(R (R Z7444 u16 16) u80 80),Z1735,Z1735⟩,(R u49 Z2577 49),Z3861⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z5110 u87 87),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u88 Z1026 88),Z6410,(R u88 Z1026 88),(R u88 Z1026 88)⟩,Z1956,(R u113 Z2921 113)⟩,⟨⟨Z265,(R (R (R Z5428 u60 60) u87 87) u124 124),Z265,Z265⟩,⟨Z1353,Z6694,Z1353,Z1353⟩,Z2238,Z3333⟩,⟨⟨Z539,(R (R Z5732 u96 96) u106 106),Z539,Z539⟩,⟨(R u93 Z1491 93),(R (R Z7074 u16 16) u80 80),(R u93 Z1491 93),(R u93 Z1491 93)⟩,(R Z2457 u16 16),Z3649⟩,⟨⟨(R Z746 u16 16),Z6084,(R Z746 u16 16),(R Z746 u16 16)⟩,⟨(R Z1817 u103 103),(R (R Z7463 u16 16) u80 80),(R Z1817 u103 103),(R Z1817 u103 103)⟩,(R u113 Z2616 113),Z4275⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z5205 u60 60) u124 124),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1101,Z6512,Z1101,Z1101⟩,(R u39 Z1987 39),Z3018⟩,⟨⟨(R u39 Z316 39),(R (R Z5500 u60 60) u124 124),(R u39 Z316 39),(R u39 Z316 39)⟩,⟨Z1391,(R (R Z6787 u16 16) u80 80),Z1391,Z1391⟩,(R (R Z2292 u106 106) u124 124),Z3451⟩,⟨⟨Z561,(R (R Z5786 u60 60) u124 124),Z561,Z561⟩,⟨(R u29 Z1509 29),(R (R Z7296 u16 16) u80 80),(R u29 Z1509 29),(R u29 Z1509 29)⟩,(R u113 Z2511 113),Z3718⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z6200,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1833,Z7516,Z1833,Z1833⟩,(R u113 Z2719 113),Z4584⟩⟩,⟨⟨⟨(R u65 Z126 65),(R (R (R Z5295 u60 60) u106 106) u124 124),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1167,Z6572,Z1167,Z1167⟩,(R u72 Z2074 72),(R u109 (R u93 Z3141 93) 109)⟩,⟨⟨(R u1 Z421 1),(R Z5549 u87 87),(R u1 Z421 1),(R u1 Z421 1)⟩,⟨Z1412,Z6844,Z1412,Z1412⟩,(R u109 Z2326 109),Z3500⟩,⟨⟨Z594,(R (R Z5866 u60 60) u124 124),Z594,Z594⟩,⟨(R u93 Z1592 93),(R (R Z7409 u16 16) u80 80),(R u93 Z1592 93),(R u93 Z1592 93)⟩,(R u49 Z2529 49),Z3763⟩,⟨⟨Z953,Z6272,Z953,Z953⟩,⟨Z1854,Z7755,Z1854,Z1854⟩,Z2780,(R (R Z4728 u60 60) u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z5048 u60 60) u124 124),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1003,(R (R Z6332 u16 16) u80 80),Z1003,Z1003⟩,(R u109 Z1906 109),(R u56 Z2843 56)⟩,⟨⟨(R u72 Z184 72),(R (R Z5379 u60 60) u124 124),(R u72 Z184 72),(R u72 Z184 72)⟩,⟨Z1327,Z6632,Z1327,Z1327⟩,Z2212,(R u64 (R u56 Z3272 56) 64)⟩,⟨⟨(R Z507 u106 106),(R (R Z5651 u60 60) u124 124),(R Z507 u106 106),(R Z507 u106 106)⟩,⟨(R u29 Z1472 29),(R (R Z6935 u16 16) u80 80),(R u29 Z1472 29),(R u29 Z1472 29)⟩,(R u45 (R u39 Z2393 39) 45),Z3613⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z6020,(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R Z1760 u106 106),(R (R Z7448 u16 16) u80 80),(R Z1760 u106 106),(R Z1760 u106 106)⟩,(R u49 Z2588 49),Z3875⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R Z5135 u60 60) u124 124),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1030,Z6420,Z1030,Z1030⟩,Z1963,Z2965⟩,⟨⟨(R u72 Z275 72),(R (R Z5451 u60 60) u124 124),(R u72 Z275 72),(R u72 Z275 72)⟩,⟨Z1357,(R (R Z6733 u16 16) u80 80),Z1357,Z1357⟩,Z2243,Z3352⟩,⟨⟨Z544,(R (R (R Z5744 u60 60) u96 96) u124 124),Z544,Z544⟩,⟨(R u93 Z1495 93),(R (R Z7080 u16 16) u80 80),(R u93 Z1495 93),(R u93 Z1495 93)⟩,(R (R Z2484 u80 80) u128 128),Z3674⟩,⟨⟨Z767,Z6132,Z767,Z767⟩,⟨Z1821,(R (R Z7470 u16 16) u80 80),Z1821,Z1821⟩,(R u56 Z2647 56),Z4331⟩⟩,⟨⟨⟨(R u1 Z90 1),(R (R (R Z5232 u60 60) u87 87) u124 124),(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R u88 Z1122 88),Z6528,(R u88 Z1122 88),(R u88 Z1122 88)⟩,(R u39 Z1999 39),Z3042⟩,⟨⟨(R (R Z352 u87 87) u103 103),(R (R (R Z5518 u60 60) u87 87) u124 124),(R (R Z352 u87 87) u103 103),(R (R Z352 u87 87) u103 103)⟩,⟨Z1396,Z6793,Z1396,Z1396⟩,(R u109 Z2313 109),Z3458⟩,⟨⟨Z565,(R (R Z5804 u60 60) u124 124),Z565,Z565⟩,⟨(R u93 Z1533 93),(R (R Z7303 u16 16) u80 80),(R u93 Z1533 93),(R u93 Z1533 93)⟩,(R u113 Z2515 113),Z3725⟩,⟨⟨Z922,Z6212,Z922,Z922⟩,⟨Z1837,Z7719,Z1837,Z1837⟩,(R u56 Z2736 56),Z4620⟩⟩,⟨⟨⟨(R u65 Z130 65),(R (R Z5311 u60 60) u124 124),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u88 (R u72 Z1239 72) 88),Z6580,(R u88 (R u72 Z1239 72) 88),(R u88 (R u72 Z1239 72) 88)⟩,(R Z2133 u106 106),(R u64 Z3169 64)⟩,⟨⟨(R u65 Z441 65),(R Z5558 u87 87),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1419,Z6850,Z1419,Z1419⟩,(R u45 Z2333 45),Z3528⟩,⟨⟨Z601,Z5926,Z601,Z601⟩,⟨(R u49 (R u1 Z1669 1) 49),(R (R Z7416 u16 16) u80 80),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,(R u113 Z2549 113),Z3774⟩,⟨⟨Z960,Z6288,Z960,Z960⟩,⟨Z1858,Z7770,Z1858,Z1858⟩,(R Z2784 u120 120),(R (R Z4934 u60 60) u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z5075,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u88 Z1016 88),(R (R Z6341 u16 16) u80 80),(R u88 Z1016 88),(R u88 Z1016 88)⟩,Z1936,(R u64 (R u56 Z2851 56) 64)⟩,⟨⟨Z191,(R (R Z5387 u60 60) u124 124),Z191,Z191⟩,⟨Z1337,Z6648,Z1337,Z1337⟩,Z2220,(R u64 (R u56 Z3284 56) 64)⟩,⟨⟨(R Z511 u106 106),Z5678,(R Z511 u106 106),(R Z511 u106 106)⟩,⟨(R u29 Z1483 29),(R (R Z6941 u16 16) u80 80),(R u29 Z1483 29),(R u29 Z1483 29)⟩,(R u45 (R u39 Z2397 39) 45),Z3632⟩,⟨⟨(R Z693 u16 16),Z6040,(R Z693 u16 16),(R Z693 u16 16)⟩,⟨Z1765,(R (R Z7453 u16 16) u80 80),Z1765,Z1765⟩,(R u113 Z2602 113),Z3885⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R Z5162 u60 60) u124 124),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u88 Z1034 88),Z6432,(R u88 Z1034 88),(R u88 Z1034 88)⟩,Z1971,(R Z2994 u124 124)⟩,⟨⟨(R u72 Z285 72),(R Z5466 u106 106),(R u72 Z285 72),(R u72 Z285 72)⟩,⟨Z1362,Z6770,Z1362,Z1362⟩,Z2255,Z3375⟩,⟨⟨Z548,(R Z5754 u106 106),Z548,Z548⟩,⟨(R u29 Z1501 29),Z7148,(R u29 Z1501 29),(R u29 Z1501 29)⟩,(R u49 Z2490 49),Z3680⟩,⟨⟨(R Z774 u80 80),Z6148,(R Z774 u80 80),(R Z774 u80 80)⟩,⟨Z1825,(R (R Z7477 u16 16) u80 80),Z1825,Z1825⟩,(R Z2677 u120 120),(R Z4519 u96 96)⟩⟩,⟨⟨⟨(R u1 Z102 1),(R Z5258 u96 96),(R u1 Z102 1),(R u1 Z102 1)⟩,⟨(R u88 Z1133 88),Z6542,(R u88 Z1133 88),(R u88 Z1133 88)⟩,(R u39 Z2031 39),(R Z3047 u124 124)⟩,⟨⟨(R u88 (R u72 Z389 72) 88),(R Z5531 u87 87),(R u88 (R u72 Z389 72) 88),(R u88 (R u72 Z389 72) 88)⟩,⟨Z1403,Z6809,Z1403,Z1403⟩,(R u109 Z2317 109),Z3465⟩,⟨⟨Z573,(R (R Z5815 u60 60) u124 124),Z573,Z573⟩,⟨(R u29 Z1554 29),(R (R Z7398 u16 16) u80 80),(R u29 Z1554 29),(R u29 Z1554 29)⟩,(R u113 Z2519 113),Z3737⟩,⟨⟨Z930,Z6228,Z930,Z930⟩,⟨Z1846,Z7736,Z1846,Z1846⟩,(R u56 Z2749 56),(R (R Z4698 u60 60) u124 124)⟩⟩,⟨⟨⟨(R Z162 u8 8),(R Z5335 u87 87),(R Z162 u8 8),(R Z162 u8 8)⟩,⟨(R u93 Z1286 93),Z6588,(R u93 Z1286 93),(R u93 Z1286 93)⟩,Z2152,(R Z3206 u128 128)⟩,⟨⟨Z471,(R (R (R Z5574 u60 60) u87 87) u124 124),Z471,Z471⟩,⟨Z1427,Z6856,Z1427,Z1427⟩,(R u45 Z2337 45),Z3536⟩,⟨⟨Z611,Z5968,Z611,Z611⟩,⟨(R u113 (R u65 Z1695 65) 113),(R (R Z7434 u16 16) u80 80),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,(R u113 Z2553 113),Z3799⟩,⟨⟨(R Z983 u87 87),(R (R Z6306 u16 16) u80 80),(R Z983 u87 87),(R Z983 u87 87)⟩,⟨Z1862,Z7778,Z1862,Z1862⟩,(R u56 (R u39 Z2795 39) 56),(R (R Z4949 u60 60) u124 124)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),(R (R Z4999 u60 60) u124 124),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z989,(R (R Z6314 u16 16) u80 80),Z989,Z989⟩,⟨Z1867,Z7809,Z1867,Z1867⟩,(R (R Z2834 u103 103) u120 120)⟩,⟨⟨(R Z167 u8 8),(R (R Z5360 u60 60) u124 124),(R Z167 u8 8),(R Z167 u8 8)⟩,⟨Z1309,Z6608,Z1309,Z1309⟩,Z2189,Z3237⟩,⟨⟨Z486,(R (R (R Z5585 u60 60) u87 87) u124 124),Z486,Z486⟩,⟨Z1453,Z6865,Z1453,Z1453⟩,(R u109 Z2359 109),Z3574⟩,⟨⟨(R Z617 u80 80),Z5992,(R Z617 u80 80),(R Z617 u80 80)⟩,⟨Z1729,(R (R Z7439 u16 16) u80 80),Z1729,Z1729⟩,(R u113 Z2558 113),Z3850⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R Z5099 u60 60) u124 124),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u88 Z1022 88),Z6366,(R u88 Z1022 88),(R u88 Z1022 88)⟩,Z1946,(R u49 Z2895 49)⟩,⟨⟨(R u65 Z233 65),(R (R Z5405 u60 60) u124 124),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1348,Z6676,Z1348,Z1348⟩,Z2235,Z3323⟩,⟨⟨Z531,(R Z5708 u96 96),Z531,Z531⟩,⟨(R u93 Z1488 93),(R (R Z7071 u16 16) u80 80),(R u93 Z1488 93),(R u93 Z1488 93)⟩,(R u109 Z2421 109),Z3641⟩,⟨⟨(R Z720 u80 80),Z6068,(R Z720 u80 80),(R Z720 u80 80)⟩,⟨(R Z1813 u103 103),(R (R Z7459 u16 16) u80 80),(R Z1813 u103 103),(R Z1813 u103 103)⟩,(R u113 Z2613 113),(R (R Z4243 u60 60) u124 124)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z5190 u60 60) u124 124),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u93 Z1077 93),Z6500,(R u93 Z1077 93),(R u93 Z1077 93)⟩,Z1976,Z2999⟩,⟨⟨Z298,(R (R (R Z5491 u60 60) u106 106) u124 124),Z298,Z298⟩,⟨Z1383,(R (R Z6784 u16 16) u80 80),Z1383,Z1383⟩,Z2286,Z3424⟩,⟨⟨Z557,(R Z5772 u106 106),Z557,Z557⟩,⟨(R u29 Z1506 29),(R (R Z7200 u16 16) u80 80),(R u29 Z1506 29),(R u29 Z1506 29)⟩,(R u113 Z2508 113),Z3708⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z6184,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1830,(R (R Z7486 u16 16) u80 80),Z1830,Z1830⟩,(R u113 Z2708 113),(R Z4547 u96 96)⟩⟩,⟨⟨⟨(R u65 Z117 65),Z5276,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1140,Z6556,Z1140,Z1140⟩,(R u56 Z2044 56),Z3105⟩,⟨⟨(R (R u72 Z401 72) u80 80),(R (R Z5541 u87 87) u96 96),(R (R u72 Z401 72) u80 80),(R (R u72 Z401 72) u80 80)⟩,⟨Z1409,Z6841,Z1409,Z1409⟩,(R u109 Z2323 109),Z3495⟩,⟨⟨Z585,(R (R (R Z5851 u60 60) u106 106) u124 124),Z585,Z585⟩,⟨(R u29 Z1566 29),(R (R Z7405 u16 16) u80 80),(R u29 Z1566 29),(R u29 Z1566 29)⟩,(R u49 Z2525 49),Z3758⟩,⟨⟨Z936,Z6256,Z936,Z936⟩,⟨Z1851,Z7749,Z1851,Z1851⟩,Z2770,(R (R Z4724 u60 60) u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z5014 u106 106),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z997,(R (R Z6324 u16 16) u80 80),Z997,Z997⟩,⟨Z1871,Z7838,Z1871,Z1871⟩,(R (R (R Z2838 u87 87) u103 103) u120 120)⟩,⟨⟨(R u72 Z178 72),(R (R (R Z5370 u60 60) u96 96) u124 124),(R u72 Z178 72),(R u72 Z178 72)⟩,⟨Z1322,Z6620,Z1322,Z1322⟩,Z2199,Z3263⟩,⟨⟨Z497,(R (R Z5622 u60 60) u124 124),Z497,Z497⟩,⟨(R (R Z1464 u96 96) u124 124),Z6879,(R (R Z1464 u96 96) u124 124),(R (R Z1464 u96 96) u124 124)⟩,(R u45 Z2383 45),Z3585⟩,⟨⟨(R u45 (R u29 Z638 29) 45),Z6008,(R u45 (R u29 Z638 29) 45),(R u45 (R u29 Z638 29) 45)⟩,⟨Z1736,(R (R Z7445 u16 16) u80 80),Z1736,Z1736⟩,(R u49 Z2578 49),Z3866⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R (R Z5112 u60 60) u87 87) u124 124),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u88 Z1027 88),Z6412,(R u88 Z1027 88),(R u88 Z1027 88)⟩,Z1960,(R u113 Z2927 113)⟩,⟨⟨Z267,(R Z5432 u96 96),Z267,Z267⟩,⟨Z1354,Z6696,Z1354,Z1354⟩,Z2239,Z3335⟩,⟨⟨Z541,(R (R (R (R Z5735 u60 60) u96 96) u106 106) u124 124),Z541,Z541⟩,⟨(R u93 Z1492 93),(R (R Z7075 u16 16) u80 80),(R u93 Z1492 93),(R u93 Z1492 93)⟩,Z2466,Z3653⟩,⟨⟨(R Z747 u16 16),Z6088,(R Z747 u16 16),(R Z747 u16 16)⟩,⟨Z1818,(R (R Z7464 u16 16) u80 80),Z1818,Z1818⟩,(R u113 Z2617 113),Z4276⟩⟩,⟨⟨⟨Z87,Z5213,Z87,Z87⟩,⟨Z1114,Z6516,Z1114,Z1114⟩,(R u39 Z1990 39),(R Z3023 u60 60)⟩,⟨⟨(R u39 Z320 39),Z5502,(R u39 Z320 39),(R u39 Z320 39)⟩,⟨Z1392,(R (R Z6788 u16 16) u80 80),Z1392,Z1392⟩,(R (R Z2294 u106 106) u124 124),Z3452⟩,⟨⟨Z562,(R (R Z5787 u60 60) u124 124),Z562,Z562⟩,⟨(R u29 Z1510 29),(R (R Z7298 u16 16) u80 80),(R u29 Z1510 29),(R u29 Z1510 29)⟩,(R u113 Z2512 113),Z3719⟩,⟨⟨Z904,Z6204,Z904,Z904⟩,⟨Z1834,Z7553,Z1834,Z1834⟩,(R u113 Z2720 113),Z4587⟩⟩,⟨⟨⟨(R u65 Z127 65),(R (R Z5300 u60 60) u124 124),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R Z1171 u24 24),Z6574,(R Z1171 u24 24),(R Z1171 u24 24)⟩,(R u45 Z2084 45),(R u109 (R u93 Z3147 93) 109)⟩,⟨⟨Z429,(R Z5550 u87 87),Z429,Z429⟩,⟨Z1413,Z6845,Z1413,Z1413⟩,(R u109 Z2328 109),Z3503⟩,⟨⟨Z595,(R (R Z5867 u60 60) u124 124),Z595,Z595⟩,⟨(R u93 Z1595 93),(R (R Z7412 u16 16) u80 80),(R u93 Z1595 93),(R u93 Z1595 93)⟩,(R u49 Z2530 49),Z3765⟩,⟨⟨Z954,Z6276,Z954,Z954⟩,⟨Z1855,Z7760,Z1855,Z1855⟩,(R Z2781 u120 120),Z4731⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R (R Z5054 u60 60) u124 124),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1004,(R (R Z6334 u16 16) u80 80),Z1004,Z1004⟩,(R Z1920 u103 103),(R u64 (R u56 Z2845 56) 64)⟩,⟨⟨(R u72 Z185 72),Z5380,(R u72 Z185 72),(R u72 Z185 72)⟩,⟨Z1328,Z6636,Z1328,Z1328⟩,Z2217,(R u64 (R u56 Z3273 56) 64)⟩,⟨⟨(R Z508 u106 106),(R (R (R Z5660 u60 60) u96 96) u124 124),(R Z508 u106 106),(R Z508 u106 106)⟩,⟨(R u29 Z1474 29),(R (R Z6936 u16 16) u80 80),(R u29 Z1474 29),(R u29 Z1474 29)⟩,(R u45 Z2394 45),Z3614⟩,⟨⟨(R u109 (R u93 Z664 93) 109),Z6024,(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨Z1761,(R (R Z7449 u16 16) u80 80),Z1761,Z1761⟩,(R u49 Z2589 49),Z3876⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R Z5141 u96 96) u106 106),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1031,Z6422,Z1031,Z1031⟩,Z1966,Z2979⟩,⟨⟨(R u72 Z276 72),Z5452,(R u72 Z276 72),(R u72 Z276 72)⟩,⟨Z1358,Z6739,Z1358,Z1358⟩,Z2244,Z3357⟩,⟨⟨Z545,(R Z5745 u96 96),Z545,Z545⟩,⟨(R u93 Z1497 93),Z7089,(R u93 Z1497 93),(R u93 Z1497 93)⟩,(R (R Z2485 u80 80) u128 128),Z3675⟩,⟨⟨(R Z771 u80 80),Z6140,(R Z771 u80 80),(R Z771 u80 80)⟩,⟨Z1822,(R (R Z7472 u16 16) u80 80),Z1822,Z1822⟩,(R Z2652 u60 60),(R (R Z4504 u60 60) u124 124)⟩⟩,⟨⟨⟨(R u1 Z91 1),(R Z5234 u87 87),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u88 Z1124 88),Z6534,(R u88 Z1124 88),(R u88 Z1124 88)⟩,(R u39 Z2001 39),Z3043⟩,⟨⟨(R u88 (R u72 Z382 72) 88),(R Z5526 u87 87),(R u88 (R u72 Z382 72) 88),(R u88 (R u72 Z382 72) 88)⟩,⟨Z1400,Z6795,Z1400,Z1400⟩,(R u109 Z2314 109),Z3460⟩,⟨⟨Z567,Z5805,Z567,Z567⟩,⟨(R u93 Z1534 93),(R (R Z7305 u16 16) u80 80),(R u93 Z1534 93),(R u93 Z1534 93)⟩,(R u113 Z2516 113),Z3729⟩,⟨⟨Z923,Z6216,Z923,Z923⟩,⟨Z1838,Z7733,Z1838,Z1838⟩,Z2743,(R (R (R Z4663 u60 60) u106 106) u124 124)⟩⟩,⟨⟨⟨Z139,Z5317,Z139,Z139⟩,⟨(R (R (R u88 (R Z1249 u87 87) 88) u96 96) u120 120),Z6584,(R (R (R u88 (R Z1249 u87 87) 88) u96 96) u120 120),(R (R (R u88 (R Z1249 u87 87) 88) u96 96) u120 120)⟩,Z2144,Z3183⟩,⟨⟨(R u65 Z447 65),(R (R Z5567 u87 87) u106 106),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1421,Z6851,Z1421,Z1421⟩,(R u45 Z2334 45),Z3531⟩,⟨⟨Z605,Z5956,Z605,Z605⟩,⟨(R u49 (R u1 Z1675 1) 49),(R (R Z7417 u16 16) u80 80),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,(R u113 Z2550 113),Z3793⟩,⟨⟨Z962,(R (R Z6294 u16 16) u80 80),Z962,Z962⟩,⟨Z1859,Z7772,Z1859,Z1859⟩,Z2785,Z4939⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R Z5077 u96 96),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1017,(R (R Z6342 u16 16) u80 80),Z1017,Z1017⟩,Z1937,(R u56 Z2852 56)⟩,⟨⟨Z194,Z5388,Z194,Z194⟩,⟨Z1342,Z6656,Z1342,Z1342⟩,Z2222,Z3317⟩,⟨⟨Z512,(R (R (R Z5690 u60 60) u106 106) u124 124),Z512,Z512⟩,⟨(R u93 Z1484 93),(R (R Z6942 u16 16) u80 80),(R u93 Z1484 93),(R u93 Z1484 93)⟩,(R u109 Z2409 109),Z3633⟩,⟨⟨(R Z694 u16 16),(R (R Z6042 u16 16) u80 80),(R Z694 u16 16),(R Z694 u16 16)⟩,⟨(R u39 Z1770 39),(R (R Z7454 u16 16) u80 80),(R u39 Z1770 39),(R u39 Z1770 39)⟩,(R u113 Z2603 113),(R (R Z4111 u60 60) u124 124)⟩⟩,⟨⟨⟨(R u65 Z64 65),Z5163,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1039,Z6436,Z1039,Z1039⟩,Z1972,(R (R Z2995 u106 106) u124 124)⟩,⟨⟨(R u72 Z287 72),(R (R Z5470 u60 60) u124 124),(R u72 Z287 72),(R u72 Z287 72)⟩,⟨Z1365,(R (R Z6779 u16 16) u80 80),Z1365,Z1365⟩,Z2257,Z3408⟩,⟨⟨Z550,(R (R Z5758 u60 60) u124 124),Z550,Z550⟩,⟨(R u29 Z1502 29),(R (R Z7191 u16 16) u80 80),(R u29 Z1502 29),(R u29 Z1502 29)⟩,(R u49 Z2497 49),Z3682⟩,⟨⟨Z776,Z6156,Z776,Z776⟩,⟨Z1826,(R (R Z7479 u16 16) u80 80),Z1826,Z1826⟩,(R Z2678 u124 124),(R (R (R Z4541 u60 60) u96 96) u124 124)⟩⟩,⟨⟨⟨(R u1 Z103 1),(R (R (R Z5265 u60 60) u96 96) u124 124),(R u1 Z103 1),(R u1 Z103 1)⟩,⟨(R u88 Z1134 88),Z6544,(R u88 Z1134 88),(R u88 Z1134 88)⟩,(R u56 (R u39 Z2033 39) 56),(R Z3048 u124 124)⟩,⟨⟨(R u88 (R u72 Z391 72) 88),(R (R Z5532 u87 87) u96 96),(R u88 (R u72 Z391 72) 88),(R u88 (R u72 Z391 72) 88)⟩,⟨Z1404,Z6812,Z1404,Z1404⟩,(R u109 Z2318 109),Z3467⟩,⟨⟨Z574,(R (R (R Z5840 u60 60) u106 106) u124 124),Z574,Z574⟩,⟨(R u29 Z1555 29),(R (R Z7400 u16 16) u80 80),(R u29 Z1555 29),(R u29 Z1555 29)⟩,(R u113 Z2521 113),Z3738⟩,⟨⟨Z931,(R (R Z6234 u16 16) u80 80),Z931,Z931⟩,⟨Z1847,Z7737,Z1847,Z1847⟩,(R u56 Z2750 56),(R (R Z4699 u60 60) u124 124)⟩⟩,⟨⟨⟨(R Z163 u8 8),(R (R (R Z5337 u60 60) u87 87) u124 124),(R Z163 u8 8),(R Z163 u8 8)⟩,⟨(R u93 Z1287 93),Z6592,(R u93 Z1287 93),(R u93 Z1287 93)⟩,Z2156,(R Z3207 u128 128)⟩,⟨⟨Z472,(R Z5576 u87 87),Z472,Z472⟩,⟨Z1430,Z6857,Z1430,Z1430⟩,(R u45 Z2338 45),Z3538⟩,⟨⟨(R Z612 u80 80),(R (R Z5970 u16 16) u80 80),(R Z612 u80 80),(R Z612 u80 80)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R (R Z7435 u16 16) u80 80),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,(R u113 Z2554 113),Z3800⟩,⟨⟨(R Z984 u87 87),(R (R Z6308 u16 16) u80 80),(R Z984 u87 87),(R Z984 u87 87)⟩,⟨Z1863,Z7782,Z1863,Z1863⟩,(R u56 Z2796 56),(R (R Z4963 u60 60) u124 124)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p21154 ok21154)
