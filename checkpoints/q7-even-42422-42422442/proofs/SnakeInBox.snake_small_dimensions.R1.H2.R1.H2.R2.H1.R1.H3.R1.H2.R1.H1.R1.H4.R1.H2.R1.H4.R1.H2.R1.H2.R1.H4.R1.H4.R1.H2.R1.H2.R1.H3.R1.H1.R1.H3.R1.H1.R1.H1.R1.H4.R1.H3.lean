import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H1_R1_H3_R1_H1_R1_H1_R1_H4_R1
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
private def s15834 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 864791189248278582) (lf 57349) (lf 57349)) (node (lf 101167352037526) (lf 127554355527716) (lf 101167352037526) (lf 101167352037526)) (lf 15906676901) (lf 3424633)) (node (node (lf 9597722763) (lf 7674593206973476683784) (lf 9597722763) (lf 9597722763)) (node (lf 117111747322053) (lf 8707800052675719594040) (lf 117111747322053) (lf 117111747322053)) (lf 139104127393965) (lf 16107044931)) (node (node (lf 3825377289) (lf 7231952416195958210572) (lf 3825377289) (lf 3825377289)) (lf 8707854109071898132676) (lf 2023543) (lf 954862082686615568)) (node (node (lf 130304007577765) (lf 101165002326036) (lf 130304007577765) (lf 130304007577765)) (lf 136354475983060) (lf 3424537) (lf 12214452278))) (node (node (node (lf 1335443) (lf 936823494652682248) (lf 1335443) (lf 1335443)) (node (lf 8120705081) (lf 101166210285606) (lf 8120705081) (lf 8120705081)) (lf 16577847527) (lf 3506559)) (node (node (lf 43431850270731) (lf 8560117987306438590472) (lf 43431850270731) (lf 43431850270731)) (node (lf 1035937878814244998) (lf 127556503011396) (lf 1035937878814244998) (lf 1035937878814244998)) (lf 140203773485231) (lf 1116992771199623222)) (node (node (lf 1835200) (lf 7674521152677973508110) (lf 1835200) (lf 1835200)) (lf 62127843434569) (lf 9372063017957968232630) (lf 1135023662652096528)) (node (node (lf 96768768655502) (lf 7231952421693516349462) (lf 96768768655502) (lf 96768768655502)) (lf 15101305037) (lf 3424565) (lf 112163608428616))) (node (node (node (lf 13221666949) (lf 8559928836122088685576) (lf 13221666949) (lf 13221666949)) (node (lf 1482909) (lf 7305793455477668479024) (lf 1482909) (lf 1482909)) (lf 136905372803301) (lf 138549404860432)) (node (node (lf 26939175854089) (lf 9076734907762302648328) (lf 26939175854089) (lf 26939175854089)) (node (lf 128106595147973) (lf 135255500439656) (lf 128106595147973) (lf 128106595147973)) (lf 62129454063665) (lf 1117024657037197379)) (node (node (lf 1035923583015338118) (lf 7305703364793423233038) (lf 1035923583015338118) (lf 1035923583015338118)) (lf 132506252353741) (lf 1024123) (lf 7527136358968959959068)) (node (node (lf 7583703085) (lf 6789149506826970382372) (lf 7583703085) (lf 7583703085)) (lf 1843421) (lf 3342663) (lf 14227767374))) (node (node (node (lf 13355835527) (lf 7305586267904576503816) (lf 13355835527) (lf 13355835527)) (node (lf 1581241) (lf 8781713125362212110384) (lf 1581241) (lf 1581241)) (lf 68727060930637) (lf 11678277678)) (node (node (lf 5704687637) (lf 8559964867118130970636) (lf 5704687637) (lf 5704687637)) (lf 1679437) (lf 135256306770130) (lf 14362001424)) (node (node (lf 7046897701) (lf 114358739402766) (lf 7046897701) (lf 7046897701)) (lf 65426780905495) (lf 3219847) (lf 117659421818926)) (node (node (lf 64324987412517) (lf 101166076067876) (lf 64324987412517) (lf 64324987412517)) (lf 1925283) (lf 3490135) (lf 136355548954736)))) (node (node (node (node (lf 77978150488493595035746308) (lf 1116992771199713334) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 135252212498582) (lf 7231916401692590342182) (lf 135252212498582) (lf 135252212498582)) (lf 9003074085041038983332) (lf 3187075)) (node (node (lf 24740152582149) (lf 91268592222216) (lf 24740152582149) (lf 24740152582149)) (node (lf 7822338331541218279556) (lf 8707908139066776682552) (lf 7822338331541218279556) (lf 7822338331541218279556)) (lf 69826572574799) (lf 17046986878)) (node (node (lf 237595) (lf 8707691942095406694412) (lf 237595) (lf 237595)) (lf 8707854107422429315212) (lf 66528440148023) (lf 1116992771199516688)) (node (node (lf 15906218149) (lf 9002947938064399990804) (lf 15906218149) (lf 15906218149)) (lf 1827037) (lf 3440925) (lf 136351656640566))) (node (node (node (lf 1409392645) (lf 13959299099) (lf 1409392645) (lf 1409392645)) (node (lf 1116998273120780468) (lf 114360350015526) (lf 1116998273120780468) (lf 1116998273120780468)) (lf 16577781927) (lf 1335312)) (node (node (lf 9961448974183116652550) (lf 101164197019656) (lf 9961448974183116652550) (lf 9961448974183116652550)) (node (lf 44535120453701) (lf 8781695123058330501190) (lf 44535120453701) (lf 44535120453701)) (lf 1144046262788374702) (lf 1116998271643877440)) (node (node (lf 1351843) (lf 6493992582353198022670) (lf 1351843) (lf 1351843)) (lf 62127843418185) (lf 66528440393833) (lf 94568469331996)) (node (node (lf 130853629116558) (lf 8781478923887937257494) (lf 130853629116558) (lf 130853629116558)) (lf 16980353229) (lf 3408193) (lf 123158724870216))) (node (node (node (lf 4764803079) (lf 6051198663690790535176) (lf 4764803079) (lf 4764803079)) (node (lf 2072733) (lf 7674737344151785357360) (lf 2072733) (lf 2072733)) (lf 9150666052579048063176) (lf 774704902311346204)) (node (node (lf 44531361882121) (lf 9076842994153359736840) (lf 44531361882121) (lf 44531361882121)) (lf 128106595147913) (lf 132507192107241) (lf 10469212176)) (node (node (lf 2617548809) (lf 96766553096206) (lf 2617548809) (lf 2617548809)) (lf 8929188018558074372242) (lf 1711436586065756252) (lf 105564659515436)) (node (node (lf 4362477585) (lf 91270471270436) (lf 4362477585) (lf 4362477585)) (lf 827459) (lf 3457353) (lf 16912449614))) (node (node (node (lf 1122313) (lf 82472499068936) (lf 1122313) (lf 1122313)) (node (lf 581699) (lf 130853695766576) (lf 581699) (lf 581699)) (lf 68726792233005) (lf 12214362166)) (node (node (lf 954862087519248530) (lf 7231862344203410636812) (lf 954862087519248530) (lf 954862087519248530)) (lf 59928551661581) (lf 66528305913909) (lf 17046683664)) (node (node (lf 7046832137) (lf 82473304375316) (lf 7046832137) (lf 7046832137)) (lf 14430134423) (lf 3514795) (lf 139649654702126)) (node (node (lf 64324987297813) (lf 8781532974780047196196) (lf 64324987297813) (lf 64324987297813)) (lf 7315726437) (lf 3408225) (lf 139654889193596)))) (node (node (node (node (lf 1335429) (lf 9150666030031676768320) (lf 1335429) (lf 1335429)) (node (lf 466999) (lf 8707655927592038826022) (lf 466999) (lf 466999)) (lf 7449927751) (lf 3416479)) (node (node (lf 42334217805837) (lf 7674638242969750470664) (lf 42334217805837) (lf 42334217805837)) (node (lf 47834058006599) (lf 134152767569976) (lf 47834058006599) (lf 47834058006599)) (lf 69826438291535) (lf 94568939372588)) (node (node (lf 1279072873654468628) (lf 114358605185036) (lf 1279072873654468628) (lf 1279072873654468628)) (lf 44535523106831) (lf 140204444672215) (lf 1080969471201902608)) (node (node (lf 26941189316623) (lf 134150351650836) (lf 26941189316623) (lf 26941189316623)) (lf 1728715) (lf 3162407) (lf 112163071557696))) (node (node (node (lf 9463472261) (lf 7674476113383164837896) (lf 9463472261) (lf 9463472261)) (node (lf 516147) (lf 7305739412282139934768) (lf 516147) (lf 516147)) (lf 66528037642313) (lf 95668450738192)) (node (node (lf 95667109314694) (lf 8707745983091911983112) (lf 95667109314694) (lf 95667109314694)) (node (lf 44535120453641) (lf 127557308317776) (lf 44535120453641) (lf 44535120453641)) (lf 62129856946257) (lf 1117002666804314179)) (node (node (lf 1026919682631049378) (lf 6494001589552452780046) (lf 1026919682631049378) (lf 1026919682631049378)) (lf 62127843385361) (lf 136905775554793) (lf 109961632350236)) (node (node (lf 26941189365777) (lf 7674728322658879438870) (lf 26941189365777) (lf 26941189365777)) (lf 8523604047) (lf 3522881) (lf 139651399532616))) (node (node (node (lf 4764917767) (lf 7305577260705321746440) (lf 4764917767) (lf 4764917767)) (node (lf 8523341879) (lf 8560226095687728234544) (lf 8523341879) (lf 8523341879)) (lf 1117024664621465800) (lf 900805692213452828)) (node (node (lf 10035389090457605750792) (lf 129751499767816) (lf 10035389090457605750792) (lf 10035389090457605750792)) (lf 15638077641) (lf 132507057856689) (lf 11677319184)) (node (node (lf 7046832167) (lf 8560117990604973473806) (lf 7046832167) (lf 7046832167)) (lf 12544308438262509879316) (lf 14093884496544365527102) (lf 117659287601196)) (node (node (lf 106114751783085) (lf 8707655926492527198244) (lf 106114751783085) (lf 106114751783085)) (lf 1892581) (lf 3490125) (lf 131955623329876))) (node (node (node (lf 4899086345) (lf 8560027915313891016712) (lf 4899086345) (lf 4899086345)) (node (lf 1630403) (lf 8707746009480191049784) (lf 1630403) (lf 1630403)) (lf 132507057873101) (lf 13690830915)) (node (node (lf 5838921751) (lf 8781388846397831544844) (lf 5838921751) (lf 5838921751)) (lf 114912724082885) (lf 139104664576213) (lf 864786790262095888)) (node (node (lf 1417261) (lf 8560027921910960783380) (lf 1417261) (lf 1417261)) (lf 118211661586583) (lf 3162383) (lf 116560312827956)) (node (node (lf 101716973625493) (lf 8707755005684329529380) (lf 101716973625493) (lf 101716973625493)) (lf 7852564549) (lf 3178857) (lf 819750794927980590)))) (node (node (node (node (lf 1597575) (lf 1117024657037197390) (lf 1597575) (lf 1597575)) (node (lf 466997) (lf 7674674288259443916838) (lf 466997) (lf 466997)) (lf 16040927463) (lf 3539325)) (node (node (lf 774704907278172292) (lf 96766150443016) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 127007083520135) (lf 8560226106682844512324) (lf 127007083520135) (lf 127007083520135)) (lf 132507192090799) (lf 1135001675037114412)) (node (node (lf 1286285) (lf 9002677718788222386190) (lf 1286285) (lf 1286285)) (lf 100949364644900102929465414) (lf 140204310323415) (lf 131948912164880)) (node (node (lf 97318524477583) (lf 6789194535126662774806) (lf 97318524477583) (lf 97318524477583)) (lf 6241820701) (lf 3391789) (lf 131954281152576))) (node (node (node (lf 10000375941) (lf 6124958618387998687240) (lf 10000375941) (lf 10000375941)) (node (lf 1581229) (lf 8781478938181588418608) (lf 1581229) (lf 1581229)) (lf 108807751488355205487820872) (lf 109955995164688)) (node (node (lf 11678113926) (lf 8560181037701221892104) (lf 11678113926) (lf 11678113926)) (node (lf 57729259970569) (lf 8781713156148537688168) (lf 57729259970569) (lf 57729259970569)) (lf 62129856716849) (lf 1080980466318344259)) (node (node (lf 88859811120685952352403462) (lf 8560036925811680657422) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (lf 101553901350691461298454544) (lf 16712114409) (lf 131951865233436)) (node (node (lf 35737416622097) (lf 8707908120375079010326) (lf 35737416622097) (lf 35737416622097)) (lf 1843297) (lf 3227973) (lf 131955086458956))) (node (node (node (lf 11208302727) (lf 81372987424776) (lf 11208302727) (lf 11208302727)) (node (lf 1441187619047669808) (lf 8707908134668730171440) (lf 1441187619047669808) (lf 1441187619047669808)) (lf 15906726091) (lf 1080949679992627228)) (node (node (lf 10134659219) (lf 7674485122781442850828) (lf 10134659219) (lf 10134659219)) (lf 5302231115) (lf 1085498367650955440) (lf 13422362640)) (node (node (lf 3825606693) (lf 7674737325460087685134) (lf 3825606693) (lf 3825606693)) (lf 14295802005) (lf 17114710238) (lf 105564793733166)) (node (node (lf 131953275027628) (lf 7305739405685070168100) (lf 131953275027628) (lf 131953275027628)) (lf 1925351) (lf 3244369) (lf 131955757547606))) (node (node (node (lf 109960357789828) (lf 6494001586253917896712) (lf 109960357789828) (lf 109960357789828)) (node (lf 97926681115943860034904130) (lf 8781541992974418231352) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (lf 139104396091597) (lf 14362001443)) (node (node (lf 117659959222406) (lf 7674638245168773726220) (lf 117659959222406) (lf 117659959222406)) (lf 121510062301381) (lf 9298276040563618513076) (lf 1080959575597105168)) (node (node (lf 59926403915789) (lf 9002803822876323872788) (lf 59926403915789) (lf 59926403915789)) (lf 16711950551) (lf 3457297) (lf 138550545711156)) (node (node (lf 31339772698647) (lf 114360215797796) (lf 31339772698647) (lf 31339772698647)) (lf 15638241477) (lf 3375473) (lf 8265042163909842763828))))) (node (node (node (node (node (lf 90117) (lf 7822284278442500816950) (lf 90117) (lf 90117)) (node (lf 135252279746726) (lf 129753378816036) (lf 135252279746726) (lf 135252279746726)) (lf 16443547845) (lf 3449251)) (node (node (lf 13624254603) (lf 8560036922513145774088) (lf 13624254603) (lf 13624254603)) (node (lf 125907840344261) (lf 8781587028970692018232) (lf 125907840344261) (lf 125907840344261)) (lf 9298240007368016167084) (lf 16644333688)) (node (node (lf 153935386165268) (lf 7305739392490930634764) (lf 153935386165268) (lf 153935386165268)) (lf 8117504253868195217548) (lf 69827109511283) (lf 1116991671687872528)) (node (node (lf 11879686285) (lf 7674737328758622568468) (lf 11879686285) (lf 11879686285)) (lf 136353804878024) (lf 3490073) (lf 116560447045686))) (node (node (node (lf 7158066364012550996100) (lf 675618011243266062) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 991289) (lf 8781541983078813581350) (lf 991289) (lf 991289)) (lf 16040911047) (lf 3539327)) (node (node (lf 43431850270727) (lf 8707691939896383438856) (lf 43431850270727) (lf 43431850270727)) (node (lf 8486466154191170060422) (lf 129755526299716) (lf 8486466154191170060422) (lf 8486466154191170060422)) (lf 140203773452463) (lf 918839888039215168)) (node (node (lf 15033958556) (lf 8559964868217642598414) (lf 15033958556) (lf 15033958556)) (lf 44535523123217) (lf 9150697582724241866934) (lf 1144030862041055248)) (node (node (lf 130853696299174) (lf 7305739397988488773654) (lf 130853696299174) (lf 130853696299174)) (lf 16980386013) (lf 3391803) (lf 13422411848))) (node (node (node (lf 13221798021) (lf 8707502788712033533960) (lf 13221798021) (lf 13221798021)) (node (lf 2072757) (lf 7674728336952530599984) (lf 2072757) (lf 2072757)) (lf 132506789388489) (lf 138546787147792)) (node (node (lf 44531361898505) (lf 114358336749576) (lf 44531361898505) (lf 44531361898505)) (node (lf 110514274869385) (lf 135255768875116) (lf 110514274869385) (lf 110514274869385)) (lf 13577312605488510795824) (lf 1135039055815114819)) (node (node (lf 1035927981061849222) (lf 7674638246268285353998) (lf 1035927981061849222) (lf 1035927981061849222)) (lf 132506252353737) (lf 1040507) (lf 7896161312436369653788)) (node (node (lf 35737416605713) (lf 7305658340891777351716) (lf 35737416605713) (lf 35737416605713)) (lf 1843409) (lf 3375433) (lf 14362001486))) (node (node (node (lf 11208417415) (lf 7674521149379438624776) (lf 11208417415) (lf 11208417415)) (node (lf 1581233) (lf 9003074054247129382960) (lf 1581233) (lf 1581233)) (lf 68727060930605) (lf 11677491246)) (node (node (lf 46732801187861) (lf 6125057699778824273932) (lf 46732801187861) (lf 46732801187861)) (lf 59928820162629) (lf 2007157) (lf 16107044880)) (node (node (lf 7046733833) (lf 8707908115977032499214) (lf 7046733833) (lf 7046733833)) (lf 12618104422856248672326) (lf 3326211) (lf 131953073193006)) (node (node (lf 31339638464533) (lf 7305793448880598712356) (lf 31339638464533) (lf 31339638464533)) (lf 1990819) (lf 3359067) (lf 138554572243056)))) (node (node (node (node (lf 1106053) (lf 7822338327135587500096) (lf 1106053) (lf 1106053)) (node (lf 1515577) (lf 7305703377987562766374) (lf 1515577) (lf 1515577)) (lf 1892455) (lf 3219847)) (node (node (lf 24740957921293) (lf 6789194527430081380360) (lf 24740957921293) (lf 24740957921293)) (node (lf 8412634141899923931268) (lf 8781695115361749106744) (lf 8412634141899923931268) (lf 8412634141899923931268)) (lf 69826572574767) (lf 17046683715)) (node (node (lf 1286173) (lf 9076626823570268815372) (lf 1286173) (lf 1286173)) (lf 8707854109071898083468) (lf 69826975031351) (lf 1144014369366392848)) (node (node (lf 130303739076749) (lf 114359142055956) (lf 130303739076749) (lf 130303739076749)) (lf 1810635) (lf 3473693) (lf 138550679928886))) (node (node (node (lf 4630618117) (lf 5239505895649074839560) (lf 4630618117) (lf 4630618117)) (node (lf 136351858475188) (lf 8707908129171172032550) (lf 136351858475188) (lf 136351858475188)) (lf 15503777959) (lf 548880)) (node (node (lf 9961593089371192508422) (lf 7305793433487435923464) (lf 9961593089371192508422) (lf 9961593089371192508422)) (node (lf 57729259987013) (lf 127556637229126) (lf 57729259987013) (lf 57729259987013)) (lf 1144046262788341934) (lf 1135012670153392192)) (node (node (lf 1368227) (lf 7305649321597894688782) (lf 1368227) (lf 1368227)) (lf 44535388905489) (lf 1693419988264583224) (lf 98966515908636)) (node (node (lf 1450033) (lf 9002839852772854530070) (lf 1450033) (lf 1450033)) (lf 6510338127) (lf 3440961) (lf 131954818023496))) (node (node (node (lf 1543626759) (lf 6124985639985762959368) (lf 1543626759) (lf 1543626759)) (node (lf 4362592311) (lf 8560181059691454447664) (lf 4362592311) (lf 4362592311)) (lf 1117024664621465828) (lf 783712101566103580)) (node (node (lf 44533509398541) (lf 127552476479496) (lf 44533509398541) (lf 44533509398541)) (lf 15638012101) (lf 132507192107185) (lf 810733698323546128)) (node (node (lf 7046750245) (lf 7231952417295469838350) (lf 7046750245) (lf 7046750245)) (lf 1744981) (lf 1711436586065690716) (lf 109962706092076)) (node (node (lf 7583834161) (lf 6789194542823244169252) (lf 7583834161) (lf 7583834161)) (lf 827427) (lf 3490121) (lf 17046683726))) (node (node (node (lf 73735) (lf 6125057697579801018376) (lf 73735) (lf 73735)) (node (lf 614467) (lf 7305793459875714990136) (lf 614467) (lf 614467)) (lf 110016824881924623630630988) (lf 12886237248)) (node (node (lf 954862087049461892) (lf 7305649320498383061004) (lf 954862087049461892) (lf 954862087049461892)) (lf 100344827939109294114947140) (lf 68727329169461) (lf 864785690750451728)) (node (node (lf 7046897673) (lf 6789140490831622602772) (lf 7046897673) (lf 7046897673)) (lf 14967038151) (lf 3547567) (lf 105565196386356)) (node (node (lf 11363716797751741530132) (lf 9002893903664964468772) (lf 11363716797751741530132) (lf 11363716797751741530132)) (lf 7852597349) (lf 3473761) (lf 7084333445201925619756)))) (node (node (node (node (lf 1138823) (lf 1080973869248528456) (lf 1138823) (lf 1138823)) (node (lf 8120639543) (lf 8781442903887011250214) (lf 8120639543) (lf 8120639543)) (lf 7449927719) (lf 3441021)) (node (node (lf 81000833945388945089052676) (lf 8560081958509419560968) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 98531217785703672605851654) (lf 7674737355146901635140) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (lf 69826438094895) (lf 1008900885470511148)) (node (node (lf 1279072873654468620) (lf 8707908114877520871436) (lf 1279072873654468620) (lf 1279072873654468620)) (lf 52232238784527) (lf 140204444672183) (lf 1116998268757737488)) (node (node (lf 61026184060943) (lf 7231862349700968775702) (lf 61026184060943) (lf 61026184060943)) (lf 122060556353738) (lf 3211559) (lf 12885540928))) (node (node (node (lf 10000343173) (lf 76974940848136) (lf 10000343173) (lf 10000343173)) (node (lf 516139) (lf 7674674293757002055728) (lf 516139) (lf 516139)) (lf 8121098345) (lf 98966985670672)) (node (node (lf 9597698182) (lf 9076680864566774104072) (lf 9597698182) (lf 9597698182)) (node (lf 57729259986953) (lf 129756331606096) (lf 57729259986953) (lf 57729259986953)) (lf 62129856946225) (lf 1135017065582231619)) (node (node (lf 1026915284114751620) (lf 6789149494732342476814) (lf 1026915284114751620) (lf 1026915284114751620)) (lf 101553901350691461298487368) (lf 16712130793) (lf 10469621788)) (node (node (lf 4362477615) (lf 8560172038198548529174) (lf 4362477615) (lf 4362477615)) (lf 15101321431) (lf 3547567) (lf 13690847308))) (node (node (node (lf 4765048839) (lf 7674512142180183867400) (lf 4765048839) (lf 4765048839)) (node (lf 8523341871) (lf 8707800048277673082928) (lf 8523341871) (lf 8523341871)) (lf 1117024664621449416) (lf 85767142006812)) (node (node (lf 10035389090457605734408) (lf 130851011411976) (lf 10035389090457605734408) (lf 10035389090457605734408)) (lf 15638012041) (lf 1085498367919587536) (lf 12080021520)) (node (node (lf 3825524745) (lf 8781478919489890746382) (lf 3825524745) (lf 3825524745)) (lf 14295916741) (lf 140204243271902) (lf 131952938975276)) (node (node (lf 132503030849709) (lf 8781442902787499622436) (lf 132503030849709) (lf 132503030849709)) (lf 1925349) (lf 3457359) (lf 136353669906516))) (node (node (node (lf 598025) (lf 8707601867903835865096) (lf 598025) (lf 598025)) (node (lf 1663171) (lf 107764488110136) (lf 1663171) (lf 1663171)) (lf 139104127639757) (lf 1335374)) (node (node (lf 10256777044238822162438) (lf 90169349013516) (lf 10256777044238822162438) (lf 10256777044238822162438)) (lf 130305886871749) (lf 139104933028069) (lf 900815587817930768)) (node (node (lf 26941055082509) (lf 6789149498030877360148) (lf 26941055082509) (lf 26941055082509)) (lf 135804116066455) (lf 3244303) (lf 117659824472116)) (node (node (lf 134702591025317) (lf 8781541981979301953572) (lf 134702591025317) (lf 134702591025317)) (lf 6778560549) (lf 3195245) (lf 8855301942174068244526)))) (node (node (node (node (lf 1204363) (lf 9150666041026793046100) (lf 1204363) (lf 1204363)) (node (lf 8120639541) (lf 8560118003799113007142) (lf 8120639541) (lf 8120639541)) (lf 16577798375) (lf 3359103)) (node (node (lf 918820095354028164) (lf 7231952413996934955016) (lf 918820095354028164) (lf 918820095354028164)) (node (lf 127008023044231) (lf 9076734940747651481668) (lf 127008023044231) (lf 127008023044231)) (lf 140203907735783) (lf 1116988373153112110)) (node (node (lf 15101075613) (lf 6493929531958414721038) (lf 15101075613) (lf 15101075613)) (lf 1712209) (lf 140204310323383) (lf 136347495546896)) (node (node (lf 131403519221927) (lf 7674638250666331865110) (lf 131403519221927) (lf 131403519221927)) (lf 8389369933) (lf 3457325) (lf 136352327729216))) (node (node (node (lf 11074117765) (lf 6493893499862860808200) (lf 11074117765) (lf 11074117765)) (node (lf 1581213) (lf 9002839867066505691184) (lf 1581213) (lf 1581213)) (lf 136905372803303) (lf 116553870237712)) (node (node (lf 9346855575561) (lf 108860778528776) (lf 9346855575561) (lf 9346855575561)) (node (lf 57729796874249) (lf 129757942218856) (lf 57729796874249) (lf 57729796874249)) (lf 62129722695761) (lf 1117009263874179139)) (node (node (lf 100617059360903) (lf 8781397854696597929998) (lf 100617059360903) (lf 100617059360903)) (lf 101553901350691461164236816) (lf 16712114361) (lf 136349911810076)) (node (node (lf 62126769446959) (lf 127553416003606) (lf 62126769446959) (lf 62126769446959)) (lf 193520556818524) (lf 3162439) (lf 136353133035596))) (node (node (node (lf 13355786375) (lf 6493929528659879837704) (lf 13355786375) (lf 13355786375)) (node (lf 175926223028280) (lf 8781695110963702595632) (lf 175926223028280) (lf 175926223028280)) (lf 16040943819) (lf 1116978477548462108)) (node (node (lf 1220629) (lf 78074720927756) (lf 1220629) (lf 1220629)) (lf 15772262603) (lf 1085497268139327664) (lf 13690830864)) (node (node (lf 3288637449) (lf 108861181181966) (lf 3288637449) (lf 3288637449)) (lf 16443416725) (lf 140204243271902) (lf 109962840309806)) (node (node (lf 131954281685166) (lf 8560118002699601379364) (lf 131954281685166) (lf 131954281685166)) (lf 1990887) (lf 3391829) (lf 136353804124246))) (node (node (node (lf 13422895238) (lf 6789149491433807593480) (lf 13422895238) (lf 13422895238)) (node (lf 97926090784102505085681668) (lf 9076689898154307928120) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (lf 132507057627309) (lf 14362001475)) (node (node (lf 1543675913) (lf 8560081960708442816524) (lf 1543675913) (lf 1543675913)) (lf 130306960629957) (lf 9298276040563618382004) (lf 1116988373152940048)) (node (node (lf 11068532859376786292772) (lf 96766955749396) (lf 11068532859376786292772) (lf 11068532859376786292772)) (lf 15101239497) (lf 3490065) (lf 105565330604086)) (node (node (lf 65424633159703) (lf 8707908128071660404772) (lf 65424633159703) (lf 65424633159703)) (lf 15638241445) (lf 3457393) (lf 7896161325630509187124))))) (node (node (node (node (node (lf 548871) (lf 8265006136212335362102) (lf 548871) (lf 548871)) (node (lf 135252279746710) (lf 134151425392676) (lf 135252279746710) (lf 135252279746710)) (lf 16443547813) (lf 3506553)) (node (node (lf 13624270987) (lf 8707610875103090622472) (lf 13624270987) (lf 13624270987)) (node (lf 117111747289221) (lf 9076734934150581715000) (lf 117111747289221) (lf 117111747289221)) (lf 9298226494919463764140) (lf 16643981379)) (node (node (lf 153935386165256) (lf 7674674273965792755724) (lf 153935386165256) (lf 153935386165256)) (lf 8707800064226900869260) (lf 69827109511255) (lf 1135006070465789968)) (node (node (lf 130304007577741) (lf 8560181044298291658772) (lf 130304007577741) (lf 130304007577741)) (lf 761883) (lf 3522841) (lf 117659958689846))) (node (node (node (lf 1089541) (lf 13153894427) (lf 1089541) (lf 1089541)) (node (lf 136901614297269) (lf 8560226090190170095654) (lf 136901614297269) (lf 136901614297269)) (lf 16040911015) (lf 89620666875920)) (node (node (lf 43433863553039) (lf 8781478916191355863048) (lf 43433863553039) (lf 43433863553039)) (node (lf 1035945575395639430) (lf 8560226107782356140102) (lf 1035945575395639430) (lf 1035945575395639430)) (lf 1144046262788374758) (lf 105564055650368)) (node (node (lf 303139) (lf 9002686725987477143566) (lf 303139) (lf 303139)) (lf 62128917192783) (lf 9372063017957162926262) (lf 1135043453861691408)) (node (node (lf 130853696299150) (lf 7674674279463350894614) (lf 130853696299150) (lf 130853696299150)) (lf 15101304989) (lf 3350935) (lf 116561655005256))) (node (node (node (lf 1105927) (lf 8781289765007005958152) (lf 1105927) (lf 1105927)) (node (lf 1417373) (lf 8560172052492199690288) (lf 1417373) (lf 1417373)) (lf 136904835899593) (lf 10469531676)) (node (node (lf 44533509398543) (lf 8707908112678497615880) (lf 44533509398543) (lf 44533509398543)) (node (lf 15638012103) (lf 135255903092846) (lf 15638012103) (lf 15638012103)) (lf 13577312605488242360368) (lf 1144050653250650179)) (node (node (lf 3288653861) (lf 8560081961807954444302) (lf 3288653861) (lf 3288653861)) (lf 123159329734856) (lf 2072701) (lf 8855392004271011168284)) (node (node (lf 62126769446957) (lf 8560036937906308562980) (lf 62126769446957) (lf 62126769446957)) (lf 843877) (lf 3408201) (lf 16107044942))) (node (node (node (lf 13355901063) (lf 8559964864919107715080) (lf 13355901063) (lf 13355901063)) (node (lf 12953526449) (lf 129754184122416) (lf 12953526449) (lf 12953526449)) (lf 62129722466349) (lf 12080930868)) (node (node (lf 810733704834072708) (lf 6493992581253686394892) (lf 810733704834072708) (lf 810733704834072708)) (lf 44535388872717) (lf 68727597867093) (lf 16643981328)) (node (node (lf 3825606665) (lf 130851414065166) (lf 3825606665) (lf 3825606665)) (lf 12618104422856248672278) (lf 3449251) (lf 136351119769646)) (node (node (lf 64325255864357) (lf 8560172045895129923620) (lf 64325255864357) (lf 64325255864357)) (lf 8929278100447367282850) (lf 3391835) (lf 138555109113976)))) (node (node (node (node (lf 1138821) (lf 1080969471202017344) (lf 1138821) (lf 1138821)) (node (lf 4362543159) (lf 7674638259462424887334) (lf 4362543159) (lf 4362543159)) (lf 7047274567) (lf 3375485)) (node (node (lf 42333143965709) (lf 7231916385199915925512) (lf 42333143965709) (lf 42333143965709)) (node (lf 8412670170696942895236) (lf 127555697705016) (lf 8412670170696942895236) (lf 8412670170696942895236)) (lf 62129856700463) (lf 810742501865848876)) (node (node (lf 1279038238836817932) (lf 101164465455116) (lf 1279038238836817932) (lf 1279038238836817932)) (lf 44535523139655) (lf 140204444672243) (lf 105558351282192)) (node (node (lf 1062946280693858444) (lf 8707908119275567382548) (lf 1062946280693858444) (lf 1062946280693858444)) (lf 1827027) (lf 3490077) (lf 139650191573046))) (node (node (node (lf 4630683653) (lf 6493884492663606050824) (lf 4630683653) (lf 4630683653)) (node (lf 136352328261814) (lf 127554489745446) (lf 136352328261814) (lf 136352328261814)) (lf 1908841) (lf 94568939094032)) (node (node (lf 81605370723237347941498886) (lf 7674728314962298044424) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (node (lf 40136939708425) (lf 129755660517446) (lf 40136939708425) (lf 40136939708425)) (lf 1144045712696983726) (lf 109956397858883)) (node (node (lf 3557138469) (lf 8781388847497343172622) (lf 3557138469) (lf 3557138469)) (lf 62127843418129) (lf 1693419988264484920) (lf 100066027552796)) (node (node (lf 3288719405) (lf 9076626829067826954262) (lf 3288719405) (lf 3288719405)) (lf 6376054863) (lf 3473729) (lf 136352864600136))) (node (node (node (lf 2617368583) (lf 6789068426640514777096) (lf 2617368583) (lf 2617368583)) (node (lf 4362592303) (lf 8707755012281399296048) (lf 4362592303) (lf 4362592303)) (lf 1080992019110461640) (lf 810737553593761820)) (node (node (lf 44533509398537) (lf 8781713103371979554824) (lf 44533509398537) (lf 44533509398537)) (lf 13490495625) (lf 132507192074417) (lf 954848888546885648)) (node (node (lf 3825606695) (lf 7305739393590442262542) (lf 3825606695) (lf 3825606695)) (lf 12544308438262509879364) (lf 139104597410012) (lf 112161729380396)) (node (node (lf 7583703057) (lf 7231916400593078714404) (lf 7583703057) (lf 7583703057)) (lf 876611) (lf 3539273) (lf 117661971955796))) (node (node (node (lf 4899020805) (lf 6493992579054663139336) (lf 4899020805) (lf 4899020805)) (node (lf 680003) (lf 7674728341350577111096) (lf 680003) (lf 680003)) (lf 110016382146554406048989228) (lf 12885450816)) (node (node (lf 954862087519248516) (lf 8560027917512914272268) (lf 954862087519248516) (lf 954862087519248516)) (lf 100344237589254090412032012) (lf 139104933028083) (lf 900814488306286608)) (node (node (lf 10920940896786848186376) (lf 7231862348601457147924) (lf 10920940896786848186376) (lf 10920940896786848186376)) (lf 16577650887) (lf 3195149) (lf 109963242962996)) (node (node (lf 12416622757) (lf 107763145932836) (lf 12416622757) (lf 12416622757)) (lf 7047258181) (lf 3514795) (lf 8855220876281263800364)))) (node (node (node (node (lf 1204359) (lf 1008918473160114252) (lf 1204359) (lf 1204359)) (node (lf 4362543157) (lf 96768163708966) (lf 4362543157) (lf 4362543157)) (lf 7986798663) (lf 3473789)) (node (node (lf 81000834017446539126980612) (lf 8707655911099364409352) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 98531217821732469624815622) (lf 8560181070686570725444) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (lf 110620845065368920025317422) (lf 1080958479508570156)) (node (node (lf 10537312397) (lf 9076842996352382992396) (lf 10537312397) (lf 10537312397)) (lf 61028331806735) (lf 140204310421719) (lf 109956397858832)) (node (node (lf 61026049777679) (lf 7305649325995941199894) (lf 61026049777679) (lf 61026049777679)) (lf 6510321693) (lf 3326247) (lf 116561118134336))) (node (node (node (lf 11074084997) (lf 5534662808028219293704) (lf 11074084997) (lf 11074084997)) (node (lf 11585104751532353863706) (lf 8560118009296671146032) (lf 11585104751532353863706) (lf 11585104751532353863706)) (lf 7584161865) (lf 98960543219728)) (node (node (lf 95667109314694) (lf 107761266884616) (lf 95667109314694) (lf 95667109314694)) (node (lf 57729796874309) (lf 9076870055333542608976) (lf 57729796874309) (lf 57729796874309)) (lf 62129856913489) (lf 1135019264605519939)) (node (node (lf 1026919682161262724) (lf 7305658328797149446158) (lf 1026919682161262724) (lf 1026919682161262724)) (lf 101553310987325458780586000) (lf 136905775456441) (lf 116558702215196)) (node (node (lf 3288719377) (lf 8560226081394077073430) (lf 3288719377) (lf 3288719377)) (lf 17114603743) (lf 3178821) (lf 116561923440716))) (node (node (node (lf 9597689991) (lf 8559955857719852957704) (lf 9597689991) (lf 9597689991)) (node (lf 1581121) (lf 9076734929752535203888) (lf 1581121) (lf 1581121)) (lf 7449976939) (lf 954852741669879836)) (node (node (lf 1204243) (lf 6493893502061884063756) (lf 1204243) (lf 1204243)) (lf 8560226109437932765320) (lf 8892402629997261095088) (lf 12214255632)) (node (node (lf 7046897703) (lf 9076626824669780443150) (lf 7046897703) (lf 7046897703)) (lf 117112149942421) (lf 17114775790) (lf 136350985551916)) (node (node (lf 132504104607919) (lf 96768029491236) (lf 132504104607919) (lf 132504104607919)) (lf 1990885) (lf 3178833) (lf 138552693194836))) (node (node (node (lf 9195012228) (lf 8781388844198808289288) (lf 9195012228) (lf 9195012228)) (node (lf 1728707) (lf 7674737348549831868472) (lf 1728707) (lf 1728707)) (lf 130307900154029) (lf 639043)) (node (node (lf 117657878806662) (lf 6494001588452941152268) (lf 117657878806662) (lf 117657878806662)) (lf 112713566560397) (lf 139104664461525) (lf 95662746484752)) (node (node (lf 59926672416805) (lf 6789194534027151147028) (lf 59926672416805) (lf 59926672416805)) (lf 15101255893) (lf 3408145) (lf 131953475846196)) (node (node (lf 1098979476296204436) (lf 9076689887159191650340) (lf 1098979476296204436) (lf 1098979476296204436)) (lf 15906709733) (lf 3244397) (lf 7084369478396991160372)))) (node (node (node (node (lf 1335435) (lf 9298239993616737894484) (lf 1335435) (lf 1335435)) (node (lf 532537) (lf 8707691956389057855526) (lf 532537) (lf 532537)) (lf 15638257863) (lf 3383707)) (node (node (lf 918828891447050372) (lf 7305739390291907379208) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 1035945575462789314) (lf 114362363281476) (lf 1035945575462789314) (lf 1035945575462789314)) (lf 132507192058031) (lf 864790095440904244)) (node (node (lf 1573020) (lf 6789077437138304417806) (lf 1573020) (lf 1573020)) (lf 44535523156041) (lf 140204310192311) (lf 139646433083408)) (node (node (lf 131403519221903) (lf 8560081966206000955414) (lf 131403519221903) (lf 131403519221903)) (lf 6241755165) (lf 3359023) (lf 138551351017536))) (node (node (node (lf 13221601413) (lf 6789041405042750504968) (lf 13221601413) (lf 13221601413)) (node (lf 2072769) (lf 9076626843361478115376) (lf 2072769) (lf 2072769)) (lf 132506789404873) (lf 131952334995472)) (node (node (lf 26939175854093) (lf 8560226073697495678984) (lf 26939175854093) (lf 26939175854093)) (node (lf 12101424440460528091144) (lf 9076870068527682142312) (lf 12101424440460528091144) (lf 12101424440460528091144)) (lf 62129722695729) (lf 1135023662652096579)) (node (node (lf 127005875364007) (lf 6789194530728616263694) (lf 127005875364007) (lf 127005875364007)) (lf 123709085556937) (lf 16712016057) (lf 138548935098396)) (node (node (lf 4362477613) (lf 9076897045045469675542) (lf 4362477613) (lf 4362477613)) (lf 1585320401457348688) (lf 3211591) (lf 138552156323916))) (node (node (node (lf 10134610055) (lf 6789077433839769534472) (lf 10134610055) (lf 10134610055)) (node (lf 175926223028272) (lf 9076843016143592292400) (lf 175926223028272) (lf 175926223028272)) (lf 130857723322570) (lf 1134992876326379548)) (node (node (lf 3557007381) (lf 6051207673089068548108) (lf 3557007381) (lf 3557007381)) (lf 13758980235) (lf 16577896691) (lf 638992)) (node (node (lf 7046832165) (lf 8560226076996030562318) (lf 7046832165) (lf 7046832165)) (lf 121510330671253) (lf 3162371) (lf 112161863598126)) (node (node (lf 131954281685164) (lf 8707691955289546227748) (lf 131954281685164) (lf 131954281685164)) (lf 1892515) (lf 3424597) (lf 138552827412566))) (node (node (node (lf 13422895236) (lf 7231871349203642138632) (lf 13422895236) (lf 13422895236)) (node (lf 97926681079912863791333380) (lf 108863999754296) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (lf 139104127590605) (lf 15033172035)) (node (node (lf 3825393685) (lf 8781442889593360089100) (lf 3825393685) (lf 3825393685)) (lf 121509793800333) (lf 9150688575524852891828) (lf 1135002771930857488)) (node (node (lf 11068532859376786292748) (lf 7674674278363839266836) (lf 11068532859376786292748) (lf 11068532859376786292748)) (lf 16711950549) (lf 3211543) (lf 109963377180726)) (node (node (lf 101717107859607) (lf 9003056033251550101540) (lf 101717107859607) (lf 101717107859607)) (lf 16443613413) (lf 3482023) (lf 7379562420672666271798))))) (node (node (node (node (node (lf 548883) (lf 9150449851752004452406) (lf 548883) (lf 548883)) (node (lf 1107986675685179542) (lf 6789194543922755797030) (lf 1107986675685179542) (lf 1107986675685179542)) (lf 15369543845) (lf 3539321)) (node (node (lf 1155085) (lf 8781397851398063046664) (lf 1155085) (lf 1155085)) (node (lf 8412670172896167502018) (lf 114361557975096) (lf 8412670172896167502018) (lf 8412670172896167502018)) (lf 1957999) (lf 16912449603)) (node (node (lf 153935386148872) (lf 8560117989505461846028) (lf 153935386148872) (lf 153935386148872)) (lf 8707854109071898132620) (lf 69827109511223) (lf 864791188308672528)) (node (node (lf 11611185293) (lf 8560226080294565445652) (lf 11611185293) (lf 11611185293)) (lf 104576584825608356753915930) (lf 3391773) (lf 131953610063926))) (node (node (node (lf 4630585349) (lf 13154345028) (lf 4630585349) (lf 4630585349)) (node (lf 105565532897460) (lf 8781587019075087368230) (lf 105565532897460) (lf 105565532897460)) (lf 16577781959) (lf 85766403489808)) (node (node (lf 43433863536651) (lf 9076626821371245559816) (lf 43433863536651) (lf 43433863536651)) (node (lf 1646665) (lf 114362497499206) (lf 1646665) (lf 1646665)) (lf 1080995317913796782) (lf 1080969474624847936)) (node (node (lf 319523) (lf 6125057700878335901710) (lf 319523) (lf 319523)) (lf 62127843434513) (lf 2039929) (lf 1144050653250650128)) (node (node (lf 1071953480082833550) (lf 8707691947592964833302) (lf 1071953480082833550) (lf 1071953480082833550)) (lf 16980353237) (lf 3375425) (lf 117661166649416))) (node (node (node (lf 2617319431) (lf 78074452492296) (lf 2617319431) (lf 2617319431)) (node (lf 2072749) (lf 8707746005082144538672) (lf 2072749) (lf 2072749)) (lf 136905372803273) (lf 774708756574732316)) (node (node (lf 26939175837705) (lf 8781695088973470040072) (lf 26939175837705) (lf 26939175837705)) (lf 13490512009) (lf 13577312604388730732592) (lf 1144052852273938499)) (node (node (lf 3825524773) (lf 8781442890692871716878) (lf 3825524773) (lf 3825524773)) (lf 5839167571) (lf 1711436586065756268) (lf 95669054717996)) (node (node (lf 62125695672337) (lf 8707610890496253411364) (lf 62125695672337) (lf 62125695672337)) (lf 876645) (lf 3424585) (lf 16643981390))) (node (node (node (lf 13356032135) (lf 8707538817509052563464) (lf 13356032135) (lf 13356032135)) (node (lf 565315) (lf 9076870037741356564528) (lf 565315) (lf 565315)) (lf 68726792429613) (lf 12080144436)) (node (node (lf 954848892909928580) (lf 6789140486433576091660) (lf 954848892909928580) (lf 954848892909928580)) (lf 59928820162573) (lf 68727597867061) (lf 16912449552)) (node (node (lf 7046897713) (lf 7674521155976508391444) (lf 7046897713) (lf 7046897713)) (lf 14430134471) (lf 3482023) (lf 138550143057966)) (node (node (lf 64325255864341) (lf 8707745998485074772004) (lf 64325255864341) (lf 64325255864341)) (lf 1876069) (lf 3440987) (lf 139654620758136)))) (node (node (node (node (lf 1204357) (lf 1116998268757852224) (lf 1204357) (lf 1204357)) (node (lf 4362543159) (lf 8560081975002093977638) (lf 4362543159) (lf 4362543159)) (lf 7047274535) (lf 3391869)) (node (node (lf 42334217707533) (lf 7305703361494888349704) (lf 42334217707533) (lf 42334217707533)) (node (lf 1630279) (lf 129754720993336) (lf 1630279) (lf 1630279)) (lf 69826438324303) (lf 864785697394393132)) (node (node (lf 10478164980977407000588) (lf 8560181039900245147660) (lf 10478164980977407000588) (lf 10478164980977407000588)) (lf 61028331806791) (lf 140204444672231) (lf 954868679756480528)) (node (node (lf 1433647) (lf 127553281785876) (lf 1433647) (lf 1433647)) (lf 1827019) (lf 3522845) (lf 109964048269376))) (node (node (node (lf 4630814725) (lf 6789032397843495747592) (lf 4630814725) (lf 4630814725)) (node (lf 136352328261812) (lf 7231952435987167510576) (lf 136352328261812) (lf 136352328261812)) (lf 8121032805) (lf 94562496643088)) (node (node (lf 9961593105863934074886) (lf 8560172030501967134728) (lf 9961593105863934074886) (lf 9961593105863934074886)) (node (lf 57729796874311) (lf 9076843033735778336848) (lf 57729796874311) (lf 57729796874311)) (lf 1974385) (lf 954873077803057219)) (node (node (lf 810742502000967812) (lf 90169483231246) (lf 810742502000967812) (lf 810742502000967812)) (lf 53331750363153) (lf 1693419988130267192) (lf 105563585773596)) (node (node (lf 35737416622125) (lf 101165136543766) (lf 35737416622125) (lf 35737416622125)) (lf 8523604055) (lf 3506497) (lf 138551887888456))) (node (node (node (lf 4764852231) (lf 7231790284410349322248) (lf 4764852231) (lf 4764852231)) (node (lf 8523358271) (lf 108863462883376) (lf 8523358271) (lf 8523358271)) (lf 1117020816129425608) (lf 864780749122306076)) (node (node (lf 10035244958226898321416) (lf 9003074032256896827400) (lf 10035244958226898321416) (lf 10035244958226898321416)) (lf 128106595131529) (lf 132507057856721) (lf 11543085072)) (node (node (lf 3288653833) (lf 7674674275065304383502) (lf 3288653833) (lf 3288653833)) (lf 12544200348022960848916) (lf 14093884496544902398014) (lf 116559775957036)) (node (node (lf 62126769446929) (lf 8560081973902582349860) (lf 62126769446929) (lf 62126769446929)) (lf 106994141370981130044981282) (lf 3457357) (lf 123159530176596))) (node (node (node (lf 139273) (lf 6789140484234552836104) (lf 139273) (lf 139273)) (node (lf 1614019) (lf 8560172056890246201400) (lf 1614019) (lf 1614019)) (lf 139104396091627) (lf 13422362691)) (node (node (lf 1237015) (lf 8707601870102859120652) (lf 1237015) (lf 1237015)) (lf 100344827939109294114947084) (lf 136905641320629) (lf 810743593928343568)) (node (node (lf 3154485291) (lf 7305649324896429572116) (lf 3154485291) (lf 3154485291)) (lf 14430036119) (lf 3244301) (lf 12080234548)) (node (node (lf 12416622741) (lf 8560181053094384680996) (lf 12416622741) (lf 12416622741)) (lf 7315693637) (lf 3342691) (lf 8855301941074556616748)))) (node (node (node (node (lf 1335431) (lf 1144026463994495052) (lf 1335431) (lf 1335431)) (node (lf 66524816023605) (lf 7305739406784581795878) (lf 66524816023605) (lf 66524816023605)) (lf 6912794663) (lf 3506557)) (node (node (lf 112711552966797) (lf 8781442887394336833544) (lf 112711552966797) (lf 112711552966797)) (node (lf 127008023060679) (lf 108864805060676) (lf 127008023060679) (lf 127008023060679)) (lf 140203907735787) (lf 1116987276527599660)) (node (node (lf 1286293) (lf 8559955861018387841038) (lf 1286293) (lf 1286293)) (lf 61028197523471) (lf 140204310421687) (lf 117653516173328)) (node (node (lf 91277957943850287122169870) (lf 8560027923010472411158) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (lf 8389369941) (lf 3457321) (lf 117660629778496))) (node (node (node (lf 13221568645) (lf 6051171642093026263048) (lf 13221568645) (lf 13221568645)) (node (lf 1581237) (lf 8707691961886615994416) (lf 1581237) (lf 1581237)) (lf 8121032777) (lf 105564055535632)) (node (node (lf 11678113930) (lf 7674737322161552801800) (lf 11678113930) (lf 11678113930)) (node (lf 44535120437257) (lf 135253889826896) (lf 44535120437257) (lf 44535120437257)) (lf 62129856913457) (lf 138546787237955)) (node (node (lf 3691372583) (lf 7674593210272011567118) (lf 3691372583) (lf 3691372583)) (lf 101553901283135817486237712) (lf 16712130745) (lf 117658213859356)) (node (node (lf 7583703087) (lf 114359276273686) (lf 7583703087) (lf 7583703087)) (lf 17114587351) (lf 3195205) (lf 117661435084876))) (node (node (node (lf 10134560903) (lf 9002677715489687502856) (lf 10134560903) (lf 10134560903)) (node (lf 1441187619047669808) (lf 114361021104176) (lf 1441187619047669808) (lf 1441187619047669808)) (lf 16040960235) (lf 954848888547205148)) (node (node (lf 1543675923) (lf 6789041407241773760524) (lf 1543675923) (lf 1543675923)) (lf 1663051) (lf 1085498367919390896) (lf 12885426192)) (node (node (lf 7046750217) (lf 101164599672846) (lf 7046750217) (lf 7046750217)) (lf 16443416773) (lf 17114775774) (lf 100067235512366)) (node (node (lf 105564995961004) (lf 7231952429390097743908) (lf 105564995961004) (lf 105564995961004)) (lf 1876131) (lf 3211601) (lf 139652204838996))) (node (node (node (lf 109960357789828) (lf 90169080578056) (lf 109960357789828) (lf 109960357789828)) (node (lf 46734412161093) (lf 8560181064089500958776) (lf 46734412161093) (lf 46734412161093)) (lf 132507057823949) (lf 14227767363)) (node (node (lf 117659959222418) (lf 6789194529629104635916) (lf 117659959222418) (lf 117659959222418)) (lf 130305886871693) (lf 9298276040563618513108) (lf 954858784151683088)) (node (node (lf 59926672416781) (lf 8560081965106489327636) (lf 59926672416781) (lf 59926672416781)) (lf 15101255881) (lf 3440913) (lf 136351522422836)) (node (node (lf 1499191) (lf 108862657576996) (lf 1499191) (lf 1499191)) (lf 16443580645) (lf 3244399) (lf 9150449850652492824628)))) (node (node (node (node (lf 1597579) (lf 9298276037806919712880) (lf 1597579) (lf 1597579)) (node (lf 8120705081) (lf 8781478932684030279718) (lf 8120705081) (lf 8120705081)) (lf 15638257831) (lf 3473791)) (node (node (lf 25839664226315) (lf 7674674271766769500168) (lf 25839664226315) (lf 25839664226315)) (node (lf 963880284776317062) (lf 9076843027138708570180) (lf 963880284776317062) (lf 963880284776317062)) (lf 140203907735727) (lf 954862087988478004)) (node (node (lf 1835164) (lf 7305586271203111387150) (lf 1835164) (lf 1835164)) (lf 44535523155985) (lf 9372063017957968363734) (lf 1117009263874179088)) (node (node (lf 131403384938639) (lf 96767089967126) (lf 131403384938639) (lf 131403384938639)) (lf 8389369885) (lf 3457327) (lf 139650862661696))) (node (node (node (lf 11074183301) (lf 7674485120582419595272) (lf 11074183301) (lf 11074183301)) (node (lf 1482925) (lf 101166881374256) (lf 1482925) (lf 1482925)) (lf 136904835915977) (lf 136347495456784)) (node (node (lf 44531361898509) (lf 8707800026287440527368) (lf 44531361898509) (lf 44531361898509)) (node (lf 13490512069) (lf 134155988795496) (lf 13490512069) (lf 13490512069)) (lf 62129722499121) (lf 1144030862041055299)) (node (node (lf 1035927981531652258) (lf 7231916388498450808846) (lf 1035927981531652258) (lf 1035927981531652258)) (lf 132505178579145) (lf 1121531563521933496) (lf 7896017197248293535772)) (node (node (lf 3288702993) (lf 6494001601647080685604) (lf 3288702993) (lf 3288702993)) (lf 1843423) (lf 3227975) (lf 139651667968076))) (node (node (node (lf 11208351879) (lf 7231799291609604079624) (lf 11208351879) (lf 11208351879)) (node (lf 175926222979120) (lf 127555160834096) (lf 175926222979120) (lf 175926222979120)) (lf 1941613) (lf 1144000075715338268)) (node (node (lf 5704491029) (lf 6789077436038792790028) (lf 5704491029) (lf 5704491029)) (lf 1053954476615417994) (lf 16577880275) (lf 14227767312)) (node (node (lf 3825508361) (lf 9076734911060837531662) (lf 3825508361) (lf 3825508361)) (lf 65427317907479) (lf 3195139) (lf 116559910174766)) (node (node (lf 1482805) (lf 8781478931584518651940) (lf 1482805) (lf 1482805)) (lf 1990891) (lf 3408215) (lf 139652339056726))) (node (node (node (lf 1006739467) (lf 7305658325498614562824) (lf 1006739467) (lf 1006739467)) (node (lf 97926681115941660810297348) (lf 8560226100085774745656) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (lf 130307497500845) (lf 15033983072)) (node (node (lf 3825393673) (lf 96766418878476) (lf 3825393673) (lf 3825393673)) (lf 130305886822541) (lf 9298276040562678857908) (lf 1144009971319816208)) (node (node (lf 97318390243469) (lf 9002839851673342902292) (lf 97318390243469) (lf 97318390243469)) (lf 16711950537) (lf 3408153) (lf 112162400469046)) (node (node (lf 135802102669479) (lf 9076843009546522525732) (lf 135802102669479) (lf 135802102669479)) (lf 15906676933) (lf 3252619) (lf 7527136373262611120182))))))
set_option maxRecDepth 524288 in
private def p15834 : Prog := (q (q (q (ReplayFast.packedGroup 6 0xfa425d843896c70b1c03d460b80fe182c2ff40d584ce01fc2ff802b01aa16d25b0c18513b9035600480d501e9278e16689e296bb0b1c4fb430187420c02308c07f005618424f9c9db11ce27cc4eb49cd939e27344f988e48bff00ac2ff4b558f4e03c43be4b0b86b20a32583c3f905152b6e207841713dd2b4e01b805b00ed17be2f789db138205444e546118c2217fa4f9c02b0bfe10345aa48dd91ba265c4ca8993081a0c44027802b16aa17fa496c5d90b7124ae02d829e878b09f41e282928c3b015c585800f01e9184600485b48c172d74055460993ae0b944734603881a0a4a2ffc2e5161117f62fe892b062a27ca2fec311061e24b22f7c5ef139e05344e245ef82aa059c4df45ed8336179e2128140854710ac15145e5883a0a8a24ac4110929137613784dc852b09a414a45e38a822c1a088c1090221044e0848112821b0424086410f8212043a13cc26704f109ee133827a8273049c09c454f8a86153a2e8c54115a516ce2a08ada8a9315042a4454b8a82152a2a8c5430aa1163e2d9858e8b0b16cc2c245cb8bda17422d2c5ed0b95160e2f685828ac716942b145cf8bfa173a2e4c5fd0b91165e2fe85968af317f42bc45c78c06171a2aec6110ab908d630882348b4718742d145d98bfe17622b6c60b0ad900263048008879f17bc1e743878bce0e1a2d1c5e3070d15762f28386846b168c11a40098aba00222b1c56300112d7e1ef8482968f105c029831105252c6e211829c9627013c5a34b0380ae2cf2580c27116351c86095872095ff014c589434984de2c0a16fc26f160105060958140827f04ac09f427384e60b7a09ac129026904c60948130826704a4099428984de0a22151c271054509d613a8348825f04a4097428b84de0a2a143c26f050d0dce213837280c7018c57f4af584de2bd2115c22b046e08b25aec5710b692d6e03f80ac96b3006c04c4b5788462bb25aacb2705252d4e02c807485fb0ffc17e4b51847e0772596c059165916562d28594969f015403b4b4d80ea003405a4adf806e0b3458541ef8842115c1f2411795be01d2076c1ef022e03b2596c12b165923f621388fc8bb718442ed435d8b0e095a1aac35d06a909fe133827e965b10a45964ae980ce2ba21b9c27100ca0dcc1514b4b82162d2612a811c8be7182c2f945718c1215c22fbc5ff0bed2ca61fc83591651112620e8448968f104418b829285930f7c25342a184e2107416482a08de704ac379428d84de0a325a2c03300e92d0e05685730b7d2d061e984a6967f106c2254b3d806201d259dc3f7089d2ce61678b3085fb09bc01e82fc892b0c5c24a4b3784ca0bfe08a811c85fb0bfc14542f585fa0bd41c9444987f21122286c50d07c92cd613281da828704ac0a14b33883a0b04598c3f9089d2cbe08a80e688930b042244b2d83fe050a595c457094d2ca6137804116512bfe20f8afe96530b2c1464b278b6e16f2592c5210a4610845824b2387be12b230fc0670c3d137626e840307c90a5620a836105292c861fb8539089d15ce2ff8572963f002c07a429d84e20a7258ec2d300f52c6e03082a08de7019c37948fd86da0a7207cc03100ea004c04e40f781f2005407b48fb825200ec09747f7844608743fb40d981b2039227fc8fb11f212d447e44fb89fe0f5427d4b19867a0e8418546158a820e6c0478b0708d205f430a859b8bfa166a1aac3550725167e04080988a4b065c2a1859e8a4314841ed8524962f02040594b15802e0f92589c417052709a41494b11825610941f24721884a01640a047058e421c1427287008e43139c2748720961f16ec2ea4b0d869a184c2eec6030bb9180620c844a84b3093412c45658aca180213ec26704f916ee30485ba8a8f15042a34b0b80ae01da584c26707da0ad413e451d876e14742ab44f5849a0972278c4f509e20f92583c4690a952c161da855881d307440d2407d81d2003c076407b80fa002c03d4b0380820a222b0c01b002a02ca2afc0090ac2157a152c06505490e362868557071a13822c0c6030b010a961388373084e0a92580c3f9050d2bfe09581fd02852bf6095841f02812bee11d811e95f30fdc2254af782420e9408e4af5880e010c1454af3883a2bb2578c08501650a7e138829e95db09c4150461f84e22bb22e9c61f0ba52bbe22b84a495db10ac1504aeb84e20a92574c27108560a92573c3a1067a0c0a2b7c5ff0add17d62ff85f495cb137427b4ae387420c0a2dbc60b0b6d1bce21581428b3318442cc45e18bda17822d0c5a10c0616220ddc1cf03761bca570c61b08ae120a229c5a10c06184a228c45107a2114a30dc3d107a612922fcc5750c2d1316262861b0c3a17e22fdc4c30acf159c2fd460d95961832564c54309122b22255c54109552b7e00680b295bb15041cf8adb89ce152256cc59104b5161e2d4857b8c22161a2b4c5690af52b5e139827507252b561a3835086cb0d1c1b24ad3873e118c2a54ad182120e7c0884acf8a82085c27382590a8e164630785a889570e7c2a444a98c12164205cc4a907b212aa05bc0b7002602e22d8c62304b215ae2b585b08b3f167c2a8461f8bfa187a2cfc61f0bfa167a2cec61d0b39183e308860e959b01540594acb8c3a186a564c24f0762154412e858d8c3618742d345758ad216321dec5870c2215d2192c32507560ef2563c2db0601) (q (ReplayFast.packedGroup 6 0x14960b780a50a4918461ed83d109f914960d8825309261492305c08b0225182654c88bd055a2a92303c2a9056e22722ffc87313f6055c4e345118a220edc2ab45f7868e168a2f8c49f0ab117b62c6854e8bc710a409f437386e60a8c101435186a2184a2efc401026517561cd854a8b97100409845c18a26155a177c39b0bc50b6616c82ee86a317741a84507875e141a2dfc24f0a9d16f624989648a770ec429d44398c3210e22cfc4eb0a9116561c783068ae70ffc146452b872e1036295840d0a910fa62c8854a85d70fa41754571886614b2229c4530a9115be212813e8adb052450745658ad6181a29dc4890aa1141e282854e898f10cc0e684c689ab109c14e44a98926154224ac0dd0221114e22981ea889b0e5c27285488873139425542c9964a1084164442f8a16153a202c2510a0e153a176c40505d9105e20c844c881f107c09f440d8aca184a202c5cf0b150fae2f0862087d3172c30b43cb8c26159429743c78af615fa1e2c3fb02610e2e409843710310e1e032829e870300d4099405d80ba03d21a5c327065a0d2a1b5c3b50aad0d9e0308b568053017c014435b87f618021a5c27d164e2bfa182c407060902be2038043015d0cde2ef8362851300f4144430b857e2c2a182c04305190a861b58367072509fe08a859e83e307c409a427b80ca2bca13cc3f304f907f616d845c833f1074226419380c22bca076c1ed01d90646227841909ad063e2ee8386830f101409a4141806a01e207cc3fb026503b60c3812e815f04d411f8132815b101c09a40ab880e04ca054c05b0541029e01a807481270c141c5830a805b11ec26a4029833e179a001c92f00f60b4c016805913f2029c18880f9165a2cf400189ff11da02fc055899706c21c5a001c02d00b22cf44fc856f13f2029c188804f00f60a9c20682930b7617c42df85d90ae616f42b685b701f200b402c8b3d051e02ac16688dd01260ce41dc80a9139a00a421c852707020d2c0768721031e02bc056800304fd03b6188804f081a0a4c2de85b701da23a4478827f00060642076c311009e103414985bd0b6e01fc2ff819113d100a602c8b3d07960fac1f689eb005200cc1ad80ec815301ec15389f9014e0c44027840d052616fc2ec802d01f216f42b68573059a024c19c83b904ca0482049c059167a12d40a085ed0152024c4f4414189820504472872100fe063c056402b80560b940c941f7877615742f44193866e175c2ea85b70b760f1207cc9f900f60a9c0168059014e03e41668a01009e0c4420682930b7e17640fb84330326031419b8167167a18220fbc40d052616ec2f88193098210e41f6816713ad064e59e89cc8323013c58981931685050626084b513a503e6053804f13f20c44016805900f60a9c1668b3d13e603e405f80a911d223b420682930b7617c425a83ed044610e207cc21d04c61c3206ac429028102be4c988e900962d6a055c1fd01ed02a602c85ed167a23c2016c92f139201ec15380a713f22d1c2df8573009e0c4401680c5032202ba016c02d13a9029e5ae807a813f186c300409588320fd4264844a809b0fd4225402d925e01ec16980ab009a27244fc83110a4e01ec1538b470b7a16fc2db856d0bb2025416689e5078e23b40188b3d002600541f489fb030a03e404c82e1022a25c4016827b06960e041dc811b066612bc0ee4095854e27e45a385c10b2a105c02783110a4e0254132822d03ee04e4219842f031e075c166809f030a27b405382e31405029e2df85d90b7a16dc13c833306960ee41c0409f968e16fc2ec85bd0ada0c4429d89ec805316dc027826912da23a406b807f0052157a04ac2a7168e16f42db804f0622055416689f313ae00c459e83ed002a02545848279005a0d2c597896a812b0b841718b6101f101364e489f900f602ac06a804d058e27ba026c495009a027c163899502aa276413280a9014e25bc59b88eb017e0252053c40f04ce013409380d7005a184447589f1161216d42548009014e04e204fc495054e0b1c4ca815513b20994054809f12de2cdc2b888ea813f103c133804d024e035c016861111d627c458485b50b7212a400485d9027210cc04f83368ae302fc30540d59606035229dc3c711e5035606a82c71385035624a8057024e013416389ef01aa23aa24ac2c713c502ae03d82d301550f1e05f809283f3133430040ab925e2d8c03d82a713f20b344fb8269009e27240938adb168e02ac2de85c1017e16dc2ca83c713ca23b40188b03167a265c009801507d227ec0c280f901320b8408a8971005a035c13e855f07e2027c4fe813903ee07e44ed82650a7608b21f4c2e307de09e413e834b005a2cbc4b843c793922d1c2dd85f10b7e17dc56d83e90ade05544f08265078e0fb421c84af03ba061450143c793ce06140ee81d7095e132c0c7843913d20f1c24a456f817e23ca055c0ab1401024e03f802b05ca024c19a810b0772047a055c2a713ee2d1c2dd85f10b7e15cc56d804f06220fa40aa89e104ca02ac057818f032a076c5b284af07da10e2055c0ab015e01fc0c7819511de076c26588f0815307dc0fd822d0a6e27d204ac07f0bfe00ac17285b50b7215c42b780a9012a063c0b881d68c1701343054b6593ce27a40c284cb03b100a62ff802912d927c617082e301f206144f8461184ce0134093861087d3) (ReplayFast.packedGroup 6 0x2c04c403d807a0a2a512c1630292289254cca45055a292a04ec893111a0aac447401b8036003c04e49fb828a056c440426f85aa09bc14183e4835f2a640d746eb8dd607244fd4b85860a024a201c42b0e2d0d2657a82870692100c0fa4b839122054c5064b8187f20a325bfc24f0a912c56417888b0196227a54cca99162a05440b3887a962b2a64441814d11410f7e1ea83de96070f5c1f0848495b310041c0481987a220624fdc6cf037a1baa174c2e91501050602d814093ef27ec4fb8ad90296058c5814ad990de055c4e041af835e281c507816b10f106be0d7889302aa222a0d7c15702a628d20d6c1af03591fae2c8825e835b06b43f581bf0de123ee1ed83d109ed152658a85488e9323ec0e4874891f71b440d986d68e9306d43ac474795b211320d7c1af0e8e06e436741af835e070c36846eb8e9206fc36b432f80e20cbc15e45698ad2097a0d6c1b5035a1baa2c3c5871025172e05585cb11f6024a5bec57b0c1e24e4475808716f9038e27480e29647087c51f499795f6048200ccb7f00320f9226fc4bb14ad045e02a81168163003400580b2803f2b5c26f83928033006400f80b08b6316c4128459982ae2852075c14b117900ce5a28033002a03aa11ac4630469151e0708ad4846b139c2a341e187b62c8a0bdc60f0a8e166411a81e102f5186e10a89970929044600e80170c35038e071811096ff007400b80b096fb117c0c64615849e18525bccb79113223fc0648a5696f32de406580cd10652dee4b08a570182230a5bcc911018e230a4c5c1cf1591114e461898b01f626da0f5c4eb072e038422940e381c607aa5bbc4790a990c66193831889e70ea423e84f30a992cbe597858896eb270c30b4b6f88022dba5b9c03b07f604d25b8c16314692dbe01a81349387163c30c8adc8c2f0e7c24a44ab883e270a0f4cad113c207a425541118732038c08845a1925e17e42ea40ad82c62a32021c0430159079e2bd860f15a2079c25541eb8b4207aa2bac6170aea12525b6c00f002a01d20c3c03b030d2dae482889f0176253a5b4c24f0a7523f625088fc96cf115c21284a496cb2c5c030805505a92d8600580e696bb12c451c4b5b8026002c04e4b57854e09e2402c21d042220125a6c15511112d1e0698315019d2d0e1fd83f703e92d061888a4e8bdb0ec42f646158c2a154259fc3b70ab52cde51b89cb02f223da30dc0b30c3523e602a8b1691ab0f6424145f5967a00c4009809887d717d446a80bb018623e21b1c3eb06c52cbe2c0810293d701c44f5459b8482047a0bec59b02f92c96127825c962b164412e443981be10e2589c161141d27f604589fc907720ec49e815f12512c0e43d886b02c2220a4e7c0c910790f1e1e3810681372cf4018809a8adb2c0c4e7856d11252c0e581815702c626fa4b8c39912e12c4602a805903412c2e44c8a15161305244ea4b0390da052c43c4aff968a00cc00a80e695b7107c2254a9982ca05a40a78a1a8bf7117c2fd4a039196057443b49ff855622da4f6c88911320544465499f80e204124bdc97b01f6267a46ac83b11aa03244a145f5907620b405f889088db27b4444445588aa17d4236443995a2163c21c49fd92720ef406749fb951a27de4fa815502a6232a09bc137042228824faca211112057c4e449f380aa2d324f8c56f0bc6155206ac05901a9050e0d281a1084a01640a1409b8026026a4f7c255024127b643b814b119527ae05280d1864603424f4c587125d12a61d884a88c2b185431145958af6070c4f442e985d229b21c4c3890b2915a62b480d093d316a412e49e5873e2794088452b89ca14aa4f3c477081127962fc84aa8b37166c2c549e3867e276623d84d2805b0cfc01645878b0e097216cc39b08d20b62474c3d11681160e2c185ae8a370e7c47485d08a2f146c28b45698ad216ba4e9c1a31386069207cc03b01f1273603788f09387017c0a149978b0e097a177c1c305dd265622384d88a470f541e8852289bf137c1f24993817e23fa47ec4a307c913d60dc84f48a2f145c1f248f1814a0c7c06842d9811e0c7c16c46158ad6096a177c2ef0c2a1864119856b04b9182e30c856b12c9175623085d48b3b07242ce45d1873e182a204c2830811167e2e8839f0bf2182a2cec21d04bd065e0cb859d0b4d149624c849d07c90d2e198834a80570aa4015442f809223c2185c3b10a490946128842e84f300bc13c42a3872e167a020c041061503b601d80ec852b09c447e405180a20a52055c0430155019e03382a283df15640f7855690270e74409497181be0442217c3af085d25be1d7824f0a0a17b44b2496d8386095a4b5c3990c1524be1ce892e92cb088412f4939873e044a1aac04106aa15ca497c08d02251436287850c85f70bcc17d839290830ff446e4839907221040b48157126121064a2814f127120e641c883b02a2210241bc839028a20da365c9291262052441d45b781e21e221f6c5b707d9006600c8b148a6b038406f86ca87db0fb413e418b807610040c5813287eb14d459f419f89a20fd40cf44a78842129a2efc1810bbd23c6156829289fb0d5c27e419d833a02da477c92d04f923b62d4825691d70e7c2a548e98b1e18642a543df87be121246ec457162120661ec848490270244089471788e211dc1f2462188b60e4a30dc12b0341184e0df806f01a5))) (q (q (ReplayFast.packedGroup 6 0x46c33583e307ae0f841ee80190c520e8c341822112ad14b65a4851584c619aa27ec325099f08fc32644578c520f8c1eb83e107ba0064008801700ea1984037812b025211b44448847099a0654469440780de211a192c263064a19aa17cc4e70a9109e62b785e30aa5014626c845709b5012e17282a904f22c9c028400981ae012c004403f880e00fa178c2f905e20d4c1c94483838a1fac2a5410f8732043a17bc2b50ac1020e17b808283fb11d40fe446f876e14542ab4111822211bc0d981c90c6111be31b812b0022005c037807508de0514444446f825221da088c1ab022101e603c862888bb04ac2678447142a052c52f4447828a057451643a9938205140ad887a874719cc052866080f308f4090824900f10c9612a81d680f32d2411e864f075224dc1928079074623fa1d4c08b048e1a3a1d1c23d064a091c0ee4325847a2d2449b8243064a1a8c123868f0d3a1a941e1831f025204b44fc4325864a0e8c1eb83e308f20d0404984fd0a990c96121864c854704ac0d44079847a091c03c426196921a7212dc0a512ad07ae1da85f083d30a8c11881ea83cf0ea45bb41e38682136a06dc2410239026612d85650a5901e603c81e90c5a071431e40798c6e1a9c0e3868e80ef04ac09489d5172628fa010c23d04c2008403b80790d2a1a6411d8647073e08dc346812901321a5c326869303ce17a4192869081331a6411b83d707c6149c23784f9013101e606d82370d320f5c1f1807909f220ac04c4079888e01e206dc12b025217ba04cc2370d1a08ec323812913ca2a4450280db03c501e6008801700f101de11d8077013204a422e88f311fe1176094817902ee275204cc011003a0262010c07704c208dc22e80210d19117611d8011003a117404c848288bb04ac094817902ee1172241c12b0252120c0ba89c1029a238a241c12b025223d4416814911c901de03b84828aeb054443844cf825604a4513417393ba28dc0b9890888bb21b44e08153137d0086130823b046e04ac0948021043203964e0888b0292281a010c12b025200844e0814d02ca21aa010c02100220394095812d028a056c22e884a890708ec11b86250c8218cc1cf857511d501de11d823700ee1954010801101ca04ac09481bf08ba01bc4248145109501de1f083d70022005c532848316061994267833f00ee04ac094856c8ccb08ec008801d013204ac094865504c2199447288f5028e23da332c12b025227ec064888b10da051c43c46558022005c03a425984a6163412c41e98386073c34a41e78c1e15ec0f381e88c9b1994131837d00420044332811b01ca04ac00b81290caa1a7c319864d04c201d4037884d1092051c425465586fa199408d826100420044072801700ea25d432a864d12e525d6008801700ea03744b9c12b025208644e08975028a25ca4b4c34313291996332866b0c52085400b812b002204a40378075115214f42364831849e1a22151c8310545193606f80e10c9924de008801d048e026246cc1cf04ad20fe124860c906318642b58936820f01c4083482b8d2e11be34684e70d31117634680dd0c8d0e3e2378559071e11721f5c3eb106220ac41f80c711b1259e4b48863134a04044b3496992d2214c07f897c92d303f407d889e91fb069442081a08b2b040407f89688a330fdc57245158a32145413f4429849e0884283858d0851044e0458595022510362738217081923761da80b88c070abc1998b0f0c05144e0558ad901251166289836a877b018414f40cf819e0ef4089408388b2020c13942ed85da23f228bc2ed0a2d1436176850c90830bb446e471785da2102292c2ed0a4907be17681ee89e30bb438b43e585da13c213fc2ed07c9008e1768022807300e413f4351872e0d425cbc3d10a3d043e06f810e963f0bb420088dc801f003c58f4b95843e2e2e0e4825e9627070c12e4ad7876a154a55ec433157919fe0e881a285db0bb433f49d195ae27444ee816510e52b5e56b88a302b628da56bcb8b02b22252568c46d0292058c5164a1b82d6058443b45ef8bde2b440ac815d028a286a568cad1028e2c4a56ac15913f1283615782bb115527ee4fc89fb1419272e1cb834701c20d42441c15b028a057444149c19382272c0a7886e95a3281c0a58a3491e705d44794a2793aa27fe5008151139119fe1dc867e93eb07440d043b9877204841dc8afa915b0acc456493b92e2037c1e34937842a096a297c5650a5d23be4778317061e24da477ca27062224ea306c23d023917e6306844c8ac30ae44ff440388062b421e0c39f05d623aa176c3bf07822b5a046c08d05d90d3e4b880df0b1217741a74429849e096a201c5f911d507c621084cb16550276201809c80bf0b3403d404f80be02ca015c04f062202fc015418f868e063c56a403f807e07c21b7c4290a3d01762b0805c86770dbc1c341f385c60fbc477833a830f07cc0c341e593ea054c0a3887683c7078c0f289909727051c50a4b91859e01ea5c7c17f01552e360bf80f8971705940af89d096c300545b04605838a118c1f4c3e904b917862f086049533107414e447388e607f21a8c2a309d60d42254c05f15f9100e54c82b905662902129c25309510dce032837284e309c409584029713059c0b2815910e128364488149141920c61f580c1017a0314418482b819a032c4154b878026) (ReplayFast.packedGroup 6 0x141e740d3800a157a046c997032e06c439b808d06fe099a046c269132e023411d83410dc208e40ea87a70f860c8c0698a5681e72d6407a408d932e1cdc07982670dc208e43b087c30f4e1d4404680a500e227f2079c6e101e608e43b087c30fbe0c2c3a840f3876a0dac2e0853701e509a639b87d90dc2167c11c875084cf0dec3ed84390f9908ee3db87370dc224bc2c585cf04721d4416c87c283ef037406f87fa836304740cbc99702361e5a09bc0cb11b5048e0dc824d02de065c4b6410b80de073444c410984961e12079c7610f0a27c409b40d3837e1d42046c75103621d82003c50f15ad00160468005000e02341ca826d04d608f40698541021203cc0fb40d3800e048c0468007072a0eec2f4857b12e21af42f585c904ce09a4321892f065e1ad406986b2800b042c00242298886136a0c4c3a70312153210ac497071d07a610a81e8838f118c24140d38502034a091c3ab0d6d03ce1d58674800b0014091408d811a1912069c26704da09ac413882503ed023611d80050241001e33e8005800a19b4003868b06d6140411e808d0cf6127c3438109073e150406983ad0ce9034e136826901a5001e002866d093e001c11e80f3073e1a1a079c1090a860234263826704da09a4135867b0cde18ac1d780710aba19d42e283230579023631583750cee0d3c046800706f2131c32d865101e60bac2e285db038e08f432e41c784ce09b41a640f3898e023432883230ca5023608d80078cda0016263866f0cea0014191862a800b131c046867104520d0425783a1038e149c1338007000a0f241e68269154e2a7414a833b0c3e2adc4db8a2903f60dac345824f06c60f040798375054215f433b82f30be6115c2358ab28453071c2938681086219d419083c304ce09a45538a9d08922ac20e3c08d0ce2071c1bc8684838f18ac0e38341098e09a4337867500e20c8c553892b1185071e31586810d0a0cb433484c7038e19bc107822906321a2c288867a865b116418c868a845301c407882eb020a16142e641c786620c9c356408f853a1354114408d865a1a2c0478645098e19bc046862a81a7071c19b408d86560232047c08f01a508a624d8ad6811f0ed4114808f098e0e0c2e083b50be2131c337862b0cc60cac0dc824d0732095c10786688733131c2d685c90cde0bae133826900e20af2114c22906fa1a12114c4cf076a0e6c12085570a02103433340d385d61a02047c37506f20cb404786c50d7e0d3c22b865f04921b1a047c46106ea0de41d984c70be208a41cc84dd011e02341a7832b0d5d023e26386570ca2192c22b832b037213e40698247011e1922114c461076617c428e837506f2131c1338269049213c411486b10d421a6c038832b0496083c0dc82bd073a095a114c37906ea0924278851d076609542638269044213f41958241078608a453a836d0aad13f635984570d5d13c631f863b08ae190a230c37506f20bac286824908c11376278865a88c313f432c432d865a0df41ba83c18d0a137433d432d865a19dc1a783c087330e64313432d865a1184343450d8d821ae422b86c2865b0de42a184c704ce09b4134826b0c560cb433786870cf60e6c03883af057a170c2d183c3105113f61a786b8865b131c195866e81a701c4133826901a60af42e38576865308844b28583133d0bae263826704d619bc194832d05d61a1a196c32d07830924322439d8b4a16ba196c32d073a131c1948638873b0f041ce850c8783099c13583c0873b0cb41ce8243048e13f2286c32d0c8513f63178635038a186a27cc65d069e1af2175c39b05d513761278362865b0cb404644c786f6137426344f1869e1aea26ec677069f099c136834e8733099c136863b069f0e641a744c7898e1914267c2490d0d0d8e1368269075e14141b18506898f0dfc1bd84618cee115c3424319849e19d429d85d306310bae23082eb0ba90c661d8826904d6122418c449f82361912046c26704d624bc1ce808c88df08841f1446d8216047222ec2490239016e02d8b3c8033073c00c43c188c20f0222bc26704da13941cb8b0d08990d36272839706990f963b180a50f890f8e0e5825e87c32a3446581531459071e135826d0ab905e603085e482db071c2b385970af210cc03786130446131c0bc816c87bb166c3fc401988c20062008c01108dd09be008826e803f004400f42ed80220bb21ebc0110a2d0e8e008850c864b004429241ef802207ba151c01109e109fe00884dc831300441f24133802209fa011c011004504ae0c481328253056c4444111829e21da010c837029e056c49340118042004203bc14d02b221aa008c1110022117403b853d025600440948b0b08ba0f741eb82d3089d00860088239004109862ff826114560524462426182c6052c44241e5921a2a1c1738a8e8167079451089e1029222a203cc147145900765468a210296278200cc39b07d1005e568846d1392055c50040118a2a004400b801d01661a2433981ab002220c412e85a7159600641d88551090e0a8a008c019002204ac24f81a9002e0074059401180f2265c1318325002204a41eb83e3048a08fc5a4864d09f2098435586a909ce2812008c997064a004400b807507ba0f5c095812915a2133c225432584c6077208fc245169100661928019023d0c9612283248033115c59a84fd0a5a)) (q (ReplayFast.packedGroup 6 0x2072094cb750ed904460948b0b028a04420b9c173166d14963ba80dd0a49154e27d807d06160b644c8454d89f601f418582d912fd15265368a75055a227a094c1291429151e4dd88cb01f6263a29dc21d04462042284c47f0a110c1e22d83068a130a0c58c40eb93f228940758880882f0ac428441f991d207e41bf84168a6f0b1c495452f847e08ba17bc2cb08a109a6297826905ee283229ac21d0446084440342e594e22a0417289088a6311843db452f84d214bc15b82a9117114be45782b1152914b614e84d508462b5a292c77501c21d1226fca6509be297a28cca67097e2ad2164cb0505920daa28bc24b041e236228ac3d111a9143e4da8a7f01fa261a286c3a3046111be577846e8a1703c43c3450986220cd2281c3f907fe136a167c9c5029e21c201bc2cf006e0a320f9c2b703e50f7659f829c87730ee41ee44fd8772180a0f9c3b903e513e61dc8804866b0ee419a44f58772205219cc3b9067113961dc87ce86cb0ee43d4433387720cca02bc06500ae0b52109c50906ca1784109435d86ba25c20bbc1b703661c420bac3fb089505ce0d5817302ea05dc47343a387461dc427287788747139c1d144f3911628cc06488f689e3030c49e438d81820314066883c846308c43f24351872e18120bdc17b07190d1e1a3835089db09243c544dd84921b9a267c23d0dcd04b6037812d10ed131e096886e872b0e5436f44bd897a1b9a261c32f0dad12f63b380a50f910e361c68726894b257c490836112b10e561ca875e8947015c07a449f92ba05844a7422988ee08a221fc397087d0d4e1db849309121be20a5c35305f502b6056814b115102b624f80ad13c1127e0af8a1b140111ce53a836115090e761ce8a5102ca22f2237cac70949111e0df8752878b28c4447816b14950ebe11182110f110af615e845087330e644ff844707310e9e1d783a714050ebe52f83af11310eae4f683ab0b32297a0eac1d507890cfe52b8b411291042619f83c9054608a4084446785462b1a0eac59503a90f1643488a901fa2162059c0b3078a0222114c33f04510e36284870a82f71414285870882af15040bd415582ae0e340aa816b11090e3651581531189055e54488a302ae28721c4c46f043e119a0c4c479042a062424d85550836134a0d3c1a715d909fe3088389012609fc2ab40a189e602841c682ed08e604ca1c6c4ed071902861ec84a301411246107824f0b61123e3088af88917093c2fc850689070eb42fb43d787ae0daa23ac0b1169d11ae235829c800f126c003446b877a069e211861f034d119e219852e88cb29cc48682e5150d115e22b849488c303c43bf445781ba086c597444990020a443fe444581e21dea21fc4eb0a8d103607886d483ef07dc39f80e10e85084e109857087c303c408243cf846e1b4a119c0f10b6e14143c6410580de0844082409188ca07142c3823301210f2624e83c8879708643fb417d879616ca048c813012205f21e6c26501650f2621e84d886ab0d54374412b880204aa010c0210d950b0e1618ad2878314c428c43bb849a093c3b443b78e321bd4245871c84f30edc28e8278875f058c4ea43ab82d2053c51643a782d2056c5004011892e00421a6c4bd156507560ea89ae86330d343b2414b9436232a09bc929128a052c49840bd96f60c6406680c5108d01e605e8079026e25221d1c4e90fa90e760b3816b112103064a78a330182227a1aac7cb014a1da2175c2eb170605941aa4399942a297c0a589d480f302f44b0401d803a01e40aa8161139102261f080891152055c510407980f228021b1c06f06c5014626c805109590e5605287c0871f01bc46143638ada220c2ba886a86ab0534440434f96222cf21a6c0a50f8d0cde40187ff04ee1ff2197c793014a1d62196c24b049a1fc2194c58d09e90c6652b89490186226216cc70505b21c7a185c5350d9a037438042eb913e28640a78a32846308c43e942d98e4a13ac38142d188fe11d4099408981120f8205ec2d1018a02f448842d19326295a15ec2cb05a2024a140c30306aa0c1a134c60905ee22b4549423b887e111409940bb9186258405d891083fb18840fe423189d613943bb4129825227220eac0fb130106c60518197847a002208fc11b132d042619284d6820f075c26c40e3842e25ac071857b046223b2068c1890bf616b2051c11d04920022050c3a30aa902361ea8b5e811305ac5a640098fba002408f81d5011a1b844cb810904761d440e1825d0b4e1f7c14082690fb6070c12e85a90c1e11342d3857b0ba21cdc2d585810b5a15e456586790f861f341d8848f092216fc28182bd08ce065c044837b0f4d022611081c300e203441948107168e028c05080d7011206c215ecacf04821dca134c6e104d21f641a086e10f860dfc3d38071064609ae03d88c284d3070c11d825d0b4e2b2c13541098ea2070c08485ad0ace07ac1da8559090e1f6423182688213097415e84590211002608f800901190af612f82210fb50a0656587df0aa20ec43e1426d87621852135c7df16d21f0a134c4c3064e1f0a08fc11f0119099e122811c8477093c3ef41d5811a265c3b086e10372093427a85ad0af207543e180a501a21e9c3ed837b04421d1c3e641d58b5a15e41bf87c313d61e9a068c07101a1002637087b705de1d42002c005001106c60028562832f) (ReplayFast.packedGroup 6 0x1ed408581c903d61f041ca831f0ad1093e58284e4844b01a409687b502da1f5408586df02361e540e482ef0b3a1d3c2d681d30af21d7c47887c0841b09b43e0412d82361e5436f84e500de042c1a081c905f21f5c1278b250b4e2b2c09687d30a0e1f341bb825c825b0be43eb811b0f2a1b7c0e484e5041a042c1bc87cd09221e0c10e806f06820dfc03d8225048a1dc42e5812d0e9d0be608d87950dbe1394106821d021607240f5875f049a095c2d5858105f21f4c22c85110f060f843e642f983d609140eb85271646087e120822e841b046c08e416d82361172085c10b0e9e0914085874f0dbe046c3ca81c90e6a091c3ea839f0c3608fc3b8410b82361e5436f817103ba1f44272810b0b3a01ec2d6816d06fe1f4a0b6c6df02da0c9c3e0411b843e08343e984e502361cd45ba82370ee1083627286df041a08f43ea82390e9e118c23487d10f6a0d04037837f04bb01ec3e0832111850836106821f847a1f52106c4e502361cd410682390e9d083628d86de839f1394106821f0f0611643e94113839e1f541cf824f09ca1b7c08989e904ba0fa43a787b50b4e16a422f8341159615ec49c87c1010e094c049875f03a608fc0218b7c839f1f4417c81cf0dbd0be656487c0800f0be400387e082ef070c0bb86f0854f0a9c19a432b854e0ce213ec2a704f90a4e1538292800f10d400342b98572001a036c06d000d0c8e195800686430c8c003431d8642001a18cc31d000d0c361988006856f0adc00342b5856a001a159c2b3000d0ac61588006855f0abc00342ad855a001a155c2ab000d0aa6154800685770aec00342f9886e001a0dec431000d04a609481bc80030abc00041f9899a07e2174c5110a590b9e061841683e7009c0f94177836a05da0bac41f02e900de1fc803685ab0f3408840d9801e0362148ca33146e12ec51a427781160ddc1ba8286842f085c371407180e2001a134c9451126030c52840c1871a0304278888a84bf031441a40c789e6031c58a425181160d9c26c40e396d6038c4e788d6846b08cc42e41c38392070a10bc353076e123437f41df86321b920e1c1cd036a1fca0deca8b14fe12e451a41bb8856107c04540d181a2001a094c1bb025228ca0ddc4c1096e2a0a0b7c8970292284a0abc2e705d104a625a8a38813b027400341238522001a000c33309fa175c00083ec821b05ec3704105892a03741e340c7819a031c48240e3818602fc41740d18a92181c44d82b114d5028606280cb11ad01ce0398006811f0b9448082e31209022e16a8269000d006613b8007800e022c3d7808f00321cc430b80a081170d4404780190e620374086824701161d2a047c08f014308dc3b6408b81161b62047c0a106ca0e1400c87311386023a050c0a1011e1514004808f0b12177421f87a481430d941bc80190e62023c2c7861915ba1eb2047c23d0f5d001e003878e8033001c3c7811b06c9001e0b787b11692038c04784af13de028400c89ef000e02863d680e301a2023c05081bb0442097c2d487af020a08fc0944105811e1ebc0ab874a81c7095422e40d181421d6a047c0a10eb627bc0e180e30f56028405b834101a21eb4082824d04aa08843a386d90f4a1e8c1ba80a5011e25844ad8957061e048c297874a820b0c345a440e381a21eb407187310db202843ad87a1049a06e412487af07360be42b040e38db203443d687a1125e15ec2d48b9481a32d240e189ef000e070c41f87af020a27ba050c16f0f62077c4f781eb0f56071436c80a10f5e0bbc2cf87a10e6206f400385a90f5a183c11a85608143077c4f781eb0f5607141da8249048615642ab87310f461db424384210942024419387a101421eb407182170f4a034412f41df8e96157c0e189ef048e1b640f587ab039e08fc3d7839f0c361db20e1c16f0f6106f64f7851704be1df4110851882df070c1dc86ed049e05bc38a83b10a9e188c2b581bd04b9070e0b783b9049e1d2c3d185ed162505be1dc824f13de095436c874b0f462c4c1d885a7159605bc3be840504a21eb41bc80a282df1b644f785410f460ca43ad824f07620ee43a58b130b4e2b2c2a8838f080e11d40b787ab05de1e841a081c300de08742b4830f03be089444c88bb0b960664580841d002d077e10e89ef02de1eac1a083b90e96150412a87ad0a0a077c3b6822f0b96131a203c07b080d0e3e12787a30762150436c83b90e962c4c2d38acb0aa227bc0b787ab05de1e841a0831500f60e3a2a0c83f0f5d089611288a8890711ec0f143b99696157a1c2c37d0f5905be0b781cb15921c520efc1df0772093c110874704aa028c1ba87a486a3090c3b6424b8786265a10cc21904221fd2107c13d03ad04162a28019076a17c41bc845916aa1df4107824b0db21d6c0dc82570b561604082400788b21df4125837d000e0c3412287a506a21d2a003c007061b09243d740078a820de40d8837d08b21df4107824b076a03dc5aa87ab0db21e942f8800706820e5c3ad829d0f4602dc0dc80a504ae248448f88230b4e0c34241401988b21df412587af0f561e8400c86d886530ca4129416f93161e8a0abc60f08c6152c1c2824d02de055c2b0c2410ed904a6094855f848a1cc228cc4590f5913ae2608aba89d31dd4274881f09d6206a259cac30a3212cc2588a548abb03c43c0455587aa2e5a274c4e709d2)))) (q (q (ReplayFast.packedGroup 6 0x1b2201fc03f049607cc559403f82f20f1c30f8aa3051a28ac0938047029e01b4130815514b20c1401f8b8f06522634489829d070e0ef458d84d5081626e44b18195158607ec06b807f01a50a361468aa2878f05e445888c5051b0fe454c8af300160ca41464179878e22c40bc8329060a10b430f826082f3019c442824b041a22fc1988357119e0ef4421833b052a2c6c4338ac3119a07ec294831502f220221e3c2bb04962aca106c29f053a0f4410641e783ce214a1e1c2b3055e214a1dfcaab057622ea1dcc209045901a603484530576151a1dbc3cb045e078a1dac86310be0ad443243b389d214944c4431986420c6436d43b186520b7a0caca2b12c6065455c413987ca1b8a069c0d30b2604e21d4ca11029222521d2c92d16ad0b96172815b028a221218ec31d06421b8a1d0c3fd15c90e6e47d8b3a810302044cb41f183e2265a12ec25d132d0e56571899686030c044cb439187ae265a1c7c483132d09de13b899683f307e44cb42e985d2265a1c6c509132d0b26164899683d707ac4cb438591ba265a1b5c36b132d0dfe58c899686fb2c144cb437b95ce265a1bcc3b3132d0dde1bb899686eb0ed44cb433d867a265a1a6c3a5132d04ae1d08996806b0e641d580350255048626f8121069a2ac21b2c3bf132d0c1e4cb842507422104183813286a70c3c20880848297052c2b94351932e0e8420c846e86930d241a888c1056a23221a8c2b9056e2aba1a4ca9f11660aec54d434584be0e4a1a1c2d915210d0627d80f705b210344d5433993662a7c1b08a94866f0cdc4cb42898512265a0bdc17b081a26b219bc37700f50cd61bf899686670de44cb433186fa265a195c37b132d0ca61ba8996828f12d453440e588260c3c029808480ef01dc4ea814701c901de1d4816500ed051e0a3815f10f10c262f78b6f035d0be60c580f909b50b96439814f138d0ab61878311147200a449e42a58bca002c58342a191a22acc1588aac852728240a4888c836706cc12c425f80c22bc2112c25f10b503a60748b6713e902161128292810302140408ae684af095c36781c10dc5050e0ab814281bb1b6c06e846904721b3a06ec40301ba0f3a144c3c3011507c60f8836b01710a0638d85050e3909fe150808a84a32da424484c4849f23dc51980bf1279089e5a9801c82ef05dc10cc1cb0dc508461088a428287050c54e4215962e2bc4184421191220ab4524417d89ce05f20f9c2b711a1006600c8a9c838f0e5c0e341c9839222a454382b1057629f45998a8c83cf2154157885083c7079c0f182b7056a22820f3ca6d113e0ae453f41e391360aec53741c9915229cc15b8a86835726d415b89b283270a9457482028167066c0594189848606240f38479042a09fa0bcc4d5070e08220abc15705520ac445a415791760adc54b4151963613542ad40e18c222c82047c2e502ae023a06fc0df01c21caa0a1c8c3055a2a9a090c4bf09d5032e16382c513ed031e187831112a502861a18afb0686048202ac0cd097e07ca01ec411061e12e41274039807a00e41998120807b048401c837f045a00f402a8535150d00f601e81ab028500f601c80a113e60ca41bf822d0a6a00f44a740a1816e0be201ec535045a00f402ac0a100aa00e2050c0cd115100f6065803d0071015627c837f0a6900f6169803d0142241c02a80a702ba239a01ec2d3018a23e4018895116a605444994039835601ec01c81e300e2084417c803d02f2031c44f828911360ad415488a1032622720bcc179064608620bcc179007a078c01c81c91016044c3a0421980f6084403888c282f30904113403d807a05e42cd822682f308440f18071007201ec44f8323064213d201ec07b04220be40f18071007206ac1be822d018e227c18683230f720dd401e889b04a205e4154889c807b140c01e421187860d140f1c12106621bac0d5803900f60d0411f8227018e05b604b811c80730cdc0e4853509f201ec0d5807106f2028c195834105f20ef401c8483029a0844255844910fd00e603d84f9066e0cac1a082f90a6a086410581ab035a0a041df834100720e4416d816d0876110429984e1026505b61c8834104a20bec0f14039874205b401c42818a7213bc19a403983ea00e4140432b838614d427c8379014601c40e4807b03560cac235832102460f0c45b43378a6a13e41bc80a30432082c1be834900e2072403d814d04220cdc43e86f3089222aa10cc1c904310cd612884d90a060c9212fc25f10c50cce1a18331839207343cc432b839a2032194c1c9065d0be60d580bc84bb0f5c24b8558837f07340da81bf0fd9095e0e481cd037e1fba127c293161e0caa000c30f0001089658782a6822b04545b0420d80160a320e7cac1156e12d45624143822e050a079c00f170e03ca052c0f10aba02943ab416d81560c040c58ae2825b08f43e4411b80f6022a089c0731275042e09687b50dbe042c08987d70f82046c3ca84e503d61d7c12681cf0392095c2d685791399044e089848702361e5410e820c8227046c3ca86df02da1f5409687b5049e1f5c0e482ef0e9e01bc089810b1132074c3af83290f81044e12e822502da1f5409687b50736042c36f811b0f2a0724272807b049e25a43eb87d302262dfc1d182410e690976034811b0f2a121c10e825d041a1f5a12ec11b0f2a1b7c272821d025a) (q (ReplayFast.packedGroup 6 0x1b403d81ab06d606ac0f5824b031a088403683750a020754216814307f20974196809883ab092c03681fa83571f2c038c18d035601c43e184290f2607543e48b75046e1dba0eac18d00e21f0c214823d0f2501c60d58071031a0ca408584390c1a1f220dcc007070506ae3998071823e1b743c9818d0442149c21481b106ee01c403d821f1151063600c87c6831300643cd4127831a049a0b8ca171462053c44e412782e6049a09fc01907960cac08e8249003213ec2868a90814b20641ef851e80db006404780a5045e01b2050c1df04420cba036c0a500da07ac1ba80a106fa132c24d84c9061209e45748721027e022c1ff825c821f0c544a64103861e0c5c4a740a584820292067c91d129e14c418f855c814b0474047c237023e0cac01b832b023e01f400c823d00da0dac1d0850d1321021e1bb8ae880db0dd4036844304ba0cac0f5801906ee06c407b80870a6a08f41b58237078202dc11185b703be08c4492408786ea01b4221825d06ee03dc0f58019014212bc0478087045a269c4d282cb05a6268442e805507de009c171899904fa13340eb85b9135205c422a4087811e0dd4036844304ba0ddc07b81eb06560284131811f016e0b4c0528087021e033c08182370615043e0378224819f15fc2bd810b021e1b22052c06d06ea028416282cb0886097400c84af045600aa047c37706ea01b4221825d065607ac00c81b1011e021c0c4822d047a047c20680f1014a1e2c08587570e5a0e5c03781b5019d062604781b106ea01b4221825d065607ac00c8189035606c40f5837508860974207832b003202841318239023e08dc11e82f90bea153405280208357103407884450b6e00e40858757049a0d743a384ed0e5906260f580b6811f07ac05b81b106ea01b4221825d00320284047822d04c6103416983ea811f0dd4036844304ba10f400c80a1011e2ce4071840c811f024c047846080db07ac05081ab037202dc0ea806d01c60b34049808f0eba096c3d9402b9342237c4d289a300562472036c1d50142134c26d81b903560ddc0d88263092e0cac00c81e5031201b408e839104820d020f2c1d5014206e40d581e50db5075605084db0032087413181c784461e6a061c0bb017e030c41941b98142136c0f582630306075a0d5c0a109b6098c0f58019045e08fc0eb419583be12f4295810a831f075c02841798f7e122c3de41558dae1b9424586de81c300640708243073504b61dd87470f8e1d943f381b904b103fe100852081f7075418c80fb01fe00640aa87930f8e10e409641558dba1ecc191832b021503ee12a80fb023903fe39980fb81f61b741bb81f281f7047c3c980fb036210a43e340fb8dba1ecc19a832280cf08840e340198496006429e833506660cc4033828b01f62ac446182b9041a2a7207dc0ff041a03ea07fc2b7056a232a07dc8b505762a82033c019066a092c29e81548033092c19a807b003100de06f810a80330ccc19a8019153200dc0a14019803200dc07d833506660cc40bc808b03c6019c051833b035603f407f80f1032a0a7c26a82e916c204541a482070a7e09241ca810b0f020d7c206878d0f16138c16b83210a860e5c410818e82f30ccc29b8335006e046a00cc24b0031041628587d8803304140f38335066605e401b80fb0662135403382070a62028c206810b06460062145c3330a6d079e19a833302f200dc0f38537049606aa0bcc335006e092c0bc814283e70c8c3d941d58632205c191871c82ab01ec0fd403782f200dc12581f3066a07ea01bc331165200dc0aa81d4850b09d417a41f386660cc419a820c83cf0ccc19a8a98832b259c42782b510a903ee1318179020a092c19a8331023e06540f380fb046e01f20f3c179032a0cd41998067035d06561998335153205e4082824b066a050c59481d482f30cd403d410586660cd430e83330496055419a810502850556199800f066a0cc45c0817880470b6c16e81330536008a07dc0fb02a905e612580dc820307cc0808a75057629da080c2b3056229fa07dc17912ce03ec08082b1134505e60aa81f312ce03f443282af10c105560f38155130a0ac44c3415583ce0f0c15d898281bb037419d8adf03f5037619d80dd02f20aa415a8aaa81bb0cec54e80dd156104161b980f6800f06541318329065601ec1258105050a022c1988155000d06ae1da81ab05720aec4d8400780e6001c4654195832a0a16194832b15320cac125810504d701ec0a141958656092c198807b020a036c1db414b844608743894105865601ec0828071050a232c195807b032a092c1b28105050a052c038833104d60c84186838a82970cac13184db0a060bf41f580b102960a2a142c19506ca092c11e832b066211441fc8b3104c60f6420c84d7051a0a1411c8484851b052c583426184c61362082c331032a098408f823d046e1b9436986c90dce088c1cf810484c30cac039419584960cc408e821f06b2047412280ab06ae0cac03d833103290846310839083f708441df81fb0562232a108cab1154e0acc46141fb855e0efa0f9c89f113a0abc45041c980f606560fa83cb039105e654e8a97055e2a820aacb1b09b1035e06b8210824f023c3a640dd85562a9a06bc0d705520adc44740d7911a0ac452040d3913212fc461406d85060dfa01fc03f04960a82023c6e701ba) (ReplayFast.packedGroup 6 0x1413381dc80630bac01e806b00a621ea00ec8a502d2056c0a78a8b13be05d450f40058a6a007400280390dc6072c383870d06561c3c38986e306ee028c1d680f10425001619e800100460b844458a31146601240188005147100c619e8a33004628c4000888b05c20ddc01882cb007628bc1f383fb0a46009c13e8077147a16d415684150b7610ba018c88b009228cc0ae81af146a2c7c156829109f9007629a833d0002008c0bb888b146228cc00e8a3911d215bc30081ae803b01241708005861e10440378084800708740e34001866e00040d8800516da01ec0018051000e0b341b28275003a1c840188263071e08a41c083988063014400e872113e601b400c812b023a092431084ad07a200c41c78381035a17bc09b820b00660652018c1d70996025c1bf401d83c6278c083400380a22e440124001963a0cdc03d800500a2008c09582e10032001c1668b6d13e6128c13a83650006007401886e3027206fc4a2891b000204144748211017100c60958133028e23a405c862107220b2200ec003000a0cdc03d8b1d059a0d9400c80510062007409588e901720b240f78ac7072100c60028337163a001c03d82cd06ca000c5b6827513e60144011812b0dc604e40fe82e10062129c1b580b8806300c40008944806306d43b1401d828e07340db86d08007001419b807b163a0b341b28b6d094627cc003801900a2008c0ed81d904ca047c054824715fe000c004803101260e340f881ef09ee07d400e80d500be00d40e780330096129201ac13900960eca018c1d9015200c4113403383be14141aa4001928e24fc4a18001128100b600c81b8804b006421e844301d900362fe814511de24d418a8a22800b01ec1bb8117001a2db4251803300f60144170801905a60b3401a802d00b22d4c0cd80a7167a2d14012837d000604941b78081093e143c0b0897d120a2694536807f000a16d45ab408186fa008c170819700be012c05f808102c208140bd408186722d5c2dc85d9054e0c4418a8aa88097012c0b0891701fa248a025c95512962474025894c80bf017c0b088df12060d84485405f922a23841b0890e805b00d400681d100a201ec1698033005a144c00e405b86c211cc188895480af268c1198a7a806b01ec019811d048204fa019c00d04ca069a016c11f0be9003602f807b005a01ec0068109006608e409984470dc500ce03d802300a22c741bb8b6d001a128c084800700ae00d45228a4b14a2267411b8b6f0066000c08f8977005e0fcc0fb830b01fa14941b08a35069629745968a0e806b0694006823d00a2003458e807b0032001c1bb805716da09d4095811f00b60dd41b582ed0726100404182370006058401a8b2d049e153202dc0e915c1015e0288056801b01440068057869e024a027ca0b061e284a006cb1d006a0144003801900b22cf400680db045e0f2c0d288fd0e2e11dc23f847d04ae28ec12782d8801b2d4c006804e80a30cf403d403b864a0bb41a8402d81022b32011c023057e008c01d805100ae00b402d842b067a006416380cb028208bc5a8808880b7008c01d837f00a2015c016833d05a2021c16380cb0282060202bc41d05820dec1bf82db04760132028c023058a008c15f8023007600b41bf8271058e005a01dc05b007601440bf81d70046060c00c8135005a001c1bb8ae913ee08b4117833d003201b415f83770486015c4f3832515d22d940d4405795d213dc47d855515d6015c104417f8046014409a803b005a0ddc574817e8307008c19e802d007604d402882c703ba0ddc5748088830307740bfc6eb0ad9014602d8023026a0144016833d06ee2ba44fb814184ca0222028c33d00da098413184230212014209ac2c5004504ce0e681c10d9d03b6095813308ce112a075c119170d00ee01182c500b600ec0168023067a04ac00c800706ee2ba40758ac701da091c4f184230266102411f84fa81db060c04440eb830a11ec044c0eb03c900b6016803b857e008a016c02302fe022407683d1052e0a6401d842b084e108c19e8019058e00b40f685ca816b090c28a402d83160dec16e833d015200b4240852f06d619fc00480b510720fac1aa813903be085c2828abc80770dfc01d81ed026903b6011833d028205fc0448133080203b41bf4141825605020bfc33d0256107416083fb0266050616d8ac703160e5208ac235114d022601182c706ee2ba404440a9830205fc1bf402380460454054861f02820222054c1c304ca02a20f1c24b04c1070e08a80230386187c0a081a700320a5419d82070a6a092c0f141a78032067e06d822e822b008c30f807b002d01961bc806506e20d140d340a980f6008c30f83aa8047107405483fb0496008a054c019089d008e0e18af30016005454c827b0c3e02a40cf83010126006401183f704c60ca414a811507720722054c0a90c3e04420e1c1e703860b0c0f9c61f002d070e003830482ef070c0bb41e780322cca075c0eb0ada220c26082ce83cb0d8c371415d82ba2e244ea815f02c2224a0aec15d10de27540b489da82bb0794450815d111507960ad8b70831b2c5c11c8b86828f295c0a38a5e8133106c22581f906fa1552047c23f04ad01c603887cb000e0264131818d0a4e092c047837d06d60e0c00882950357140c13540998f2606ac036809903ab0a541b540998356))) (q (q (ReplayFast.packedGroup 6 0xc140f9402385760ae454e8017060a058c4fc401786520a72006c021085a07ec1e8800d05720aec54e804100d1003621681fb08560f6c46182b5116a003457a8016804301cc46188cb004210740138028804301cc46588c3004a00bc45d8a9900e6232c01288c3005e22ec58080731196006422880210992234c4618023108d008603988cb004a230c00c8451005e22ec01088b5007e0b8c1b6803107ba03ea018c367099a02f436d402f851e00a601683b102ad009600c8073004a232a013c3db0001009600083d5089d008e18a807080430b7c19482a4803b092c08d400b82e61b3a002c19f02b900060008023000a0a24125800b04c6000400283a7001608e4055400b823a002c12280aa8017000400c80050016003400e83a68017001400c80010042002c0cf89f68017001401284d9004a0084002800a804b00341418005064a210418384db02da075a010c2670155002e00c800109a6002c11680ac801b0014000802303f5002e131847b041e0a8a004c535045a0402002c00700320004011800b000a092c0388025004e098c0048b81166202c420f8419004227ec18a800d0051009e0028025000e0384125800b00320024594819f039100260028025004600041258142800b0064228833d05ee002400e8005045a002c00080310066027c0138035005e07fc0dd804d096500be00c801d067a000401182e113f600f401d817708be00ba019c01908a20024002822d0066011201dc04313aa0ea42588028806707fc1b540318a020dac00c845106ee0024051801d000a0cf400580010046009c01889f913f6056c031899b06c22922018c027006a006422883770012028c002822f00de0a040478019013e1144004801d067a0bdc0058001004627540a4804f0376013453484b114c9009e00c845100120014117801d0002023c44c4009846e08e400c8451000e123c11e8009067a0bdc0058001023e01f416a81bb009a00cc0c680bd000e006437182d9061604cc4bc4009803211441bb80010012106c04c82370a3e07441be8265016500261328009040a006411e8027009a08e428a4027803211441bb811f006608e407940098032001c11b848f08a20ddc000823d06d6001c00c80f7001201bc01340098012043416c840d1379009e07b801900120ebc08a400b80320fec01d82f708a2112c0058b8d01520074019823d0a29002e01d802707f6006401d84510c0205d417b803103160124240833d06ee0064000800b009600f40bb404b8012001c08f867f016e0fac3718237036e0c2c37786fd068e1bda024c3fb003200ec0ba80310262002c11b82568077001c00080230496009418281428063001c22f8031171a00cc1258025170900ce00c82bc8063117c01383fb0032092c0c8802584960b2c012402780320bdc228817506fe011411b8b728017012c01a804b0032000401182e1095e014c018800b149a284401f8a5900920cf417b83fb0c02294c0498a4714c2061c013835314c60fc41a540318032000401182e1007606bc228833d05d601bc035803102a6282c1a98a128017100400c80010046002c09880ab00a202d4026400b88020064005809508a20fd41bb837d0a5e19fc03786e1016e085c4a3803314cd002e000802300160142029c001085a0eaa025c007000222540c5804b060a0b2c1d5404b8046000444780510096092c01280d680a3022c19e809c809721e4029801905c21144025833d112e22445bc8352805f12bc18d808b0096006422889d500520a4c1f98b57005e16d42dd83a9009a102c028888f10f20d2c07240518292282c027842e8097006404a8601112a28441fd8b08808b000400e8005045e07b40884043897e0b9201ec33d003a0004002822f047e008c045803d012603e4088403d8002007419e8023011602540d1402982de275200ec00516a208ba005c23f0085001600281dd007a0cac11f82450796091c037854c800b00f4002833d0002008c170800b003a00a40d1813d008a2b6c0ba804d0506274402889d502be01ac03f4029867a000401182e1008a00ec014809502ea0b2c4e8804b00a3056c0b289f900aa275a025c9d51076057c5198a31145e0e94173401d867a000401a81cd003a00ec01480c102be05ac4ea817504d1007601a81cd0002008c0d1813d003a011604580af02b900760ba804d13a227540af8b5d1465002e01e806f00020cf400582eb00a200f401182e1003a00c40258153009d00c60b8804900fd00760b2817100620072005c0510002008c195833d05c2017c56d8afd09520054005804500ee0f2c060817700ff28c45198353147101de5a1824101cd017e028803d0002008c19e82e10116057402f8177078a012401a812909fe05ac1ce80c906a6296a02fc16d01550146000802306560cf401d88e9070a0ddc2f38601060e0054142808a807b0004011833d007a0f2c29d804b00a22d4401d842500be23a459586010241017e01e83cb067a0004011804b00a22d4401d84250a76017c1b5809f15de048202fc03d07960cf40008023009601441bb8b510076109429d836f094209bc04a817501a62742028c53b07962d44028805f05d60e74448817515a9017e18784b9111d014644b815902ce053443a88c702ea221a025c21d0446203a01ec001115100ee0d7835b00ed00d603786e2800b) (ReplayFast.packedGroup 6 0x6c41bb81bc80070004085845d08da000c004873d0e5e003c002844c80130914000810b08ba11b412087290e7a1cbc033800e800b16441f14003844600060048255023a0924122800b003200143f287c70eaa118c006824b1566000c0004005803a00643dd8005048e1f92002c01900160014122873a803b006400580090f761d54048801d0e7609243f2400380060232002c5a1000900761778004803701bc002401580061f8a009c0030f3100460018774801f000c39c400d864e0012005c01900061f82004c003001200643f040098012047c0c44009823a001400c873b04721d542cf823d0fc90016004800b0006003436d86e3000a000c10c4005800a13745a4400d8dba002412a800b08ba003c367800d00061b8c37380670215003e12380090dba1b9c006810b03d208fc369400d8006002c00780190dc60ca400686e0801f00643728003001e1b8c0de80090dba1ba418e81cb04a1003e00c800906ee1b8400786cf065609543748155048e1b9a007c0030dc60714372896f0dd1002600486d6801b000c1b2832b037a11440a88123063a00741788aa48013006437280090656047c08586c90872133a004c24b00061b8c0de8009063a1b72004c01900122ac2005c0190dc900260018450800b182c2ea40038032000c11b8007023e00dc0018237000a001c11e84fb023e01f4286800304c6092c4bc8989018a033448c811710ad00160038003047a047c2a94003823a0904038800500060c6403d824b003208bc1e58073113d000e00c821f0012000c1bb819315d20802001c0090032000c0f58b6306ee00a405140098032087c001824b002600641bb8011001a001400a8241048a0f2c124820500ba003c00f80f500ea04bc24c801b0016030424283ff001100561208019000607ac1bb824b002609242aa8005048a0f2c09880a509b6046416581268017092c5b6801b07d6002a009c01906ee0044006800303d6092c0e98013048208bc1e58021099a066c101855501fe04c4007807513ed004e00c83770022000c0cc805d00450046051800500e2000c0f5824b045a14d407b852102f6015c00881170051004602d80cf06222692006c00700220014001800d03a62d6c1bb80a3003201c40f5824b095e004c08b8015045a14d4290805700b60b34015401580b2008a009c37700320924051800500e2000c0f5824b004e042c0378025063e230a008c005000600340e98b5b002a0ddc051801900ba128c0038249002200b2006c00300320ddc018813b000a004c017849904e6092c1e481eb006600341044033800600641bb8031027601740d040318146000c0f5822d0a6a03dc290817b007228f41198998805f000c12583c913a604ec0d1400d86ca003200fc05d034900361a68555003d00160028337000a0ddc001802f003200141bc834d0496003400b806506d2050c17d8b31093a135a006c24b001900b600181eb004d00160178071049600b40188005022e2d8c19f4005805e00cc00c80048067091412582410b9500c612286ea805b0914375824b005e00b416582c5163a01c444c833f00620174264809305fe25ea018ca5714d20c3c527402f823200c41248241005d00461258011018602ec0648846805f001c00c824b045e0f2c019802f01c500ce00c84fb068500c6018819d016209141a6824b000e00cc01a8b81042a03ac04940358496134a019c031033a092c2698031059604641bf40318006066405884d10bbe0d9408b824b00620ddc006c0dd001900c6125801908ee11c408b834d005a0174018808b05e600044fb83db003e0ee2018c25f00c20afc58b8302805f04fc03d40118186236a004c24b0db6052c23240038022002400186e90032052c01a4003802200640048003005e1e7c0088019000600bc008811d0492006400487e9025a001c3eb402f805e004408e80330492006400480b700e200c400081e10b7a1d62018c03104da124c3b34031825a001c085402f805e004400c800900e20d54189831500620cbc0508614806301c40088009003200c41aa403380e200cc01780190022000c01a831f0f222e2c2d38acb04a61d7201ac0110dae0044038874904b21b42019c02f001201c43df831f0dd100be01780190012004405b824b12c20ddc1aa81df01461d244b784c28063000c36b81b30da100be038824b00f600bc18c8073118500be000802d066600bc004801104960f541ed844f13b2063a017c00903c20004016801900f600240088af7049600bc25683d308b6113c1258329050e09fa017c3d10832108c13b400980da02dc0088019005a14740ea8535045a01b403d824b00120084068849b166100461258263005e01b41be836b052a00b40d58010805f00c40178263016e092c1bb807b017900c6017823d023e00641948071008e0ddc3648033006200d43734031816e077c0184035873e0ddc194801701de115c21c82370e0100ce39187270446044a018c07b0df60004039849303c22112017c11f016e0064003802d047a00bc131824b017a01e416985f5071e026a017c2370aa500a611685350a4203dc08a806f02f5009e08586e70dd21b5c24586e4804b1eec0bc8790804709041178200804301c40108a7502062a0a010c0c7021e29e200bc07b04960036010842d03f6003401188c3056a22d421681fb002e)) (q (ReplayFast.packedGroup 2 0xca403e4005823e000a000c07b065600040858003001208f408f8005163a002c1d1800108662afa005c2370005002603d832b000608dc00c823d09f50016000800f08720052001c0070002117400183a302160014004801503d20042004c38900010016000845d0006042c3ce876b00260e5c4e5821b02fa) (ReplayFast.packedGroup 1 0x7000608dc08580090036001400088588013000c08f80de800b002c002807d0656002c002800901b2005a004c00b000a)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok15834 : (runProg 6 (evenMask 217) (s15834,get4 s15834 0) p15834).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H1_R1_H3_R1_H1_R1_H1_R1_H4_R1.H3 := by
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
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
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
  have Z88 := (m.sepC 2 (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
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
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z303 := (m.upC 6 0 [7, 4, 22] (by decide))
  have Z304 := (m.upC 6 0 [7, 4, 38] (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z325 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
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
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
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
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1207 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1213 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1217 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1220 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1423 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1427 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1429 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1433 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1443 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1465 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
  have Z1483 := (m.lowC 28 0 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [29, 30] (by decide))
  have Z1485 := (m.upC 28 1 [29, 24] (by decide))
  have Z1486 := (m.upC 28 1 [29, 20] (by decide))
  have Z1487 := (m.upC 28 1 [29, 12] (by decide))
  have Z1488 := (m.upC 28 1 [29, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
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
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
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
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2037 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2208 := (m.upC 42 0 [46, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2313 := (m.upC 44 1 [45, 46] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2318 := (m.upC 44 1 [46, 40] (by decide))
  have Z2319 := (m.upC 44 1 [46, 36] (by decide))
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2384 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
  have Z2494 := (m.upC 48 0 [49, 16] (by decide))
  have Z2500 := (m.upC 48 0 [52, 32] (by decide))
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
  have Z2528 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2530 := (m.upC 49 0 [48, 57, 33] (by decide))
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
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2587 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2589 := (m.upC 50 0 [48, 58, 34] (by decide))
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
  have Z2643 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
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
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2752 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2804 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2850 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2856 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2859 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3030 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3043 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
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
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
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
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3979 := (m.poolC true [7, 13] [32] 0 0 (by decide))
  have Z3982 := (m.poolC true [7, 14] [16] 1 0 (by decide))
  have Z3983 := (m.poolC true [7, 14] [32] 0 0 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3991 := (m.poolC true [7, 21] [32] 0 0 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z3999 := (m.poolC true [7, 25] [32] 0 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4011 := (m.poolC true [7, 35] [32] 0 0 (by decide))
  have Z4023 := (m.poolC true [7, 41] [32] 0 0 (by decide))
  have Z4034 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4039 := (m.poolC true [7, 59] [32] 0 0 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4043 := (m.poolC true [7, 61] [32] 0 0 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4131 := (m.poolC true [13, 21] [32] 0 0 (by decide))
  have Z4135 := (m.poolC true [13, 22] [32] 0 0 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4151 := (m.poolC true [13, 35] [32] 0 0 (by decide))
  have Z4159 := (m.poolC true [13, 38] [32] 0 0 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4163 := (m.poolC true [13, 41] [32] 0 0 (by decide))
  have Z4175 := (m.poolC true [13, 55] [32] 0 0 (by decide))
  have Z4179 := (m.poolC true [13, 59] [32] 0 0 (by decide))
  have Z4183 := (m.poolC true [13, 61] [32] 0 0 (by decide))
  have Z4187 := (m.poolC true [13, 62] [32] 0 0 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4199 := (m.poolC true [14, 22] [32] 0 0 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4203 := (m.poolC true [14, 25] [32] 0 0 (by decide))
  have Z4207 := (m.poolC true [14, 26] [32] 0 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4215 := (m.poolC true [14, 35] [32] 0 0 (by decide))
  have Z4219 := (m.poolC true [14, 37] [32] 0 0 (by decide))
  have Z4222 := (m.poolC true [14, 38] [16] 1 0 (by decide))
  have Z4223 := (m.poolC true [14, 38] [32] 0 0 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4229 := (m.poolC true [14, 42] [16] 0 0 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4235 := (m.poolC true [14, 47] [32] 0 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4239 := (m.poolC true [14, 55] [32] 0 0 (by decide))
  have Z4242 := (m.poolC true [14, 59] [16] 1 0 (by decide))
  have Z4243 := (m.poolC true [14, 59] [32] 0 0 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4251 := (m.poolC true [14, 62] [32] 0 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4338 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4358 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4411 := (m.poolC true [22, 59] [32] 0 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4503 := (m.poolC true [26, 59] [32] 0 0 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4538 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4542 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4559 := (m.poolC true [35, 38] [32] 0 0 (by decide))
  have Z4563 := (m.poolC true [35, 41] [32] 0 0 (by decide))
  have Z4579 := (m.poolC true [35, 59] [32] 0 0 (by decide))
  have Z4583 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4615 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4643 := (m.poolC true [38, 61] [32] 0 0 (by decide))
  have Z4659 := (m.poolC true [41, 55] [32] 0 0 (by decide))
  have Z4663 := (m.poolC true [41, 59] [32] 0 0 (by decide))
  have Z4667 := (m.poolC true [41, 61] [32] 0 0 (by decide))
  have Z4671 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4711 := (m.poolC true [55, 59] [32] 0 0 (by decide))
  have Z4715 := (m.poolC true [55, 61] [32] 0 0 (by decide))
  have Z4727 := (m.poolC true [59, 62] [32] 0 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [32] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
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
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 62] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5997 := (m.poolC false [3, 39] [12] 0 0 (by decide))
  have Z6105 := (m.poolC false [6, 10] [12] 0 0 (by decide))
  have Z6565 := (m.poolC false [33, 63] [12] 0 0 (by decide))
  have Z6567 := (m.poolC false [33, 63] [60] 0 0 (by decide))
  have Z6625 := (m.poolC false [39, 63] [12] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 10] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 27] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 10, 53] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 63] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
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
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 58] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 27] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 27, 58] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 51, 58] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 57] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 10, 51] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 10, 57] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 18, 23] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 18, 27] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 18, 54] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 27, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 27, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 27, 54] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 27, 58] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 39, 58] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [10, 27, 53] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [10, 27, 57] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 27, 58] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [10, 51, 53] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [10, 57, 58] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 58] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 58] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 51, 58] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 54, 58] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 34, 58] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [27, 39, 58] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 58] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 51, 58] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 51, 58] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [39, 54, 58] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [39, 58, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [51, 54, 58] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [51, 58, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [53, 58, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [54, 58, 63] [] 0 0 (by decide))
  intro h12 h15 h20 h64 h72 h76 h79 h80 h84 h94 h103 h108 h128
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u16 := (R u80 Z777 80)
  have u29 := Z1466
  have u93 := Z1467
  have u95 := (R u94 (R u93 Z1484 93) 94)
  have u89 := (R u94 (R u93 Z1485 93) 94)
  have u85 := (R u94 (R u93 Z1486 93) 94)
  have u77 := (R u94 (R u93 Z1487 93) 94)
  have u125 := (R u94 (R u93 Z1488 93) 94)
  have u30 := (R u94 Z1500 94)
  have u44 := (R u108 Z2242 108)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have good : Claims4 f s15834 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R Z5655 u103 103),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R (R Z1407 u89 89) u95 95),(R (R Z7556 u64 64) u128 128),(R (R Z1407 u89 89) u95 95),(R (R Z1407 u89 89) u95 95)⟩,(R u113 Z2555 113),Z3860⟩,⟨⟨(R u65 Z221 65),Z6810,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1749,Z7707,Z1749,Z1749⟩,Z2780,(R (R Z4239 u15 15) u79 79)⟩,⟨⟨(R u12 Z579 12),Z6982,(R u12 Z579 12),(R u12 Z579 12)⟩,Z1971,Z2999,(R Z4831 u72 72)⟩,⟨⟨Z1134,(R (R Z7247 u64 64) u128 128),Z1134,Z1134⟩,(R u108 (R Z2291 u76 76) 108),Z3434,(R (R (R Z5250 u15 15) u79 79) u103 103)⟩⟩,⟨⟨⟨(R u65 Z31 65),Z5997,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u12 Z1432 12),(R (R Z7587 u64 64) u128 128),(R u12 Z1432 12),(R u12 Z1432 12)⟩,(R u113 Z2612 113),Z3885⟩,⟨⟨Z304,Z6833,Z304,Z304⟩,⟨(R Z1814 u103 103),(R (R Z7758 u64 64) u128 128),(R Z1814 u103 103),(R Z1814 u103 103)⟩,Z2828,Z4503⟩,⟨⟨(R u80 (R (R (R Z828 u72 72) u76 76) u79 79) 80),Z7060,(R u80 (R (R (R Z828 u72 72) u76 76) u79 79) 80),(R u80 (R (R (R Z828 u72 72) u76 76) u79 79) 80)⟩,Z2036,Z3048,(R Z4887 u72 72)⟩,⟨⟨(R (R Z1195 u85 85) u95 95),Z7343,(R (R Z1195 u85 85) u95 95),(R (R Z1195 u85 85) u95 95)⟩,(R u109 Z2357 109),Z3566,(R (R Z5268 u15 15) u79 79)⟩⟩,⟨⟨⟨(R u65 Z70 65),Z6742,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u94 (R u93 Z1532 93) 94),Z7643,(R u94 (R u93 Z1532 93) 94),(R u94 (R u93 Z1532 93) 94)⟩,Z2665,(R Z4042 u72 72)⟩,⟨⟨Z359,Z6861,Z359,Z359⟩,⟨Z1847,(R (R Z7842 u64 64) u128 128),Z1847,Z1847⟩,Z2859,Z4711⟩,⟨⟨(R Z985 u84 84),Z7109,(R Z985 u84 84),(R Z985 u84 84)⟩,Z2070,(R u45 (R u29 Z3115 29) 45),Z5139⟩,⟨⟨(R u20 Z1214 20),Z7490,(R u20 Z1214 20),(R u20 Z1214 20)⟩,(R u108 (R u80 Z2474 80) 108),Z3651,(R (R (R Z5285 u15 15) u79 79) u103 103)⟩⟩,⟨⟨⟨(R u65 Z127 65),Z6770,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u94 (R u80 Z1644 80) 94),Z7678,(R u94 (R u80 Z1644 80) 94),(R u94 (R u80 Z1644 80) 94)⟩,Z2748,(R (R Z4198 u15 15) u79 79)⟩,⟨⟨(R u12 Z475 12),Z6926,(R u12 Z475 12),(R u12 Z475 12)⟩,Z1924,(R (R Z2942 u89 89) u125 125),(R (R (R Z4778 u15 15) u72 72) u79 79)⟩,⟨⟨(R u20 Z1004 20),(R (R Z7151 u64 64) u128 128),(R u20 Z1004 20),(R u20 Z1004 20)⟩,Z2209,Z3320,(R (R Z5229 u15 15) u79 79)⟩,⟨⟨Z1316,(R (R Z7521 u64 64) u128 128),Z1316,Z1316⟩,(R u113 Z2517 113),Z3722,(R (R Z5307 u15 15) u79 79)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z5684 u103 103),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R (R Z1412 u89 89) u95 95),Z7568,(R (R Z1412 u89 89) u95 95),(R (R Z1412 u89 89) u95 95)⟩,Z2574,Z3866⟩,⟨⟨Z259,(R (R Z6817 u64 64) u128 128),Z259,Z259⟩,⟨Z1760,Z7718,Z1760,Z1760⟩,Z2795,(R (R Z4250 u15 15) u79 79)⟩,⟨⟨(R u45 (R u29 Z628 29) 45),Z6987,(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,Z1975,Z3009,(R Z4846 u72 72)⟩,⟨⟨(R u94 Z1139 94),Z7269,(R u94 Z1139 94),(R u94 Z1139 94)⟩,(R u109 Z2313 109),Z3454,(R (R Z5255 u15 15) u79 79)⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R Z6625 u64 64) u128 128),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R Z1462 u76 76),(R (R Z7611 u64 64) u128 128),(R Z1462 u76 76),(R Z1462 u76 76)⟩,(R u113 Z2616 113),(R (R (R Z3982 u15 15) u72 72) u79 79)⟩,⟨⟨(R Z321 u15 15),(R (R Z6838 u64 64) u128 128),(R Z321 u15 15),(R Z321 u15 15)⟩,⟨Z1819,Z7783,Z1819,Z1819⟩,(R Z2837 u103 103),Z4542⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z7083,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,Z2042,Z3054,(R (R Z5058 u15 15) u79 79)⟩,⟨⟨(R (R Z1200 u85 85) u95 95),Z7349,(R (R Z1200 u85 85) u95 95),(R (R Z1200 u85 85) u95 95)⟩,(R u109 Z2363 109),Z3615,(R (R Z5272 u15 15) u79 79)⟩⟩,⟨⟨⟨(R u1 Z92 1),Z6750,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R u94 (R u93 Z1536 93) 94),Z7652,(R u94 (R u93 Z1536 93) 94),(R u94 (R u93 Z1536 93) 94)⟩,Z2675,Z4131⟩,⟨⟨Z366,Z6872,Z366,Z366⟩,Z1854,Z2867,(R (R (R Z4751 u15 15) u72 72) u79 79)⟩,⟨⟨(R u20 Z992 20),(R (R Z7117 u64 64) u128 128),(R u20 Z992 20),(R u20 Z992 20)⟩,Z2133,(R (R Z3181 u30 30) u64 64),(R (R Z5211 u15 15) u79 79)⟩,⟨⟨(R u20 Z1218 20),(R (R Z7500 u64 64) u128 128),(R u20 Z1218 20),(R u20 Z1218 20)⟩,(R u49 Z2493 49),Z3656,(R (R (R Z5290 u15 15) u79 79) u103 103)⟩⟩,⟨⟨⟨Z141,(R (R Z6778 u64 64) u128 128),Z141,Z141⟩,⟨(R u49 (R u1 Z1675 1) 49),(R (R Z7684 u64 64) u128 128),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,Z2754,(R (R Z4207 u15 15) u79 79)⟩,⟨⟨(R Z508 u76 76),Z6949,(R Z508 u76 76),(R Z508 u76 76)⟩,Z1943,Z2962,(R (R (R Z4783 u15 15) u72 72) u79 79)⟩,⟨⟨(R u20 Z1008 20),(R (R Z7187 u64 64) u128 128),(R u20 Z1008 20),(R u20 Z1008 20)⟩,(R u108 Z2219 108),Z3337,(R (R Z5234 u15 15) u79 79)⟩,⟨⟨Z1327,Z7527,Z1327,Z1327⟩,(R u49 Z2523 49),Z3759,(R (R Z5312 u15 15) u79 79)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z5747,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u20 (R u12 Z1421 12) 20),Z7573,(R u20 (R u12 Z1421 12) 20),(R u20 (R u12 Z1421 12) 20)⟩,(R u49 Z2587 49),Z3875⟩,⟨⟨Z267,Z6821,Z267,Z267⟩,⟨Z1770,(R (R Z7731 u64 64) u128 128),Z1770,Z1770⟩,Z2804,(R Z4338 u103 103)⟩,⟨⟨(R (R Z694 u16 16) u30 30),(R (R Z7015 u64 64) u128 128),(R (R Z694 u16 16) u30 30),(R (R Z694 u16 16) u30 30)⟩,Z1984,Z3031,(R Z4855 u72 72)⟩,⟨⟨Z1154,(R (R Z7291 u64 64) u128 128),Z1154,Z1154⟩,(R u109 Z2322 109),Z3498,(R (R Z5259 u15 15) u79 79)⟩⟩,⟨⟨⟨(R u65 Z62 65),Z6723,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u29 Z1473 29),Z7634,(R u29 Z1473 29),(R u29 Z1473 29)⟩,Z2645,(R Z3994 u72 72)⟩,⟨⟨(R (R Z347 u72 72) u79 79),Z6843,(R (R Z347 u72 72) u79 79),(R (R Z347 u72 72) u79 79)⟩,⟨Z1825,(R (R Z7807 u64 64) u128 128),Z1825,Z1825⟩,Z2843,Z4579⟩,⟨⟨(R Z931 u84 84),Z7095,(R Z931 u84 84),(R Z931 u84 84)⟩,Z2049,Z3080,(R (R Z5063 u15 15) u79 79)⟩,⟨⟨Z1204,Z7354,Z1204,Z1204⟩,(R u45 Z2396 45),Z3619,(R (R Z5276 u15 15) u79 79)⟩⟩,⟨⟨⟨(R u1 Z103 1),Z6755,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨(R u29 Z1566 29),Z7661,(R u29 Z1566 29),(R u29 Z1566 29)⟩,(R Z2679 u84 84),Z4151⟩,⟨⟨(R Z378 u16 16),(R (R Z6877 u64 64) u128 128),(R Z378 u16 16),(R Z378 u16 16)⟩,(R u108 Z1861 108),Z2879,(R (R (R Z4770 u15 15) u72 72) u79 79)⟩,⟨⟨(R u20 Z996 20),Z7122,(R u20 Z996 20),(R u20 Z996 20)⟩,(R Z2159 u44 44),(R Z3235 u64 64),(R (R Z5216 u15 15) u79 79)⟩,⟨⟨Z1229,Z7507,Z1229,Z1229⟩,(R u113 Z2506 113),Z3677,(R (R Z5294 u15 15) u79 79)⟩⟩,⟨⟨⟨(R u12 Z159 12),Z6800,(R u12 Z159 12),(R u12 Z159 12)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z7692,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,Z2763,(R (R Z4219 u15 15) u79 79)⟩,⟨⟨(R u12 Z522 12),Z6955,(R u12 Z522 12),(R u12 Z522 12)⟩,Z1951,Z2978,(R Z4815 u72 72)⟩,⟨⟨Z1095,Z7209,Z1095,Z1095⟩,Z2230,Z3382,(R (R Z5240 u15 15) u79 79)⟩,⟨⟨Z1347,Z7534,Z1347,Z1347⟩,(R u49 Z2530 49),Z3793,(R Z5524 u103 103)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z5832 u103 103),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u20 (R u12 Z1427 12) 20),Z7580,(R u20 (R u12 Z1427 12) 20),(R u20 (R u12 Z1427 12) 20)⟩,(R u113 Z2602 113),Z3879⟩,⟨⟨(R Z294 u72 72),(R (R Z6828 u64 64) u128 128),(R Z294 u72 72),(R Z294 u72 72)⟩,⟨Z1801,Z7742,Z1801,Z1801⟩,Z2817,Z4362⟩,⟨⟨(R u94 (R u80 Z711 80) 94),Z7050,(R u94 (R u80 Z711 80) 94),(R u94 (R u80 Z711 80) 94)⟩,Z1998,Z3042,(R (R Z4879 u72 72) u103 103)⟩,⟨⟨Z1180,Z7332,Z1180,Z1180⟩,(R u45 Z2336 45),Z3528,(R (R Z5264 u15 15) u79 79)⟩⟩,⟨⟨⟨(R u65 Z66 65),Z6735,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u94 (R u93 Z1528 93) 94),Z7639,(R u94 (R u93 Z1528 93) 94),(R u94 (R u93 Z1528 93) 94)⟩,Z2649,(R Z4011 u72 72)⟩,⟨⟨(R (R (R Z351 u72 72) u79 79) u103 103),Z6850,(R (R (R Z351 u72 72) u79 79) u103 103),(R (R (R Z351 u72 72) u79 79) u103 103)⟩,⟨Z1834,Z7833,Z1834,Z1834⟩,Z2850,Z4659⟩,⟨⟨Z962,Z7101,Z962,Z962⟩,Z2055,(R u108 Z3092 108),(R (R Z5069 u15 15) u79 79)⟩,⟨⟨Z1209,Z7383,Z1209,Z1209⟩,Z2435,Z3635,(R (R Z5281 u15 15) u79 79)⟩⟩,⟨⟨⟨(R u65 Z117 65),(R (R Z6763 u64 64) u128 128),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R (R Z1628 u30 30) u64 64),Z7673,(R (R Z1628 u30 30) u64 64),(R (R Z1628 u30 30) u64 64)⟩,(R u113 Z2713 113),Z4175⟩,⟨⟨(R u65 Z434 65),Z6893,(R u65 Z434 65),(R u65 Z434 65)⟩,(R u45 Z1873 45),(R Z2891 u128 128),(R (R (R Z4774 u15 15) u72 72) u79 79)⟩,⟨⟨(R u20 Z1000 20),Z7137,(R u20 Z1000 20),(R u20 Z1000 20)⟩,(R u108 Z2177 108),(R (R (R Z3261 u95 95) u125 125) u128 128),(R (R Z5224 u15 15) u79 79)⟩,⟨⟨(R (R Z1250 u72 72) u84 84),Z7513,(R (R Z1250 u72 72) u84 84),(R (R Z1250 u72 72) u84 84)⟩,(R u113 Z2511 113),Z3691,(R (R Z5299 u15 15) u79 79)⟩⟩,⟨⟨⟨(R (R Z191 u76 76) u84 84),Z6806,(R (R Z191 u76 76) u84 84),(R (R Z191 u76 76) u84 84)⟩,⟨Z1733,Z7701,Z1733,Z1733⟩,Z2774,(R (R Z4229 u15 15) u79 79)⟩,⟨⟨(R (R Z563 u76 76) u79 79),Z6974,(R (R Z563 u76 76) u79 79),(R (R Z563 u76 76) u79 79)⟩,Z1961,Z2994,(R Z4822 u72 72)⟩,⟨⟨Z1114,Z7235,Z1114,Z1114⟩,(R u108 Z2274 108),Z3395,(R (R Z5245 u15 15) u79 79)⟩,⟨⟨Z1368,(R (R Z7545 u64 64) u128 128),Z1368,Z1368⟩,(R u113 Z2551 113),Z3826,Z5612⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z5656,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R (R Z1408 u89 89) u95 95),(R (R Z7560 u64 64) u128 128),(R (R Z1408 u89 89) u95 95),(R (R Z1408 u89 89) u95 95)⟩,(R u113 Z2556 113),Z3861⟩,⟨⟨(R u65 Z227 65),Z6812,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1750,Z7708,Z1750,Z1750⟩,Z2782,(R (R Z4242 u15 15) u79 79)⟩,⟨⟨(R (R (R u12 Z588 12) u16 16) u44 44),Z6983,(R (R (R u12 Z588 12) u16 16) u44 44),(R (R (R u12 Z588 12) u16 16) u44 44)⟩,Z1972,Z3000,(R Z4835 u72 72)⟩,⟨⟨(R u94 Z1135 94),Z7257,(R u94 Z1135 94),(R u94 Z1135 94)⟩,(R u108 (R Z2292 u76 76) 108),Z3437,(R (R Z5251 u15 15) u79 79)⟩⟩,⟨⟨⟨(R u65 Z34 65),Z6105,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u20 (R u12 Z1433 12) 20),Z7601,(R u20 (R u12 Z1433 12) 20),(R u20 (R u12 Z1433 12) 20)⟩,(R u113 Z2613 113),Z3886⟩,⟨⟨Z307,Z6834,Z307,Z307⟩,⟨Z1815,(R (R Z7762 u64 64) u128 128),Z1815,Z1815⟩,Z2831,Z4518⟩,⟨⟨(R u80 (R (R Z829 u72 72) u76 76) 80),Z7062,(R u80 (R (R Z829 u72 72) u76 76) 80),(R u80 (R (R Z829 u72 72) u76 76) 80)⟩,Z2037,Z3049,(R Z4888 u72 72)⟩,⟨⟨(R (R Z1196 u85 85) u95 95),Z7344,(R (R Z1196 u85 85) u95 95),(R (R Z1196 u85 85) u95 95)⟩,(R u109 Z2358 109),Z3591,(R (R (R Z5269 u15 15) u79 79) u103 103)⟩⟩,⟨⟨⟨(R u65 Z71 65),Z6743,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u94 (R u93 Z1533 93) 94),Z7644,(R u94 (R u93 Z1533 93) 94),(R u94 (R u93 Z1533 93) 94)⟩,Z2666,(R Z4043 u72 72)⟩,⟨⟨Z360,(R (R Z6862 u64 64) u128 128),Z360,Z360⟩,⟨Z1848,(R (R Z7848 u64 64) u128 128),Z1848,Z1848⟩,(R Z2864 u64 64),Z4715⟩,⟨⟨(R Z986 u84 84),Z7110,(R Z986 u84 84),(R Z986 u84 84)⟩,Z2073,(R u45 (R u29 Z3121 29) 45),Z5172⟩,⟨⟨Z1215,Z7492,Z1215,Z1215⟩,(R u108 (R u80 Z2479 80) 108),Z3652,(R (R (R Z5286 u15 15) u79 79) u103 103)⟩⟩,⟨⟨⟨(R u65 Z128 65),Z6771,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R u94 (R u80 Z1646 80) 94),Z7679,(R u94 (R u80 Z1646 80) 94),(R u94 (R u80 Z1646 80) 94)⟩,Z2749,(R (R Z4199 u15 15) u79 79)⟩,⟨⟨Z478,Z6946,Z478,Z478⟩,Z1936,Z2946,(R (R (R Z4780 u15 15) u72 72) u79 79)⟩,⟨⟨(R u20 Z1005 20),Z7158,(R u20 Z1005 20),(R u20 Z1005 20)⟩,(R Z2210 u44 44),Z3327,(R (R Z5231 u15 15) u79 79)⟩,⟨⟨Z1321,Z7522,Z1321,Z1321⟩,(R u113 Z2519 113),Z3733,(R (R Z5308 u15 15) u79 79)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z5718,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1413,Z7569,Z1413,Z1413⟩,Z2575,Z3868⟩,⟨⟨Z261,Z6818,Z261,Z261⟩,⟨Z1761,Z7719,Z1761,Z1761⟩,Z2796,(R (R Z4251 u15 15) u79 79)⟩,⟨⟨Z671,Z6990,Z671,Z671⟩,Z1976,Z3018,(R Z4848 u72 72)⟩,⟨⟨Z1140,(R (R Z7271 u64 64) u128 128),Z1140,Z1140⟩,(R u109 Z2315 109),Z3455,(R (R Z5256 u15 15) u79 79)⟩⟩,⟨⟨⟨(R u1 Z42 1),Z6713,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R (R Z1463 u76 76) u84 84),Z7618,(R (R Z1463 u76 76) u84 84),(R (R Z1463 u76 76) u84 84)⟩,(R u113 Z2617 113),(R (R (R Z3983 u15 15) u72 72) u79 79)⟩,⟨⟨(R Z322 u15 15),Z6839,(R Z322 u15 15),(R Z322 u15 15)⟩,⟨Z1821,(R (R Z7786 u64 64) u128 128),Z1821,Z1821⟩,(R Z2838 u103 103),Z4546⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z7086,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,Z2043,(R (R Z3075 u44 44) u64 64),(R (R Z5060 u15 15) u79 79)⟩,⟨⟨Z1201,Z7350,Z1201,Z1201⟩,(R u45 Z2384 45),Z3616,(R (R Z5273 u15 15) u79 79)⟩⟩,⟨⟨⟨(R u1 Z99 1),Z6751,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨(R u29 Z1554 29),Z7654,(R u29 Z1554 29),(R u29 Z1554 29)⟩,(R Z2676 u84 84),Z4135⟩,⟨⟨Z369,(R (R Z6873 u64 64) u128 128),Z369,Z369⟩,(R u108 Z1858 108),Z2870,(R Z4755 u72 72)⟩,⟨⟨(R u20 Z993 20),Z7118,(R u20 Z993 20),(R u20 Z993 20)⟩,Z2136,(R (R Z3182 u30 30) u64 64),(R (R Z5212 u15 15) u79 79)⟩,⟨⟨(R u20 Z1219 20),Z7501,(R u20 Z1219 20),(R u20 Z1219 20)⟩,(R u49 Z2494 49),Z3658,(R (R (R Z5291 u15 15) u79 79) u103 103)⟩⟩,⟨⟨⟨(R u20 (R u12 Z149 12) 20),Z6793,(R u20 (R u12 Z149 12) 20),(R u20 (R u12 Z149 12) 20)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z7688,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,Z2755,(R (R Z4210 u15 15) u79 79)⟩,⟨⟨(R Z509 u76 76),Z6950,(R Z509 u76 76),(R Z509 u76 76)⟩,Z1945,Z2965,(R Z4802 u72 72)⟩,⟨⟨(R u20 Z1009 20),Z7204,(R u20 Z1009 20),(R u20 Z1009 20)⟩,(R u108 Z2220 108),Z3339,(R (R Z5236 u15 15) u79 79)⟩,⟨⟨(R Z1330 u30 30),Z7528,(R Z1330 u30 30),(R Z1330 u30 30)⟩,(R u49 Z2524 49),Z3761,Z5420⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z5764 u103 103),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u12 Z1423 12),Z7574,(R u12 Z1423 12),(R u12 Z1423 12)⟩,(R u49 Z2588 49),Z3876⟩,⟨⟨Z269,Z6823,Z269,Z269⟩,⟨Z1788,Z7733,Z1788,Z1788⟩,Z2807,Z4350⟩,⟨⟨(R (R Z695 u16 16) u30 30),Z7022,(R (R Z695 u16 16) u30 30),(R (R Z695 u16 16) u30 30)⟩,Z1986,Z3032,(R Z4856 u72 72)⟩,⟨⟨Z1158,Z7310,Z1158,Z1158⟩,(R (R u109 (R Z2328 u77 77) 109) u125 125),Z3500,(R (R (R Z5260 u15 15) u79 79) u103 103)⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R Z6730 u64 64) u128 128),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u29 Z1474 29),Z7635,(R u29 Z1474 29),(R u29 Z1474 29)⟩,(R u20 Z2646 20),(R Z3998 u72 72)⟩,⟨⟨(R (R (R Z348 u72 72) u79 79) u103 103),Z6846,(R (R (R Z348 u72 72) u79 79) u103 103),(R (R (R Z348 u72 72) u79 79) u103 103)⟩,⟨Z1828,(R (R Z7811 u64 64) u128 128),Z1828,Z1828⟩,Z2844,Z4583⟩,⟨⟨(R Z932 u84 84),Z7096,(R Z932 u84 84),(R Z932 u84 84)⟩,Z2051,(R u108 Z3086 108),(R (R (R Z5065 u15 15) u79 79) u103 103)⟩,⟨⟨(R u20 Z1206 20),Z7356,(R u20 Z1206 20),(R u20 Z1206 20)⟩,(R u109 Z2409 109),Z3620,(R (R (R Z5277 u15 15) u79 79) u103 103)⟩⟩,⟨⟨⟨(R u1 Z104 1),Z6756,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R u29 Z1568 29),Z7662,(R u29 Z1568 29),(R u29 Z1568 29)⟩,(R Z2680 u84 84),(R Z4159 u103 103)⟩,⟨⟨(R Z379 u16 16),(R (R Z6880 u64 64) u128 128),(R Z379 u16 16),(R Z379 u16 16)⟩,(R u108 Z1864 108),(R Z2887 u128 128),(R (R (R Z4771 u15 15) u72 72) u79 79)⟩,⟨⟨(R u20 Z997 20),Z7124,(R u20 Z997 20),(R u20 Z997 20)⟩,(R u108 Z2164 108),(R (R Z3258 u125 125) u128 128),(R (R Z5218 u15 15) u79 79)⟩,⟨⟨Z1231,Z7508,Z1231,Z1231⟩,(R u113 Z2507 113),Z3684,(R (R Z5295 u15 15) u79 79)⟩⟩,⟨⟨⟨(R u20 (R u12 Z161 12) 20),Z6801,(R u20 (R u12 Z161 12) 20),(R u20 (R u12 Z161 12) 20)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R (R Z7696 u64 64) u128 128),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,Z2768,(R (R (R Z4222 u15 15) u79 79) u103 103)⟩,⟨⟨(R Z538 u15 15),(R (R Z6958 u64 64) u128 128),(R Z538 u15 15),(R Z538 u15 15)⟩,Z1956,Z2983,(R Z4816 u72 72)⟩,⟨⟨Z1107,Z7216,Z1107,Z1107⟩,Z2235,Z3385,(R (R Z5241 u15 15) u79 79)⟩,⟨⟨Z1348,Z7535,Z1348,Z1348⟩,(R u49 Z2532 49),Z3811,Z5538⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z5847,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u12 Z1429 12),Z7582,(R u12 Z1429 12),(R u12 Z1429 12)⟩,(R u113 Z2603 113),Z3880⟩,⟨⟨(R Z295 u72 72),Z6829,(R Z295 u72 72),(R Z295 u72 72)⟩,⟨Z1811,Z7746,Z1811,Z1811⟩,Z2818,Z4411⟩,⟨⟨(R u80 Z819 80),Z7056,(R u80 Z819 80),(R u80 Z819 80)⟩,Z2030,Z3043,(R (R Z4880 u72 72) u103 103)⟩,⟨⟨Z1181,Z7335,Z1181,Z1181⟩,(R u45 Z2337 45),Z3531,(R (R Z5265 u15 15) u79 79)⟩⟩,⟨⟨⟨(R u65 Z67 65),Z6736,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u94 (R u93 Z1529 93) 94),Z7640,(R u94 (R u93 Z1529 93) 94),(R u94 (R u93 Z1529 93) 94)⟩,Z2659,(R Z4023 u72 72)⟩,⟨⟨Z354,(R (R Z6855 u64 64) u128 128),Z354,Z354⟩,⟨Z1837,(R (R Z7836 u64 64) u128 128),Z1837,Z1837⟩,Z2852,Z4663⟩,⟨⟨Z979,Z7103,Z979,Z979⟩,Z2056,(R u108 Z3094 108),(R (R Z5070 u15 15) u79 79)⟩,⟨⟨Z1210,(R (R Z7387 u64 64) u128 128),Z1210,Z1210⟩,(R (R (R Z2458 u16 16) u44 44) u64 64),Z3642,(R (R Z5282 u15 15) u79 79)⟩⟩,⟨⟨⟨(R u65 Z118 65),Z6767,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R (R (R Z1629 u16 16) u30 30) u64 64),Z7674,(R (R (R Z1629 u16 16) u30 30) u64 64),(R (R (R Z1629 u16 16) u30 30) u64 64)⟩,(R u113 Z2719 113),Z4179⟩,⟨⟨Z459,(R (R Z6900 u64 64) u128 128),Z459,Z459⟩,(R u109 Z1905 109),(R Z2892 u128 128),(R (R (R Z4775 u15 15) u72 72) u79 79)⟩,⟨⟨(R u20 Z1001 20),(R (R Z7144 u64 64) u128 128),(R u20 Z1001 20),(R u20 Z1001 20)⟩,(R u108 Z2178 108),(R (R Z3263 u95 95) u125 125),(R (R Z5225 u15 15) u79 79)⟩,⟨⟨(R (R Z1252 u72 72) u84 84),Z7516,(R (R Z1252 u72 72) u84 84),(R (R Z1252 u72 72) u84 84)⟩,(R u113 Z2512 113),Z3708,(R (R Z5300 u15 15) u79 79)⟩⟩,⟨⟨⟨(R (R (R Z192 u72 72) u76 76) u84 84),Z6807,(R (R (R Z192 u72 72) u76 76) u84 84),(R (R (R Z192 u72 72) u76 76) u84 84)⟩,⟨Z1734,Z7703,Z1734,Z1734⟩,Z2776,(R (R Z4231 u15 15) u79 79)⟩,⟨⟨(R u12 Z567 12),Z6976,(R u12 Z567 12),(R u12 Z567 12)⟩,Z1967,Z2995,(R Z4823 u72 72)⟩,⟨⟨(R Z1117 u30 30),(R (R Z7237 u64 64) u128 128),(R Z1117 u30 30),(R Z1117 u30 30)⟩,(R u108 Z2279 108),Z3397,(R (R Z5247 u15 15) u79 79)⟩,⟨⟨Z1380,Z7552,Z1380,Z1380⟩,(R u113 Z2552 113),Z3829,Z5632⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z5658,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R (R Z1409 u89 89) u95 95),(R (R Z7565 u64 64) u128 128),(R (R Z1409 u89 89) u95 95),(R (R Z1409 u89 89) u95 95)⟩,(R u113 Z2557 113),Z3863⟩,⟨⟨(R u65 Z233 65),Z6813,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1756,Z7710,Z1756,Z1756⟩,Z2785,(R (R Z4243 u15 15) u79 79)⟩,⟨⟨(R (R (R u12 Z590 12) u16 16) u44 44),Z6984,(R (R (R u12 Z590 12) u16 16) u44 44),(R (R (R u12 Z590 12) u16 16) u44 44)⟩,Z1973,Z3005,(R Z4836 u72 72)⟩,⟨⟨Z1137,Z7259,Z1137,Z1137⟩,(R u45 Z2301 45),Z3439,(R (R Z5252 u15 15) u79 79)⟩⟩,⟨⟨⟨Z35,(R (R Z6565 u64 64) u128 128),Z35,Z35⟩,⟨Z1443,Z7606,Z1443,Z1443⟩,(R u113 Z2614 113),(R Z3978 u72 72)⟩,⟨⟨Z310,Z6835,Z310,Z310⟩,⟨(R Z1817 u103 103),Z7770,(R Z1817 u103 103),(R Z1817 u103 103)⟩,(R Z2834 u103 103),(R Z4522 u103 103)⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z7065,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,Z2038,Z3050,(R Z4901 u72 72)⟩,⟨⟨(R (R Z1198 u85 85) u95 95),Z7345,(R (R Z1198 u85 85) u95 95),(R (R Z1198 u85 85) u95 95)⟩,(R u109 Z2359 109),Z3613,(R (R Z5270 u15 15) u79 79)⟩⟩,⟨⟨⟨Z88,Z6744,Z88,Z88⟩,⟨(R u94 (R u93 Z1534 93) 94),Z7646,(R u94 (R u93 Z1534 93) 94),(R u94 (R u93 Z1534 93) 94)⟩,Z2668,(R (R Z4123 u15 15) u79 79)⟩,⟨⟨Z363,Z6869,Z363,Z363⟩,⟨(R u108 Z1852 108),(R (R Z7851 u64 64) u128 128),(R u108 Z1852 108),(R u108 Z1852 108)⟩,(R Z2865 u64 64),Z4727⟩,⟨⟨(R u20 Z990 20),Z7112,(R u20 Z990 20),(R u20 Z990 20)⟩,(R (R Z2078 u72 72) u103 103),Z3158,Z5174⟩,⟨⟨Z1216,Z7495,Z1216,Z1216⟩,(R u49 Z2490 49),Z3653,(R (R (R Z5288 u15 15) u79 79) u103 103)⟩⟩,⟨⟨⟨(R u65 Z129 65),Z6773,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R u80 Z1649 80),(R (R Z7681 u64 64) u128 128),(R u80 Z1649 80),(R u80 Z1649 80)⟩,Z2750,(R (R Z4202 u15 15) u79 79)⟩,⟨⟨(R Z506 u76 76),Z6947,(R Z506 u76 76),(R Z506 u76 76)⟩,Z1937,Z2958,(R (R (R Z4781 u15 15) u72 72) u79 79)⟩,⟨⟨(R u20 Z1006 20),(R (R Z7169 u64 64) u128 128),(R u20 Z1006 20),(R u20 Z1006 20)⟩,(R Z2212 u44 44),Z3333,(R (R Z5232 u15 15) u79 79)⟩,⟨⟨Z1322,Z7525,Z1322,Z1322⟩,(R u113 Z2521 113),Z3735,(R (R Z5310 u15 15) u79 79)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z5728 u103 103),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u20 Z1418 20),Z7570,(R u20 Z1418 20),(R u20 Z1418 20)⟩,(R u49 Z2578 49),Z3873⟩,⟨⟨Z262,Z6819,Z262,Z262⟩,⟨Z1762,(R (R Z7722 u64 64) u128 128),Z1762,Z1762⟩,Z2797,Z4318⟩,⟨⟨(R (R Z692 u16 16) u30 30),(R (R Z6991 u64 64) u128 128),(R (R Z692 u16 16) u30 30),(R (R Z692 u16 16) u30 30)⟩,Z1978,Z3026,(R (R Z4851 u72 72) u103 103)⟩,⟨⟨(R Z1144 u85 85),Z7278,(R Z1144 u85 85),(R Z1144 u85 85)⟩,(R u109 Z2318 109),Z3456,(R (R Z5257 u15 15) u79 79)⟩⟩,⟨⟨⟨(R u1 Z44 1),Z6719,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R (R Z1464 u76 76) u84 84),(R (R Z7622 u64 64) u128 128),(R (R Z1464 u76 76) u84 84),(R (R Z1464 u76 76) u84 84)⟩,Z2628,(R Z3990 u72 72)⟩,⟨⟨Z323,Z6840,Z323,Z323⟩,⟨Z1822,(R (R Z7790 u64 64) u128 128),Z1822,Z1822⟩,(R Z2839 u103 103),(R Z4559 u103 103)⟩,⟨⟨(R u20 Z894 20),Z7091,(R u20 Z894 20),(R u20 Z894 20)⟩,Z2046,(R (R Z3077 u44 44) u64 64),(R (R Z5061 u15 15) u79 79)⟩,⟨⟨(R u20 Z1202 20),Z7351,(R u20 Z1202 20),(R u20 Z1202 20)⟩,(R u45 Z2393 45),Z3617,(R (R Z5274 u15 15) u79 79)⟩⟩,⟨⟨⟨(R u1 Z100 1),Z6753,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R u29 Z1555 29),Z7655,(R u29 Z1555 29),(R u29 Z1555 29)⟩,(R Z2677 u84 84),Z4138⟩,⟨⟨Z372,Z6874,Z372,Z372⟩,(R u108 Z1859 108),Z2873,(R Z4761 u72 72)⟩,⟨⟨(R u20 Z994 20),Z7119,(R u20 Z994 20),(R u20 Z994 20)⟩,(R Z2157 u44 44),(R (R Z3205 u125 125) u128 128),(R (R Z5213 u15 15) u79 79)⟩,⟨⟨(R u20 Z1220 20),Z7502,(R u20 Z1220 20),(R u20 Z1220 20)⟩,(R u49 Z2500 49),Z3660,(R (R Z5292 u15 15) u79 79)⟩⟩,⟨⟨⟨(R u20 Z157 20),Z6794,(R u20 Z157 20),(R u20 Z157 20)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z7689,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,Z2757,(R (R Z4211 u15 15) u79 79)⟩,⟨⟨(R Z511 u76 76),Z6953,(R Z511 u76 76),(R Z511 u76 76)⟩,Z1946,Z2973,(R Z4803 u72 72)⟩,⟨⟨(R u20 Z1015 20),Z7205,(R u20 Z1015 20),(R u20 Z1015 20)⟩,(R u108 Z2223 108),Z3373,(R (R Z5237 u15 15) u79 79)⟩,⟨⟨(R u94 Z1344 94),(R (R Z7530 u64 64) u128 128),(R u94 Z1344 94),(R u94 Z1344 94)⟩,(R u49 Z2525 49),Z3763,Z5427⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z5791 u103 103),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u12 Z1425 12),(R (R Z7577 u64 64) u128 128),(R u12 Z1425 12),(R u12 Z1425 12)⟩,(R u49 Z2589 49),Z3877⟩,⟨⟨Z270,Z6824,Z270,Z270⟩,⟨Z1789,Z7735,Z1789,Z1789⟩,Z2810,Z4354⟩,⟨⟨(R u80 Z708 80),Z7025,(R u80 Z708 80),(R u80 Z708 80)⟩,Z1987,Z3037,(R (R Z4860 u72 72) u103 103)⟩,⟨⟨Z1167,Z7311,Z1167,Z1167⟩,(R u45 Z2333 45),Z3506,(R (R Z5261 u15 15) u79 79)⟩⟩,⟨⟨⟨(R u65 Z64 65),Z6732,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R (R u29 Z1483 29) u30 30),Z7637,(R (R u29 Z1483 29) u30 30),(R (R u29 Z1483 29) u30 30)⟩,(R u20 Z2647 20),(R Z3999 u72 72)⟩,⟨⟨(R (R Z349 u72 72) u103 103),(R (R Z6847 u64 64) u128 128),(R (R Z349 u72 72) u103 103),(R (R Z349 u72 72) u103 103)⟩,⟨Z1830,Z7813,Z1830,Z1830⟩,Z2846,Z4615⟩,⟨⟨(R Z933 u84 84),Z7098,(R Z933 u84 84),(R Z933 u84 84)⟩,Z2052,Z3087,(R (R Z5066 u15 15) u79 79)⟩,⟨⟨(R u20 Z1207 20),Z7371,(R u20 Z1207 20),(R u20 Z1207 20)⟩,(R u109 Z2411 109),Z3632,(R (R Z5278 u15 15) u79 79)⟩⟩,⟨⟨⟨(R u65 Z115 65),Z6758,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1606,Z7665,Z1606,Z1606⟩,(R u49 Z2682 49),Z4162⟩,⟨⟨Z406,Z6889,Z406,Z406⟩,Z1867,Z2889,(R (R (R Z4772 u15 15) u72 72) u79 79)⟩,⟨⟨(R u20 Z998 20),Z7126,(R u20 Z998 20),(R u20 Z998 20)⟩,Z2171,(R (R (R Z3259 u95 95) u125 125) u128 128),(R (R Z5219 u15 15) u79 79)⟩,⟨⟨Z1236,(R (R Z7511 u64 64) u128 128),Z1236,Z1236⟩,(R u113 Z2508 113),Z3689,(R (R Z5296 u15 15) u79 79)⟩⟩,⟨⟨⟨(R (R (R Z188 u72 72) u76 76) u84 84),Z6802,(R (R (R Z188 u72 72) u76 76) u84 84),(R (R (R Z188 u72 72) u76 76) u84 84)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z7697,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,Z2770,(R (R (R Z4223 u15 15) u79 79) u103 103)⟩,⟨⟨(R (R Z560 u76 76) u79 79),Z6959,(R (R Z560 u76 76) u79 79),(R (R Z560 u76 76) u79 79)⟩,Z1957,Z2989,(R (R Z4818 u72 72) u103 103)⟩,⟨⟨Z1108,Z7227,Z1108,Z1108⟩,(R u108 Z2269 108),Z3393,(R (R Z5243 u15 15) u79 79)⟩,⟨⟨(R Z1357 u89 89),Z7537,(R Z1357 u89 89),(R Z1357 u89 89)⟩,(R u113 Z2549 113),Z3813,Z5587⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z5848,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u20 (R u12 Z1430 12) 20),Z7583,(R u20 (R u12 Z1430 12) 20),(R u20 (R u12 Z1430 12) 20)⟩,(R u113 Z2604 113),Z3881⟩,⟨⟨(R Z296 u72 72),Z6830,(R Z296 u72 72),(R Z296 u72 72)⟩,⟨(R Z1812 u103 103),(R (R Z7747 u64 64) u128 128),(R Z1812 u103 103),(R Z1812 u103 103)⟩,Z2820,Z4426⟩,⟨⟨(R u80 (R (R (R Z824 u72 72) u76 76) u79 79) 80),Z7057,(R u80 (R (R (R Z824 u72 72) u76 76) u79 79) 80),(R u80 (R (R (R Z824 u72 72) u76 76) u79 79) 80)⟩,Z2031,Z3044,(R (R Z4882 u72 72) u103 103)⟩,⟨⟨Z1184,Z7337,Z1184,Z1184⟩,(R u45 Z2338 45),Z3536,(R (R Z5266 u15 15) u79 79)⟩⟩,⟨⟨⟨(R u65 Z68 65),Z6737,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u94 (R u93 Z1530 93) 94),Z7641,(R u94 (R u93 Z1530 93) 94),(R u94 (R u93 Z1530 93) 94)⟩,Z2660,(R Z4034 u72 72)⟩,⟨⟨Z356,Z6857,Z356,Z356⟩,⟨(R Z1840 u44 44),Z7838,(R Z1840 u44 44),(R Z1840 u44 44)⟩,Z2853,Z4667⟩,⟨⟨Z980,Z7107,Z980,Z980⟩,Z2067,(R u108 Z3098 108),(R (R Z5071 u15 15) u79 79)⟩,⟨⟨(R u20 Z1212 20),Z7395,(R u20 Z1212 20),(R u20 Z1212 20)⟩,(R (R Z2459 u16 16) u64 64),Z3644,(R (R Z5283 u15 15) u79 79)⟩⟩,⟨⟨⟨(R u65 Z125 65),Z6768,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R (R (R Z1630 u16 16) u30 30) u64 64),Z7676,(R (R (R Z1630 u16 16) u30 30) u64 64),(R (R (R Z1630 u16 16) u30 30) u64 64)⟩,(R (R Z2731 u85 85) u125 125),Z4183⟩,⟨⟨(R u12 Z471 12),Z6918,(R u12 Z471 12),(R u12 Z471 12)⟩,(R u109 Z1906 109),(R u113 Z2921 113),(R (R (R (R Z4776 u15 15) u72 72) u79 79) u103 103)⟩,⟨⟨(R u20 Z1002 20),Z7146,(R u20 Z1002 20),(R u20 Z1002 20)⟩,Z2180,Z3317,(R (R Z5226 u15 15) u79 79)⟩,⟨⟨(R (R Z1253 u72 72) u84 84),Z7517,(R (R Z1253 u72 72) u84 84),(R (R Z1253 u72 72) u84 84)⟩,(R u113 Z2514 113),Z3710,(R (R Z5301 u15 15) u79 79)⟩⟩,⟨⟨⟨(R (R (R Z193 u72 72) u76 76) u84 84),Z6808,(R (R (R Z193 u72 72) u76 76) u84 84),(R (R (R Z193 u72 72) u76 76) u84 84)⟩,⟨Z1735,(R (R Z7704 u64 64) u128 128),Z1735,Z1735⟩,Z2777,(R (R Z4235 u15 15) u79 79)⟩,⟨⟨(R u12 Z568 12),Z6978,(R u12 Z568 12),(R u12 Z568 12)⟩,Z1968,Z2996,(R Z4824 u72 72)⟩,⟨⟨(R Z1119 u30 30),Z7240,(R Z1119 u30 30),(R Z1119 u30 30)⟩,(R u108 Z2280 108),Z3424,(R (R Z5248 u15 15) u79 79)⟩,⟨⟨Z1394,Z7554,Z1394,Z1394⟩,(R u113 Z2553 113),Z3830,Z5653⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),Z5660,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R Z1410 u89 89),Z7567,(R Z1410 u89 89),(R Z1410 u89 89)⟩,(R u113 Z2558 113),Z3864⟩,⟨⟨Z247,Z6814,Z247,Z247⟩,⟨Z1759,(R (R Z7711 u64 64) u128 128),Z1759,Z1759⟩,Z2787,(R (R Z4247 u15 15) u79 79)⟩,⟨⟨(R (R (R u12 Z591 12) u16 16) u44 44),Z6986,(R (R (R u12 Z591 12) u16 16) u44 44),(R (R (R u12 Z591 12) u16 16) u44 44)⟩,Z1974,Z3006,(R Z4838 u72 72)⟩,⟨⟨(R u94 Z1138 94),Z7266,(R u94 Z1138 94),(R u94 Z1138 94)⟩,(R u45 Z2312 45),Z3452,(R (R Z5254 u15 15) u79 79)⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R Z6567 u64 64) u128 128),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R (R Z1460 u76 76) u84 84),Z7608,(R (R Z1460 u76 76) u84 84),(R (R Z1460 u76 76) u84 84)⟩,(R u113 Z2615 113),(R Z3979 u72 72)⟩,⟨⟨Z316,Z6837,Z316,Z316⟩,⟨Z1818,(R (R Z7775 u64 64) u128 128),Z1818,Z1818⟩,(R Z2836 u103 103),Z4538⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z7082,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,Z2040,Z3052,(R Z4902 u72 72)⟩,⟨⟨(R Z1199 u95 95),Z7348,(R Z1199 u95 95),(R Z1199 u95 95)⟩,(R u109 Z2361 109),Z3614,(R (R Z5271 u15 15) u79 79)⟩⟩,⟨⟨⟨(R u1 Z91 1),(R (R Z6747 u64 64) u128 128),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u94 (R u93 Z1535 93) 94),Z7647,(R u94 (R u93 Z1535 93) 94),(R u94 (R u93 Z1535 93) 94)⟩,Z2671,Z4130⟩,⟨⟨Z365,Z6870,Z365,Z365⟩,(R u108 Z1853 108),(R Z2866 u64 64),Z4731⟩,⟨⟨(R u20 Z991 20),Z7114,(R u20 Z991 20),(R u20 Z991 20)⟩,(R u45 Z2084 45),(R (R Z3180 u30 30) u64 64),(R (R Z5208 u15 15) u79 79)⟩,⟨⟨Z1217,Z7496,Z1217,Z1217⟩,(R u49 Z2491 49),Z3654,(R (R (R Z5289 u15 15) u79 79) u103 103)⟩⟩,⟨⟨⟨(R u65 Z130 65),Z6774,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z7683,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,Z2752,(R (R Z4203 u15 15) u79 79)⟩,⟨⟨(R Z507 u76 76),Z6948,(R Z507 u76 76),(R Z507 u76 76)⟩,Z1940,Z2959,(R (R (R Z4782 u15 15) u72 72) u79 79)⟩,⟨⟨(R u20 Z1007 20),Z7180,(R u20 Z1007 20),(R u20 Z1007 20)⟩,(R u108 Z2217 108),Z3335,(R (R Z5233 u15 15) u79 79)⟩,⟨⟨Z1323,Z7526,Z1323,Z1323⟩,Z2522,Z3737,(R (R Z5311 u15 15) u79 79)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z5729 u103 103),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u12 Z1419 12),Z7572,(R u12 Z1419 12),(R u12 Z1419 12)⟩,(R u49 Z2579 49),Z3874⟩,⟨⟨Z263,Z6820,Z263,Z263⟩,⟨Z1765,(R (R Z7726 u64 64) u128 128),Z1765,Z1765⟩,Z2801,Z4326⟩,⟨⟨(R Z693 u16 16),Z7003,(R Z693 u16 16),(R Z693 u16 16)⟩,Z1983,Z3030,(R Z4852 u72 72)⟩,⟨⟨Z1148,(R (R Z7282 u64 64) u128 128),Z1148,Z1148⟩,(R u109 Z2319 109),Z3458,(R (R Z5258 u15 15) u79 79)⟩⟩,⟨⟨⟨(R u1 Z45 1),Z6720,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R (R Z1465 u76 76) u84 84),Z7633,(R (R Z1465 u76 76) u84 84),(R (R Z1465 u76 76) u84 84)⟩,(R u20 Z2643 20),(R Z3991 u72 72)⟩,⟨⟨(R Z325 u15 15),Z6842,(R Z325 u15 15),(R Z325 u15 15)⟩,⟨Z1824,Z7806,Z1824,Z1824⟩,Z2840,Z4563⟩,⟨⟨(R Z930 u84 84),(R (R Z7094 u64 64) u128 128),(R Z930 u84 84),(R Z930 u84 84)⟩,Z2048,(R (R Z3078 u44 44) u64 64),(R (R Z5062 u15 15) u79 79)⟩,⟨⟨Z1203,(R (R Z7352 u64 64) u128 128),Z1203,Z1203⟩,(R u45 Z2394 45),Z3618,(R (R Z5275 u15 15) u79 79)⟩⟩,⟨⟨⟨(R u1 Z101 1),Z6754,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R u29 Z1557 29),(R (R Z7659 u64 64) u128 128),(R u29 Z1557 29),(R u29 Z1557 29)⟩,(R Z2678 u84 84),Z4146⟩,⟨⟨(R Z374 u16 16),Z6875,(R Z374 u16 16),(R Z374 u16 16)⟩,Z1860,Z2878,(R (R (R Z4769 u15 15) u72 72) u79 79)⟩,⟨⟨(R u20 Z995 20),Z7120,(R u20 Z995 20),(R u20 Z995 20)⟩,(R Z2158 u44 44),(R Z3234 u64 64),(R (R Z5215 u15 15) u79 79)⟩,⟨⟨Z1221,Z7506,Z1221,Z1221⟩,(R u49 Z2505 49),Z3675,(R (R Z5293 u15 15) u79 79)⟩⟩,⟨⟨⟨(R u20 (R u12 Z158 12) 20),Z6795,(R u20 (R u12 Z158 12) 20),(R u20 (R u12 Z158 12) 20)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z7691,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,Z2762,(R (R Z4215 u15 15) u79 79)⟩,⟨⟨Z512,Z6954,Z512,Z512⟩,Z1948,Z2976,(R Z4813 u72 72)⟩,⟨⟨(R u29 Z1044 29),Z7206,(R u29 Z1044 29),(R u29 Z1044 29)⟩,(R u108 Z2224 108),Z3375,(R (R (R Z5239 u15 15) u79 79) u103 103)⟩,⟨⟨(R u94 Z1345 94),Z7533,(R u94 Z1345 94),(R u94 Z1345 94)⟩,(R u49 Z2528 49),Z3774,Z5460⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z5795 u103 103),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1426,Z7579,Z1426,Z1426⟩,(R u49 Z2591 49),Z3878⟩,⟨⟨Z293,Z6825,Z293,Z293⟩,⟨Z1799,(R (R Z7740 u64 64) u128 128),Z1799,Z1799⟩,Z2815,Z4358⟩,⟨⟨(R u94 (R u80 Z709 80) 94),Z7047,(R u94 (R u80 Z709 80) 94),(R u94 (R u80 Z709 80) 94)⟩,Z1996,Z3038,(R (R Z4877 u72 72) u103 103)⟩,⟨⟨Z1172,Z7314,Z1172,Z1172⟩,(R u45 Z2335 45),Z3512,(R (R Z5262 u15 15) u79 79)⟩⟩,⟨⟨⟨(R u65 Z65 65),Z6734,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u94 (R u93 Z1527 93) 94),Z7638,(R u94 (R u93 Z1527 93) 94),(R u94 (R u93 Z1527 93) 94)⟩,(R u20 Z2648 20),(R Z4006 u72 72)⟩,⟨⟨(R (R (R Z350 u72 72) u79 79) u103 103),Z6848,(R (R (R Z350 u72 72) u79 79) u103 103),(R (R (R Z350 u72 72) u79 79) u103 103)⟩,⟨Z1831,(R (R Z7817 u64 64) u128 128),Z1831,Z1831⟩,Z2847,(R Z4643 u103 103)⟩,⟨⟨(R u20 Z941 20),Z7099,(R u20 Z941 20),(R u20 Z941 20)⟩,Z2053,(R u108 Z3088 108),(R (R Z5067 u15 15) u79 79)⟩,⟨⟨(R u20 Z1208 20),(R (R Z7376 u64 64) u128 128),(R u20 Z1208 20),(R u20 Z1208 20)⟩,(R u109 Z2420 109),Z3633,(R (R Z5279 u15 15) u79 79)⟩⟩,⟨⟨⟨(R u65 Z116 65),Z6761,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R (R Z1627 u16 16) u30 30),(R (R Z7666 u64 64) u128 128),(R (R Z1627 u16 16) u30 30),(R (R Z1627 u16 16) u30 30)⟩,(R u113 Z2708 113),Z4163⟩,⟨⟨(R u1 Z408 1),Z6890,(R u1 Z408 1),(R u1 Z408 1)⟩,Z1871,(R Z2890 u128 128),(R (R (R Z4773 u15 15) u72 72) u79 79)⟩,⟨⟨(R u20 Z999 20),(R (R Z7127 u64 64) u128 128),(R u20 Z999 20),(R u20 Z999 20)⟩,(R u108 Z2176 108),(R (R (R Z3260 u95 95) u125 125) u128 128),(R (R Z5223 u15 15) u79 79)⟩,⟨⟨(R (R Z1248 u72 72) u84 84),Z7512,(R (R Z1248 u72 72) u84 84),(R (R Z1248 u72 72) u84 84)⟩,(R u113 Z2510 113),Z3690,(R (R Z5297 u15 15) u79 79)⟩⟩,⟨⟨⟨(R (R Z189 u72 72) u76 76),(R (R Z6805 u64 64) u128 128),(R (R Z189 u72 72) u76 76),(R (R Z189 u72 72) u76 76)⟩,⟨Z1723,Z7699,Z1723,Z1723⟩,Z2772,(R (R Z4227 u15 15) u79 79)⟩,⟨⟨(R (R Z561 u76 76) u79 79),Z6971,(R (R Z561 u76 76) u79 79),(R (R Z561 u76 76) u79 79)⟩,Z1960,Z2993,(R Z4819 u72 72)⟩,⟨⟨Z1111,Z7232,Z1111,Z1111⟩,(R u108 Z2273 108),Z3394,(R (R Z5244 u15 15) u79 79)⟩,⟨⟨Z1360,(R (R Z7538 u64 64) u128 128),Z1360,Z1360⟩,(R u113 Z2550 113),Z3821,Z5605⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z5869,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u20 Z1431 20),Z7584,(R u20 Z1431 20),(R u20 Z1431 20)⟩,(R u113 Z2605 113),Z3884⟩,⟨⟨Z303,Z6831,Z303,Z303⟩,⟨(R Z1813 u103 103),Z7757,(R Z1813 u103 103),(R Z1813 u103 103)⟩,Z2822,Z4442⟩,⟨⟨(R u80 (R (R (R Z825 u72 72) u76 76) u79 79) 80),Z7059,(R u80 (R (R (R Z825 u72 72) u76 76) u79 79) 80),(R u80 (R (R (R Z825 u72 72) u76 76) u79 79) 80)⟩,Z2034,Z3046,(R Z4886 u72 72)⟩,⟨⟨Z1193,(R (R Z7342 u64 64) u128 128),Z1193,Z1193⟩,(R u45 Z2339 45),Z3540,(R (R Z5267 u15 15) u79 79)⟩⟩,⟨⟨⟨(R u65 Z69 65),Z6740,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u94 (R u93 Z1531 93) 94),(R (R Z7642 u64 64) u128 128),(R u94 (R u93 Z1531 93) 94),(R u94 (R u93 Z1531 93) 94)⟩,Z2662,(R Z4039 u72 72)⟩,⟨⟨Z357,Z6858,Z357,Z357⟩,⟨(R u108 Z1846 108),(R (R Z7841 u64 64) u128 128),(R u108 Z1846 108),(R u108 Z1846 108)⟩,Z2856,Z4671⟩,⟨⟨(R Z984 u84 84),Z7108,(R Z984 u84 84),(R Z984 u84 84)⟩,Z2068,(R Z3100 u128 128),Z5121⟩,⟨⟨(R u20 Z1213 20),Z7489,(R u20 Z1213 20),(R u20 Z1213 20)⟩,(R u108 (R u80 Z2468 80) 108),Z3645,(R (R Z5284 u15 15) u79 79)⟩⟩,⟨⟨⟨(R u65 Z126 65),Z6769,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R (R (R Z1632 u16 16) u30 30) u64 64),(R (R Z7677 u64 64) u128 128),(R (R (R Z1632 u16 16) u30 30) u64 64),(R (R (R Z1632 u16 16) u30 30) u64 64)⟩,Z2734,Z4187⟩,⟨⟨(R u12 Z472 12),Z6921,(R u12 Z472 12),(R u12 Z472 12)⟩,(R Z1920 u103 103),(R u113 Z2933 113),(R (R (R Z4777 u15 15) u72 72) u79 79)⟩,⟨⟨(R u20 Z1003 20),Z7150,(R u20 Z1003 20),(R u20 Z1003 20)⟩,Z2208,Z3319,(R (R Z5228 u15 15) u79 79)⟩,⟨⟨Z1307,Z7518,Z1307,Z1307⟩,(R u113 Z2515 113),Z3718,(R (R Z5302 u15 15) u79 79)⟩⟩,⟨⟨⟨(R u1 Z195 1),Z6809,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1736,Z7706,Z1736,Z1736⟩,Z2779,(R (R Z4236 u15 15) u79 79)⟩,⟨⟨(R u12 Z573 12),(R (R Z6981 u64 64) u128 128),(R u12 Z573 12),(R u12 Z573 12)⟩,Z1969,Z2998,(R Z4825 u72 72)⟩,⟨⟨Z1133,Z7245,Z1133,Z1133⟩,(R u108 Z2285 108),Z3433,(R (R Z5249 u15 15) u79 79)⟩,⟨⟨Z1395,Z7555,Z1395,Z1395⟩,(R u113 Z2554 113),Z3854,Z5654⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p15834 ok15834)
