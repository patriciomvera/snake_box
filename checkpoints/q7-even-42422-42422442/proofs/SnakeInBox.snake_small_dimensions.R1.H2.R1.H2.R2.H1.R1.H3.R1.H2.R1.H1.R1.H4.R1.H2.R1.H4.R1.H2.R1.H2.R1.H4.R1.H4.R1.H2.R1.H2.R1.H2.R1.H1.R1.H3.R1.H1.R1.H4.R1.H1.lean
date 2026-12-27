import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R1_H4_R1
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
private def s30306 : Store4 := (node (node (node (node (node (node (lf 548869) (lf 3473761) (lf 548869) (lf 548869)) (node (lf 8486322021408760414342) (lf 138548935098396) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 1035945575462789254) (lf 116561655005256) (lf 1035945575462789254) (lf 1035945575462789254)) (node (lf 132506789404841) (lf 134149948997646) (lf 132506789404841) (lf 132506789404841))) (node (node (lf 95118293049483) (lf 10940039198) (lf 95118293049483) (lf 95118293049483)) (node (lf 131403384971407) (lf 138549069316126) (lf 131403384971407) (lf 131403384971407)) (node (lf 12396716473473078722576) (lf 10403020812) (lf 12396716473473078722576) (lf 12396716473473078722576)) (node (lf 62129722695761) (lf 7969822184643240591382) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 117108525670547) (lf 85771570872336) (lf 117108525670547) (lf 117108525670547)) (node (lf 135802102669463) (lf 9371810775139363586092) (lf 135802102669463) (lf 135802102669463)) (node (lf 761931) (lf 15570526312) (lf 761931) (lf 761931)) (node (lf 114852565098911132447113276) (lf 14496235600) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 990895282651873420) (lf 9298239956233342550032) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 12953559221) (lf 112162266251316) (lf 12953559221) (lf 12953559221)) (node (lf 1153045214564942040) (lf 91268592222216) (lf 1153045214564942040) (lf 1153045214564942040)) (lf 3424537))) (node (node (node (lf 1543577607) (lf 3195253) (lf 1543577607) (lf 1543577607)) (node (lf 101716168335497) (lf 94568603549726) (lf 101716168335497) (lf 101716168335497)) (node (lf 119310502125705) (lf 123158993305676) (lf 119310502125705) (lf 119310502125705)) (node (lf 16040943819) (lf 7969732111551181389844) (lf 16040943819) (lf 16040943819))) (node (node (lf 87420906365067) (lf 11544059948) (lf 87420906365067) (lf 87420906365067)) (node (lf 16308953267) (lf 7084369471799921393704) (lf 16308953267) (lf 16308953267)) (node (lf 121510599237781) (lf 137998642053140) (lf 121510599237781) (lf 121510599237781)) (node (lf 16443662547) (lf 108862657576996) (lf 16443662547) (lf 16443662547))) (node (node (lf 100615985488007) (lf 7895963147455695224848) (lf 100615985488007) (lf 100615985488007)) (node (lf 4362543159) (lf 9372026947921477763116) (lf 4362543159) (lf 4362543159)) (node (lf 2056403) (lf 1130533261190987832) (lf 2056403) (lf 2056403)) (node (lf 115457101795695841518534718) (lf 140753058660456) (lf 115457101795695841518534718) (lf 115457101795695841518534718))) (node (node (lf 532511) (lf 8264898035527627112476) (lf 532511) (lf 532511)) (node (lf 4228309039) (lf 105565330604086) (lf 4228309039) (lf 4228309039)) (node (lf 1089999768121016482) (lf 9076626821371245559816) (lf 1089999768121016482) (lf 1089999768121016482)) (lf 3375405))) (node (node (node (lf 13355901063) (lf 3539325) (lf 13355901063) (lf 13355901063)) (node (lf 15772000427) (lf 8264961087021922041886) (lf 15772000427) (lf 15772000427)) (node (lf 12249052440094493458444) (lf 9298240000213807661152) (lf 12249052440094493458444) (lf 12249052440094493458444)) (node (lf 132507057627309) (lf 8560117993903508357140) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 6420178585566483398790) (lf 12215148598) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 103916265447589) (lf 112161460944936) (lf 103916265447589) (lf 103916265447589)) (node (lf 122610110881991) (lf 747687708499165220) (lf 122610110881991) (lf 122610110881991)) (node (lf 139104664330421) (lf 9445795905419894161444) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 729111) (lf 7822230214356251344912) (lf 729111) (lf 729111)) (node (lf 499763) (lf 105564793733166) (lf 499763) (lf 499763)) (node (lf 15101304989) (lf 140754333728848) (lf 15101304989) (lf 15101304989)) (node (lf 70926889525345) (lf 1153022668267192376) (lf 70926889525345) (lf 70926889525345))) (node (node (lf 319523) (lf 7822239228152575868956) (lf 319523) (lf 319523)) (node (lf 1581121) (lf 131953610063926) (lf 1581121) (lf 1581121)) (node (lf 16443547813) (lf 8707908112678497615880) (lf 16443547813) (lf 16443547813)) (lf 3391803))) (node (node (node (lf 1006739467) (lf 783715955829489692) (lf 1006739467) (lf 1006739467)) (node (lf 130303739076749) (lf 8265060166213724373022) (lf 130303739076749) (lf 130303739076749)) (node (lf 130856783528134) (lf 10402988040) (lf 130856783528134) (lf 130856783528134)) (node (lf 132507192058031) (lf 90170020102166) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 9731948684) (lf 15033720928) (lf 9731948684) (lf 9731948684)) (node (lf 65424767508503) (lf 7895990184446622285868) (lf 65424767508503) (lf 65424767508503)) (node (lf 5973401685) (lf 137999850012710) (lf 5973401685) (lf 5973401685)) (node (lf 1144050111280234678) (lf 8707908129171172032550) (lf 1144050111280234678) (lf 1144050111280234678))) (node (node (lf 237595) (lf 109960827043856) (lf 237595) (lf 237595)) (node (lf 1466539) (lf 7379517383576880857140) (lf 1466539) (lf 1466539)) (node (lf 1827031) (lf 666607517010395144) (lf 1827031) (lf 1827031)) (node (lf 1157564759124213952) (lf 9445831952908610863174) (lf 1157564759124213952) (lf 1157564759124213952))) (node (node (lf 1026919682631049378) (lf 8265060165114212745244) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 14228750536) (lf 8265105220901695832128) (lf 14228750536) (lf 14228750536)) (node (lf 15638257831) (lf 6051207674188580175886) (lf 15638257831) (lf 15638257831)) (lf 3342663)))) (node (node (node (node (lf 1335431) (lf 3178857) (lf 1335431) (lf 1335431)) (node (lf 22542605918217) (lf 7379454321087469649950) (lf 22542605918217) (lf 22542605918217)) (node (lf 44535120453641) (lf 9298167929425630068808) (lf 44535120453641) (lf 44535120453641)) (node (lf 132506789159081) (lf 1062927584633421838) (lf 132506789159081) (lf 132506789159081))) (node (node (lf 112710479126669) (lf 783718705078321192) (lf 112710479126669) (lf 112710479126669)) (node (lf 131404458745999) (lf 8264916056523206393896) (lf 131404458745999) (lf 131404458745999)) (node (lf 14295916691) (lf 1130537656284774412) (lf 14295916691) (lf 14295916691)) (node (lf 13577380161132323242064) (lf 972859988790345750) (lf 13577380161132323242064) (lf 13577380161132323242064))) (node (node (lf 116560313360530) (lf 6420178585559972954128) (lf 116560313360530) (lf 116560313360530)) (node (lf 135801968320663) (lf 8265060173910305767468) (lf 135801968320663) (lf 135801968320663)) (node (lf 679963) (lf 16846258284) (lf 679963) (lf 679963)) (node (lf 141304224653501) (lf 16375513168) (lf 141304224653501) (lf 141304224653501))) (node (node (lf 86441664369572064459407374) (lf 6346391615862070296604) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 12685058221) (lf 8265105214304626065460) (lf 12685058221) (lf 12685058221)) (node (lf 843877) (lf 9127460872) (lf 843877) (lf 843877)) (lf 3522845))) (node (node (node (lf 4764852231) (lf 3252619) (lf 4764852231) (lf 4764852231)) (node (lf 128104447385737) (lf 8264925058224903012382) (lf 128104447385737) (lf 128104447385737)) (node (lf 15638012041) (lf 9298239989218691383372) (lf 15638012041) (lf 15638012041)) (node (lf 68727060930661) (lf 6789149498030877360148) (lf 68727060930661) (lf 68727060930661))) (node (node (lf 96216999387271) (lf 918829992434565166) (lf 96216999387271) (lf 96216999387271)) (node (lf 31339638464533) (lf 8265006128515753967656) (lf 31339638464533) (lf 31339638464533)) (node (lf 14832803989) (lf 1130537656821645332) (lf 14832803989) (lf 14832803989)) (node (lf 16309182643) (lf 129753378816036) (lf 16309182643) (lf 16309182643))) (node (node (lf 819742003734659206) (lf 8264916043329066860560) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 3825639465) (lf 7896017207143898185774) (lf 3825639465) (lf 3825639465)) (node (lf 9224371956932425629850) (lf 108862053679174) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 140204310388927) (lf 140753327095916) (lf 140204310388927) (lf 140204310388927))) (node (node (lf 6510092319) (lf 7527046286976412385308) (lf 6510092319) (lf 6510092319)) (node (lf 8523341871) (lf 7896125297933001785398) (lf 8523341871) (lf 8523341871)) (node (lf 7047258149) (lf 8560181037701221892104) (lf 7047258149) (lf 7047258149)) (lf 3359023))) (node (node (node (lf 4899086345) (lf 3441023) (lf 4899086345) (lf 4899086345)) (node (lf 1417261) (lf 7527136360068471586846) (lf 1417261) (lf 1417261)) (node (lf 15906480331) (lf 9372081019704308629600) (lf 15906480331) (lf 15906480331)) (node (lf 9298240007368016167084) (lf 9445561709443177447444) (lf 9298240007368016167084) (lf 9298240007368016167084))) (node (node (lf 44531361898509) (lf 12886237248) (lf 44531361898509) (lf 44531361898509)) (node (lf 134702591025301) (lf 117659019165736) (lf 134702591025301) (lf 134702591025301)) (node (lf 135804250415255) (lf 891802896575283236) (lf 135804250415255) (lf 135804250415255)) (node (lf 1103514964915290292) (lf 118758396592166) (lf 1103514964915290292) (lf 1103514964915290292))) (node (node (lf 172041) (lf 7084369458605781860368) (lf 172041) (lf 172041)) (node (lf 516139) (lf 8265060175009817395246) (lf 516139) (lf 516139)) (node (lf 16980353229) (lf 1130537662727225452) (lf 16980353229) (lf 16980353229)) (node (lf 141304359002353) (lf 9445777902016500924472) (lf 141304359002353) (lf 141304359002353))) (node (node (lf 1466531) (lf 9297978754052024352796) (lf 1466531) (lf 1466531)) (node (lf 106115624304824) (lf 109964048269376) (lf 106115624304824) (lf 106115624304824)) (node (lf 7986815079) (lf 78074720927756) (lf 7986815079) (lf 7986815079)) (lf 3350935))) (node (node (node (lf 11476787339) (lf 918823944650850332) (lf 11476787339) (lf 11476787339)) (node (lf 1062944631225090188) (lf 8855392005370522796062) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 130856783495310) (lf 1130512367248523272) (lf 130856783495310) (lf 130856783495310)) (node (lf 17114718443) (lf 91269531746326) (lf 17114718443) (lf 17114718443))) (node (node (lf 12013707411) (lf 1135039058432458864) (lf 12013707411) (lf 12013707411)) (node (lf 93696104730989123407855638) (lf 7896017206044386557996) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 6510288981) (lf 1130533259983028262) (lf 6510288981) (lf 6510288981)) (node (lf 1024123) (lf 118759604551736) (lf 1024123) (lf 1024123))) (node (node (lf 1269907) (lf 8855355968876922372112) (lf 1269907) (lf 1269907)) (node (lf 2056363) (lf 7527136372163099492404) (lf 2056363) (lf 2056363)) (node (lf 1826975) (lf 9002677715489687502856) (lf 1826975) (lf 1826975)) (node (lf 3187075) (lf 1062977062656868432) (lf 3187075) (lf 3187075))) (node (node (lf 88859811120682653817520134) (lf 8265096193911231774748) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 1630279) (lf 8855446067257749012544) (lf 1630279) (lf 1630279)) (node (lf 16577781959) (lf 6789140487533087719438) (lf 16577781959) (lf 16577781959)) (lf 3244369)))) (node (node (node (node (lf 89070240874630) (lf 3342697) (lf 89070240874630) (lf 89070240874630)) (node (lf 57727112241161) (lf 92369580261406) (lf 57727112241161) (lf 57727112241161)) (node (lf 57730333810761) (lf 138551887888456) (lf 57730333810761) (lf 57730333810761)) (node (lf 1049465172316979368) (lf 7305586274501646270484) (lf 1049465172316979368) (lf 1049465172316979368))) (node (node (lf 918820095555379338) (lf 1080956280485314600) (lf 918820095555379338) (lf 918820095555379338)) (node (lf 1071961176664260750) (lf 7895990182247599030312) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 1089988771796639890) (lf 698140415546802196) (lf 1089988771796639890) (lf 1089988771796639890)) (node (lf 141303419363561) (lf 9445705825730765193238) (lf 141303419363561) (lf 141303419363561))) (node (node (lf 2080563219) (lf 7526983229984559317008) (lf 2080563219) (lf 2080563219)) (node (lf 9076626847213796245654) (lf 8265105209906579554348) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 1810635) (lf 16846323828) (lf 1810635) (lf 1810635)) (node (lf 9445872513899808129212) (lf 130856380121176) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 999903581552459926) (lf 7379409283991684235292) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 16980091053) (lf 9298167918430513791028) (lf 16980091053) (lf 16980091053)) (node (lf 1990885) (lf 130851011411976) (lf 1990885) (lf 1990885)) (lf 3195173))) (node (node (node (lf 9597689991) (lf 3187075) (lf 9597689991) (lf 9597689991)) (node (lf 1044928033423917192) (lf 7896017198347805163550) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 1679563) (lf 9372081008709192351820) (lf 1679563) (lf 1679563)) (node (lf 68726792233005) (lf 118757188632596) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 11745239183) (lf 1144009973803499566) (lf 11745239183) (lf 11745239183)) (node (lf 93089501971846011145191444) (lf 9371810772940340330536) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 65426915254343) (lf 10403102742) (lf 65426915254343) (lf 65426915254343)) (node (lf 68727329169461) (lf 140748495257636) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 963870386419851398) (lf 6641611572038928285712) (lf 963870386419851398) (lf 963870386419851398)) (node (lf 106115288719529) (lf 7822239238048180518958) (lf 106115288719529) (lf 106115288719529)) (node (lf 6241820749) (lf 1130531063107223622) (lf 6241820749) (lf 6241820749)) (node (lf 9408965512754617893054) (lf 140753863966836) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 4362313745) (lf 7822203199355556839452) (lf 4362313745) (lf 4362313745)) (node (lf 12953575583) (lf 8265105215404137693238) (lf 12953575583) (lf 12953575583)) (node (lf 15906709733) (lf 1044909887320621064) (lf 15906709733) (lf 15906709733)) (lf 3391797))) (node (node (node (lf 110510650499207) (lf 109962102112323) (lf 110510650499207) (lf 110510650499207)) (node (lf 11068532865973856059428) (lf 8855301933377975222302) (lf 11068532865973856059428) (lf 11068532865973856059428)) (node (lf 15906480269) (lf 139654889193596) (lf 15906480269) (lf 15906480269)) (node (lf 9298240007367613317292) (lf 972858889278717972) (lf 9298240007367613317292) (lf 9298240007367613317292))) (node (node (lf 1140957193) (lf 13423108168) (lf 1140957193) (lf 1140957193)) (node (lf 9002857885867424759972) (lf 9298167911833444024360) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 9076798002144061571270) (lf 1130537657895387172) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 69826975031351) (lf 134151559610406) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 5972860937) (lf 7379562399781945344016) (lf 5972860937) (lf 5972860937)) (node (lf 1548467) (lf 9371900848231422787630) (lf 1548467) (lf 1548467)) (node (lf 8523620447) (lf 630578719991365640) (lf 8523620447) (lf 8523620447)) (node (lf 141304358904001) (lf 972886377069412422) (lf 141304358904001) (lf 141304358904001))) (node (node (lf 99517413531813) (lf 7896071240443822080028) (lf 99517413531813) (lf 99517413531813)) (node (lf 140750441922744) (lf 8855355995265201438784) (lf 140750441922744) (lf 140750441922744)) (node (lf 7449927751) (lf 9395896332) (lf 7449927751) (lf 7449927751)) (lf 3473729))) (node (node (node (lf 24740957888523) (lf 1134996726765027356) (lf 24740957888523) (lf 24740957888523)) (node (lf 1433647) (lf 9298122870339612098590) (lf 1433647) (lf 1433647)) (node (lf 44535388905489) (lf 1044920334828765192) (lf 44535388905489) (lf 44535388905489)) (node (lf 9372026984762366017710) (lf 118757322850326) (lf 9372026984762366017710) (lf 9372026984762366017710))) (node (node (lf 14161436819) (lf 6198808649475800924176) (lf 14161436819) (lf 14161436819)) (node (lf 101717107957927) (lf 9297969755648862617644) (lf 101717107957927) (lf 101717107957927)) (node (lf 123709622509781) (lf 12349300792) (lf 123709622509781) (lf 123709622509781)) (node (lf 2056435) (lf 134152767569976) (lf 2056435) (lf 2056435))) (node (node (lf 85837127663780156267462668) (lf 8855391997673941401616) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 4362575917) (lf 9371810779537410097204) (lf 4362575917) (lf 4362575917)) (node (lf 6510288977) (lf 675614716265152520) (lf 6510288977) (lf 6510288977)) (node (lf 3514795) (lf 8707908156658962727000) (lf 3514795) (lf 3514795))) (node (node (lf 100616656707719) (lf 117658213859356) (lf 100616656707719) (lf 100616656707719)) (node (lf 12027736550504384708614) (lf 131954281152576) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 1908841) (lf 8781388847497343172622) (lf 1908841) (lf 1908841)) (lf 3359063)))) (node (node (node (node (lf 2483134469) (lf 3408241) (lf 2483134469) (lf 2483134469)) (node (lf 57728185999369) (lf 7527046288075924013086) (lf 57728185999369) (lf 57728185999369)) (node (lf 14564270279) (lf 116561923440716) (lf 14564270279) (lf 14564270279)) (node (lf 7449976939) (lf 8707538824106122330132) (lf 7449976939) (lf 7449976939))) (node (node (lf 1171471) (lf 783720904101576748) (lf 1171471) (lf 1171471)) (node (lf 12282405043) (lf 7896017203845363302440) (lf 12282405043) (lf 12282405043)) (node (lf 102762974726248130400632852) (lf 10403086356) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 140753663541480) (lf 9445831926520331796502) (lf 140753663541480) (lf 140753663541480))) (node (node (lf 47832447049751) (lf 9297870661063897497616) (lf 47832447049751) (lf 47832447049751)) (node (lf 35737953558581) (lf 123156845821996) (lf 35737953558581) (lf 35737953558581)) (node (lf 1827019) (lf 17181925504) (lf 1827019) (lf 1827019)) (node (lf 115457138711704186634747998) (lf 129757942218856) (lf 115457138711704186634747998) (lf 115457138711704186634747998))) (node (node (lf 2080612369) (lf 8855148809891132719132) (lf 2080612369) (lf 2080612369)) (node (lf 4362592311) (lf 138550545711156) (lf 4362592311) (lf 4362592311)) (node (lf 1892515) (lf 828737103596027912) (lf 1892515) (lf 1892515)) (lf 3227943))) (node (node (node (lf 10134610055) (lf 3416479) (lf 10134610055) (lf 10134610055)) (node (lf 1400875) (lf 9371756724247253647390) (lf 1400875) (lf 1400875)) (node (lf 1663115) (lf 123159664394326) (lf 1663115) (lf 1663115)) (node (lf 139104396091621) (lf 134150351650836) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 96217938911367) (lf 1080962877555081268) (lf 96217938911367) (lf 96217938911367)) (node (lf 101716973740181) (lf 109962437656616) (lf 101716973740181) (lf 101716973740181)) (node (lf 103367511432038939215151126) (lf 137998776270870) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 139104664576181) (lf 8707691955289546227748) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 3825393685) (lf 95667175669776) (lf 3825393685) (lf 3825393685)) (node (lf 101717040857256) (lf 9371765740242601426990) (lf 101717040857256) (lf 101717040857256)) (node (lf 8389369885) (lf 127553751547984) (lf 8389369885) (lf 8389369885)) (node (lf 70927023841345) (lf 1044936275599687736) (lf 70927023841345) (lf 70927023841345))) (node (node (lf 794641) (lf 7527082315773431414812) (lf 794641) (lf 794641)) (node (lf 17114325175) (lf 8855446061760190873654) (lf 17114325175) (lf 17114325175)) (node (lf 16443613413) (lf 1107960283043332104) (lf 16443613413) (lf 16443613413)) (lf 3359031))) (node (node (node (lf 109960827576454) (lf 1144003925214478352) (lf 109960827576454) (lf 109960827576454)) (node (lf 11068532865973856010252) (lf 8855337962174994251806) (lf 11068532865973856010252) (lf 11068532865973856010252)) (node (lf 16040681615) (lf 738675560167014408) (lf 16040681615) (lf 16040681615)) (node (lf 16175194347) (lf 9002983966861419020308) (lf 16175194347) (lf 16175194347))) (node (node (lf 79724190736521) (lf 1144026466477916236) (lf 79724190736521) (lf 79724190736521)) (node (lf 9002857885867424645268) (lf 138549740404776) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 9076798002144061472918) (lf 1130504672680280102) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 140204310323415) (lf 9002839861568947552294) (lf 140204310323415) (lf 140204310323415))) (node (node (lf 729145) (lf 8855301925681393827856) (lf 729145) (lf 729145)) (node (lf 1564851) (lf 9298167915131978907694) (lf 1564851) (lf 1564851)) (node (lf 15101321431) (lf 5534689829625983565832) (lf 15101321431) (lf 15101321431)) (node (lf 141304224555201) (lf 8560262136579375169606) (lf 141304224555201) (lf 141304224555201))) (node (node (lf 810742502202319010) (lf 9298023790048298139676) (lf 810742502202319010) (lf 810742502202319010)) (node (lf 15369609417) (lf 8265096213702441074752) (lf 15369609417) (lf 15369609417)) (node (lf 6912794663) (lf 140746884644876) (lf 6912794663) (lf 6912794663)) (lf 3211591))) (node (node (node (lf 42334217805837) (lf 864780749256523806) (lf 42334217805837) (lf 42334217805837)) (node (lf 11142328850567594852366) (lf 9371954882630858309662) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 62127843385361) (lf 1130538755527983112) (lf 62127843385361) (lf 62127843385361)) (node (lf 70926084202601) (lf 134150485868566) (lf 70926084202601) (lf 70926084202601))) (node (node (lf 5704491029) (lf 7526974222785304559632) (lf 5704491029) (lf 5704491029)) (node (lf 105015777091735) (lf 7896071249239915102252) (lf 105015777091735) (lf 105015777091735)) (node (lf 123159866687700) (lf 1269840) (lf 123159866687700) (lf 123159866687700)) (node (lf 114852675792889672658419804) (lf 118760544075846) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 121508719730829) (lf 8855446040869469945872) (lf 121508719730829) (lf 121508719730829)) (node (lf 8389107765) (lf 7822338320538517733428) (lf 8389107765) (lf 8389107765)) (node (lf 141302345490649) (lf 9445408580458776805384) (lf 141302345490649) (lf 141302345490649)) (node (lf 3227913) (lf 9003074085033454960744) (lf 3227913) (lf 3227913))) (node (node (lf 127005875364007) (lf 9371954881531346681884) (lf 127005875364007) (lf 127005875364007)) (node (lf 127008023060679) (lf 139650862661696) (lf 127008023060679) (lf 127008023060679)) (node (lf 108807456308923179341512744) (lf 9530114062) (lf 108807456308923179341512744) (lf 108807456308923179341512744)) (lf 3391835))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 3490145) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 8486322024707295297670) (lf 139648446742556) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 1646665) (lf 8265105225299742343240) (lf 1646665) (lf 1646665)) (node (lf 128108608430249) (lf 135249460641806) (lf 128108608430249) (lf 128108608430249))) (node (node (lf 112710479093899) (lf 1134996726899245086) (lf 112710479093899) (lf 112710479093899)) (node (lf 105015105872015) (lf 139648580960286) (lf 105015105872015) (lf 105015105872015)) (node (lf 5839167571) (lf 16845471756) (lf 5839167571) (lf 5839167571)) (node (lf 70926084186193) (lf 8560117995003019984918) (lf 70926084186193) (lf 70926084186193))) (node (node (lf 117110136348821) (lf 9297861653864642740240) (lf 117110136348821) (lf 117110136348821)) (node (lf 100617327796375) (lf 7527172396562072010796) (lf 100617327796375) (lf 100617327796375)) (node (lf 778315) (lf 16846225512) (lf 778315) (lf 778315)) (node (lf 141304224719085) (lf 15570108496) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 8117414155484147122316) (lf 138548129792016) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 12953559213) (lf 9298077846437966217268) (lf 12953559213) (lf 12953559213)) (node (lf 140752589668572) (lf 747672310303211528) (lf 140752589668572) (lf 140752589668572)) (lf 3375389))) (node (node (node (lf 2617319431) (lf 3277173) (lf 2617319431) (lf 2617319431)) (node (lf 128105521160359) (lf 9297933719155262193694) (lf 128105521160359) (lf 128105521160359)) (node (lf 128106595147913) (lf 9298167931624653324364) (lf 128106595147913) (lf 128106595147913)) (node (lf 16040943787) (lf 8560027921910960783380) (lf 16040943787) (lf 16040943787))) (node (node (lf 96216999387275) (lf 1135001675037114412) (lf 96216999387275) (lf 96216999387275)) (node (lf 16308920467) (lf 7896026211044618059816) (lf 16308920467) (lf 16308920467)) (node (lf 16443449557) (lf 1044920335634071572) (lf 16443449557) (lf 16443449557)) (node (lf 16443662515) (lf 11006509092) (lf 16443662515) (lf 16443662515))) (node (node (lf 118208171532423) (lf 8264898028930557345808) (lf 118208171532423) (lf 118208171532423)) (node (lf 3825655849) (lf 138550008840236) (lf 3825655849) (lf 3825655849)) (node (lf 1728667) (lf 1130537659237564472) (lf 1728667) (lf 1728667)) (node (lf 141304358953199) (lf 130857722298476) (lf 141304358953199) (lf 141304358953199))) (node (node (lf 794655) (lf 92369446043676) (lf 794655) (lf 794655)) (node (lf 4228309023) (lf 9371810780636921724982) (lf 4228309023) (lf 4228309023)) (node (lf 1876069) (lf 9445561702846107680776) (lf 1876069) (lf 1876069)) (lf 3391789))) (node (node (node (lf 13356032135) (lf 3359103) (lf 13356032135) (lf 13356032135)) (node (lf 11745452171) (lf 8855256897381701435422) (lf 11745452171) (lf 11745452171)) (node (lf 12249124497688531386380) (lf 9372026976508780085344) (lf 12249124497688531386380) (lf 12249124497688531386380)) (node (lf 139104127590573) (lf 8707691946493453205524) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 1187857) (lf 918839888039215168) (lf 1187857) (lf 1187857)) (node (lf 103916265447573) (lf 9298077839840896450600) (lf 103916265447573) (lf 103916265447573)) (node (lf 122610110881943) (lf 11007123492) (lf 122610110881943) (lf 122610110881943)) (node (lf 1135041812513980628) (lf 9445831934216913190948) (lf 1135041812513980628) (lf 1135041812513980628))) (node (node (lf 3825393673) (lf 8264952072126085890064) (lf 3825393673) (lf 3825393673)) (node (lf 499755) (lf 9371810776238875213870) (lf 499755) (lf 499755)) (node (lf 14832804045) (lf 1044953871208480856) (lf 14832804045) (lf 14832804045)) (node (lf 70926889525313) (lf 9076770962947600744504) (lf 70926889525313) (lf 70926889525313))) (node (node (lf 1351843) (lf 7896026204447548293148) (lf 1351843) (lf 1351843)) (node (lf 11806492703664705601592) (lf 9372026953419035902006) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 1876133) (lf 9003056017858387312648) (lf 1876133) (lf 1876133)) (lf 3440955))) (node (node (node (lf 9597722763) (lf 810737553593761820) (lf 9597722763) (lf 9597722763)) (node (lf 130304812884109) (lf 8855355976573503766558) (lf 130304812884109) (lf 130304812884109)) (node (lf 122059348295822) (lf 16845438984) (lf 122059348295822) (lf 122059348295822)) (node (lf 17114734831) (lf 8560027923010472411158) (lf 17114734831) (lf 17114734831))) (node (node (lf 9731948680) (lf 1135030262339436640) (lf 9731948680) (lf 9731948680)) (node (lf 65424633258023) (lf 8264925065921484406828) (lf 65424633258023) (lf 65424633258023)) (node (lf 6510288983) (lf 972868789379727398) (lf 6510288983) (lf 6510288983)) (node (lf 1112522164304265398) (lf 9445831935316424818726) (lf 1112522164304265398) (lf 1112522164304265398))) (node (node (lf 253979) (lf 9298059812248247402512) (lf 253979) (lf 253979)) (node (lf 1466523) (lf 7896026217641687826484) (lf 1466523) (lf 1466523)) (node (lf 17114587351) (lf 7969660047360073564168) (lf 17114587351) (lf 17114587351)) (node (lf 9482770506746634698944) (lf 1044953867785797712) (lf 9482770506746634698944) (lf 9482770506746634698944))) (node (node (lf 1368103) (lf 8855355975473992138780) (lf 1368103) (lf 1368103)) (node (lf 15302492360) (lf 8855401031261475225664) (lf 15302492360) (lf 15302492360)) (node (lf 16577847527) (lf 82472901722126) (lf 16577847527) (lf 16577847527)) (lf 3391821)))) (node (node (node (node (lf 1204363) (lf 3211625) (lf 1204363) (lf 1204363)) (node (lf 57727112241189) (lf 7895963155152276619294) (lf 57727112241189) (lf 57727112241189)) (node (lf 57730333745223) (lf 9371954905720602493000) (lf 57730333745223) (lf 57730333745223)) (node (lf 1080992019110461640) (lf 8707908115977032499214) (lf 1080992019110461640) (lf 1080992019110461640))) (node (node (lf 112711552868493) (lf 864783498371137576) (lf 112711552868493) (lf 112711552868493)) (node (lf 855780147877691534) (lf 8855211866882985787432) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 16309215443) (lf 1130538755796418572) (lf 16309215443) (lf 16309215443)) (node (lf 13577380161132188991568) (lf 1062931982679932950) (lf 13577380161132188991568) (lf 13577380161132188991568))) (node (node (lf 954862087519248530) (lf 6641539514444890226704) (lf 954862087519248530) (lf 954862087519248530)) (node (lf 7010591510958326464662) (lf 112161729380396) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 104576584825608356753915930) (lf 15973179502) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 9445872513900345131228) (lf 16509747280) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 105014031999119) (lf 6420178592157042720796) (lf 105014031999119) (lf 105014031999119)) (node (lf 12685058205) (lf 117659824472116) (lf 12685058205) (lf 12685058205)) (node (lf 106994141370981130044981282) (lf 118756383326216) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3359007))) (node (node (node (lf 2617434119) (lf 3277175) (lf 2617434119) (lf 2617434119)) (node (lf 128105521160329) (lf 95668115193886) (lf 128105521160329) (lf 128105521160329)) (node (lf 128107668906121) (lf 9372026965513663807564) (lf 128107668906121) (lf 128107668906121)) (node (lf 68727060930637) (lf 101165002326036) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 9731956871) (lf 1008901984982138926) (lf 9731956871) (lf 9731956871)) (node (lf 64325255864357) (lf 8855301938875533361192) (lf 64325255864357) (lf 64325255864357)) (node (lf 16443416725) (lf 1130538756333289492) (lf 16443416725) (lf 16443416725)) (node (lf 9224480056519836713138) (lf 130852890460196) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 963857191810515078) (lf 8855211853688846254096) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 4362543145) (lf 8264952088618760306734) (lf 4362543145) (lf 4362543145)) (node (lf 1810525) (lf 138001997496390) (lf 1810525) (lf 1810525)) (node (lf 9445881521099734106334) (lf 135255903092846) (lf 9445881521099734106334) (lf 9445881521099734106334))) (node (node (lf 237585) (lf 8264916049926136627228) (lf 237585) (lf 237585)) (node (lf 8523341855) (lf 8265060179407863906358) (lf 8523341855) (lf 8523341855)) (node (lf 7852630117) (lf 8707754990291166740488) (lf 7852630117) (lf 7852630117)) (lf 3408175))) (node (node (node (lf 4899282953) (lf 3473791) (lf 4899282953) (lf 4899282953)) (node (lf 24741897609229) (lf 7822284265248361283614) (lf 24741897609229) (lf 24741897609229)) (node (lf 13758980237) (lf 138554572243056) (lf 13758980237) (lf 13758980237)) (node (lf 8855504637150434525356) (lf 891794095449096212) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 1140973577) (lf 1135012670153392192) (lf 1140973577) (lf 1140973577)) (node (lf 103915996881045) (lf 9298122875837170237480) (lf 103915996881045) (lf 103915996881045)) (node (lf 135804116164807) (lf 1130512369127571492) (lf 135804116164807) (lf 135804116164807)) (node (lf 9298262528114529304756) (lf 127554489745446) (lf 9298262528114529304756) (lf 9298262528114529304756))) (node (node (lf 466965) (lf 7527091316375616405520) (lf 466965) (lf 466965)) (node (lf 417835) (lf 7896161322331974303790) (lf 417835) (lf 417835)) (node (lf 14832738461) (lf 1153059509691744372) (lf 14832738461) (lf 14832738461)) (node (lf 141304359002337) (lf 8781713129760258621496) (lf 141304359002337) (lf 141304359002337))) (node (node (lf 29140078370853) (lf 7379562406379015110684) (lf 29140078370853) (lf 29140078370853)) (node (lf 1153027620231151800) (lf 7822338327135587500096) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 7047274567) (lf 90169349013516) (lf 7047274567) (lf 7047274567)) (lf 3375425))) (node (node (node (lf 13624270987) (lf 1008895937198424092) (lf 13624270987) (lf 13624270987)) (node (lf 1062952877763674252) (lf 116558836432926) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 1071978770662473870) (lf 85221278613512) (lf 1071978770662473870) (lf 1071978770662473870)) (node (lf 17114718439) (lf 101165136543766) (lf 17114718439) (lf 17114718439))) (node (node (lf 14161191059) (lf 16912769148) (lf 14161191059) (lf 14161191059)) (node (lf 93696104703966975552176150) (lf 8264952087519248678956) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 5973385289) (lf 1071947981182058534) (lf 5973385289) (lf 5973385289)) (node (lf 1040507) (lf 127555697705016) (lf 1040507) (lf 1040507))) (node (node (lf 1269899) (lf 112159850332176) (lf 1269899) (lf 1269899)) (node (lf 2056347) (lf 8265006135112823734324) (lf 2056347) (lf 2056347)) (node (lf 17114587295) (lf 9445399573259522048008) (lf 17114587295) (lf 17114587295)) (node (lf 3293443) (lf 1099005860212703312) (lf 3293443) (lf 3293443))) (node (node (lf 100617059377319) (lf 8855392004271011168284) (lf 100617059377319) (lf 100617059377319)) (node (lf 12027736550504451858498) (lf 123158187999296) (lf 12027736550504451858498) (lf 12027736550504451858498)) (node (lf 16577781927) (lf 7305649321597894688782) (lf 16577781927) (lf 16577781927)) (lf 3391829)))) (node (node (node (node (lf 872488965) (lf 3195245) (lf 872488965) (lf 872488965)) (node (lf 31338833158153) (lf 9371702681051725103134) (lf 31338833158153) (lf 31338833158153)) (node (lf 48933703852041) (lf 139651399532616) (lf 48933703852041) (lf 48933703852041)) (node (lf 1080992019110232232) (lf 675621313334919188) (lf 1080992019110232232) (lf 1080992019110232232))) (node (node (lf 918828891648401546) (lf 11275624488) (lf 918828891648401546) (lf 918828891648401546)) (node (lf 1071961176664227982) (lf 8264925063722461151272) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 1744981) (lf 1130485979774369812) (lf 1744981) (lf 1744981)) (node (lf 141303419347177) (lf 8707908120375079010326) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 3691241495) (lf 8264852992934283558928) (lf 3691241495) (lf 3691241495)) (node (lf 9076653869361651826838) (lf 117659287601196) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 2056413) (lf 16510050422) (lf 2056413) (lf 2056413)) (node (lf 9335178535360133824700) (lf 134154915053656) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 999903581552459918) (lf 7526983236581629083676) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 16980091037) (lf 9371954894725486215220) (lf 16980091037) (lf 16980091037)) (node (lf 1876131) (lf 134149546344456) (lf 1876131) (lf 1876131)) (lf 3260709))) (node (node (node (lf 10134560903) (lf 3219847) (lf 10134560903) (lf 10134560903)) (node (lf 8560118005452542083208) (lf 8264952079822667284510) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 15772262603) (lf 117661971955796) (lf 15772262603) (lf 15772262603)) (node (lf 110016382146554406048989228) (lf 127553281785876) (lf 110016382146554406048989228) (lf 110016382146554406048989228))) (node (node (lf 96217938911371) (lf 819754099167117364) (lf 96217938911371) (lf 96217938911371)) (node (lf 93091568025198314593337364) (lf 7896107275837910876200) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 48934106488855) (lf 16845553686) (lf 48934106488855) (lf 48934106488855)) (node (lf 13724936101522781798484) (lf 7305739405685070168100) (lf 13724936101522781798484) (lf 13724936101522781798484))) (node (node (lf 7896026205551422750854) (lf 6715398548333900709904) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 106115288703145) (lf 8264961095818015064110) (lf 106115288703145) (lf 106115288703145)) (node (lf 8389369941) (lf 1130537660177088582) (lf 8389369941) (lf 8389369941)) (node (lf 2105473) (lf 9002902921859335503928) (lf 2105473) (lf 2105473))) (node (node (lf 6509797393) (lf 8264925057125391384604) (lf 6509797393) (lf 6509797393)) (node (lf 17114341567) (lf 8855401025763917086774) (lf 17114341567) (lf 17114341567)) (node (lf 16443580645) (lf 1062924286098538504) (lf 16443580645) (lf 16443580645)) (lf 3424565))) (node (node (node (lf 110512261111943) (lf 756694357259911184) (lf 110512261111943) (lf 110512261111943)) (node (lf 11068532857727317475340) (lf 105563719991326) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 1062970472097464460) (lf 1269883) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 1957999) (lf 1044916484390387732) (lf 1957999) (lf 1957999))) (node (node (lf 44531361882121) (lf 1080976071694614604) (lf 44531361882121) (lf 44531361882121)) (node (lf 9002857885867424759956) (lf 9371954888128416448552) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 8191327264458147414166) (lf 1130538757407031332) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 13798732086116386390102) (lf 135251071254566) (lf 13798732086116386390102) (lf 13798732086116386390102))) (node (node (lf 5973155861) (lf 7527136352371890192400) (lf 5973155861) (lf 5973155861)) (node (lf 1548459) (lf 117659421818926) (lf 1548459) (lf 1548459)) (node (lf 8523604055) (lf 8559919828922833928200) (lf 8523604055) (lf 8523604055)) (node (lf 141304358772929) (lf 1044943972181082182) (lf 141304358772929) (lf 141304358772929))) (node (node (lf 125905692598437) (lf 8265006121918684200988) (lf 125905692598437) (lf 125905692598437)) (node (lf 140750441906360) (lf 112163071557696) (lf 140750441906360) (lf 140750441906360)) (node (lf 7449927719) (lf 127552744914956) (lf 7449927719) (lf 7449927719)) (lf 3522881))) (node (node (node (lf 24740957921293) (lf 1144003926019784732) (lf 24740957921293) (lf 24740957921293)) (node (lf 61026049777679) (lf 8855446048566051340318) (lf 61026049777679) (lf 61026049777679)) (node (lf 62128917192781) (lf 1130531058946473992) (lf 62128917192781) (lf 62128917192781)) (node (lf 1974385) (lf 127553416003606) (lf 1974385) (lf 1974385))) (node (node (lf 7748434236364146507923) (lf 6346382602065745772560) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 101717107957911) (lf 8264961094718503436332) (lf 101717107957911) (lf 101717107957911)) (node (lf 119311441764553) (lf 16845832248) (lf 119311441764553) (lf 119311441764553)) (node (lf 2056427) (lf 135252279214136) (lf 2056427) (lf 2056427))) (node (node (lf 103914386137229) (lf 116557896908816) (lf 103914386137229) (lf 103914386137229)) (node (lf 8389140541) (lf 7896107282434980642868) (lf 8389140541) (lf 8389140541)) (node (lf 8657838169) (lf 7969669054559328321544) (lf 8657838169) (lf 8657838169)) (node (lf 3547567) (lf 9445831962804215513176) (lf 3547567) (lf 3547567))) (node (node (lf 127005875314855) (lf 8855446047466539712540) (lf 127005875314855) (lf 127005875314855)) (node (lf 14430052551) (lf 9298239982621621616704) (lf 14430052551) (lf 14430052551)) (node (lf 62129453998121) (lf 9002749776382260445198) (lf 62129453998121) (lf 62129453998121)) (lf 3424599)))) (node (node (node (node (lf 2483200005) (lf 3457393) (lf 2483200005) (lf 2483200005)) (node (lf 101716168335525) (lf 7895981169550786134046) (lf 101716168335525) (lf 101716168335525)) (node (lf 15638012103) (lf 9298113888429124780108) (lf 15638012103) (lf 15638012103)) (node (lf 16040960235) (lf 9445408587055846572052) (lf 16040960235) (lf 16040960235))) (node (node (lf 25840603766799) (lf 864785697394393132) (lf 25840603766799) (lf 25840603766799)) (node (lf 12148170899) (lf 8264952085320225423400) (lf 12148170899) (lf 12148170899)) (node (lf 14564368595) (lf 16845537300) (lf 14564368595) (lf 14564368595)) (node (lf 140753663525096) (lf 91270471270436) (lf 140753663525096) (lf 140753663525096))) (node (node (lf 100615985488019) (lf 6715371526736136437776) (lf 100615985488019) (lf 100615985488019)) (node (lf 31339772813353) (lf 9298167914032467279916) (lf 31339772813353) (lf 31339772813353)) (node (lf 2056415) (lf 1130512370469748792) (lf 2056415) (lf 2056415)) (node (lf 115457138711704186634747966) (lf 130857453863016) (lf 115457138711704186634747966) (lf 115457138711704186634747966))) (node (node (lf 4362330141) (lf 86871887822876) (lf 4362330141) (lf 4362330141)) (node (lf 4362592303) (lf 139650057355316) (lf 4362592303) (lf 4362592303)) (node (lf 1990891) (lf 7969822176946659196936) (lf 1990891) (lf 1990891)) (lf 3260711))) (node (node (node (lf 11208351879) (lf 3441021) (lf 11208351879) (lf 11208351879)) (node (lf 3154485291) (lf 7084369466302363254814) (lf 3154485291) (lf 3154485291)) (node (lf 15772246155) (lf 131955757547606) (lf 15772246155) (lf 15772246155)) (node (lf 132507057823917) (lf 140747421515796) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 10671480967) (lf 12080930868) (lf 10671480967) (lf 10671480967)) (node (lf 134702591025331) (lf 7822338313941447966760) (lf 134702591025331) (lf 134702591025331)) (node (lf 119311441748167) (lf 1130522263792844822) (lf 119311441748167) (lf 119311441748167)) (node (lf 134706483601589) (lf 8781478931584518651940) (lf 134706483601589) (lf 134706483601589))) (node (node (lf 5972877333) (lf 9297942718657935556624) (lf 5972877333) (lf 5972877333)) (node (lf 105565532897448) (lf 7822284274044454305838) (lf 105565532897448) (lf 105565532897448)) (node (lf 15101305045) (lf 138004279394384) (lf 15101305045) (lf 15101305045)) (node (lf 70927023743073) (lf 1062950674377605176) (lf 70927023743073) (lf 70927023743073))) (node (node (lf 794689) (lf 8264952078723155656732) (lf 794689) (lf 794689)) (node (lf 12819226783) (lf 123157516910646) (lf 12819226783) (lf 12819226783)) (node (lf 1941733) (lf 8560262102494514708488) (lf 1941733) (lf 1941733)) (lf 3408183))) (node (node (node (lf 900812294115631238) (lf 734173611149213724) (lf 900812294115631238) (lf 900812294115631238)) (node (lf 95119232770189) (lf 109961766567966) (lf 95119232770189) (lf 95119232770189)) (node (lf 14966907023) (lf 1130493675550572552) (lf 14966907023) (lf 14966907023)) (node (lf 132507192090799) (lf 8707908119275567382548) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 79724123619464) (lf 14228414548) (lf 79724123619464) (lf 79724123619464)) (node (lf 1499191) (lf 139649252048936) (lf 1499191) (lf 1499191)) (node (lf 9076798001593970114710) (lf 891803996086911014) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 140204310192311) (lf 9445561719338782097446) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 5973155849) (lf 105562780467216) (lf 5973155849) (lf 5973155849)) (node (lf 1564843) (lf 9371954891426951331886) (lf 1564843) (lf 1564843)) (node (lf 1843423) (lf 81372987424776) (lf 1843423) (lf 1843423)) (node (lf 141303419248833) (lf 8707836089169320017990) (lf 141303419248833) (lf 141303419248833))) (node (node (lf 8412526040113757855906) (lf 9371810766343270563868) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 15369674953) (lf 8855392024062220468288) (lf 15369674953) (lf 15369674953)) (node (lf 16040927463) (lf 8560181039900245147660) (lf 16040927463) (lf 16040927463)) (lf 3227975))) (node (node (node (lf 86321394720907) (lf 900809546275553310) (lf 86321394720907) (lf 86321394720907)) (node (lf 11142328850567594819598) (lf 131951999451166) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 62128917192721) (lf 1130484879725854732) (lf 62128917192721) (lf 62128917192721)) (node (lf 62129856913489) (lf 135249997512726) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 5704687637) (lf 7822122127965194256400) (lf 5704687637) (lf 5704687637)) (node (lf 135802505339063) (lf 8265006130714777223212) (lf 135802505339063) (lf 135802505339063)) (node (lf 119311374647496) (lf 2056272) (lf 119311374647496) (lf 119311374647496)) (node (lf 114852675792889672658419772) (lf 129755660517446) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 846763051944411276) (lf 123154966773776) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 4094009373) (lf 7896125296833490157620) (lf 4094009373) (lf 4094009373)) (node (lf 141302345474265) (lf 90169080578056) (lf 141302345474265) (lf 141302345474265)) (node (lf 3293449) (lf 9445831971600308535400) (lf 3293449) (lf 3293449))) (node (node (lf 6715398561535624495238) (lf 131951865233436) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 118210990497927) (lf 9372081002112122585152) (lf 118210990497927) (lf 118210990497927)) (node (lf 13282128667113555558440) (lf 118756785979406) (lf 13282128667113555558440) (lf 13282128667113555558440)) (lf 3318163))))) (node (node (node (node (node (lf 1138823) (lf 3514795) (lf 1138823) (lf 1138823)) (node (lf 1384489) (lf 6715371534432717832222) (lf 1384489) (lf 1384489)) (node (lf 48933703852103) (lf 117661166649416) (lf 48933703852103) (lf 48933703852103)) (node (lf 132506789388457) (lf 140747018862606) (lf 132506789388457) (lf 132506789388457))) (node (node (lf 112711552835723) (lf 1144003926154002462) (lf 112711552835723) (lf 112711552835723)) (node (lf 131404458746023) (lf 9372080983420424912926) (lf 131404458746023) (lf 131404458746023)) (node (lf 14430150867) (lf 1130504670935449612) (lf 14430150867) (lf 14430150867)) (node (lf 70926084153425) (lf 9076626829067826954262) (lf 70926084153425) (lf 70926084153425))) (node (node (lf 98966516703378) (lf 9371648630159615164432) (lf 98966516703378) (lf 98966516703378)) (node (lf 135801968418967) (lf 109962706092076) (lf 135801968418967) (lf 135801968418967)) (node (lf 778267) (lf 15838961772) (lf 778267) (lf 778267)) (node (lf 141304224719037) (lf 15838576720) (lf 141304224719037) (lf 141304224719037))) (node (node (lf 1302559) (lf 139647641436176) (lf 1302559) (lf 1302559)) (node (lf 12953559197) (lf 8265096207105371308084) (lf 12953559197) (lf 12953559197)) (node (lf 140752589668568) (lf 8707610875103090622472) (lf 140752589668568) (lf 140752589668568)) (lf 3440925))) (node (node (node (lf 4764803079) (lf 3342709) (lf 4764803079) (lf 4764803079)) (node (lf 101716168319113) (lf 9371720695450234617886) (lf 101716168319113) (lf 101716168319113)) (node (lf 15638143177) (lf 9371954907919625748556) (lf 15638143177) (lf 15638143177)) (node (lf 9224444023324234301610) (lf 8707601874500905631764) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 9731956875) (lf 810743601377476654) (lf 9731956875) (lf 9731956875)) (node (lf 8929043885775664726162) (lf 8264961092519480180776) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 14564368533) (lf 1130533258775068692) (lf 14564368533) (lf 14564368533)) (node (lf 16577880275) (lf 118758262374436) (lf 16577880275) (lf 16577880275))) (node (node (lf 118209782210711) (lf 92368640737296) (lf 118209782210711) (lf 118209782210711)) (node (lf 35737953542185) (lf 139649520484396) (lf 35737953542185) (lf 35737953542185)) (node (lf 2056395) (lf 1107986671322202139) (lf 2056395) (lf 2056395)) (node (lf 141304358887647) (lf 134156257230956) (lf 141304358887647) (lf 141304358887647))) (node (node (lf 4362330129) (lf 9371702679952213475356) (lf 4362330129) (lf 4362330129)) (node (lf 8523341879) (lf 8265042165009354391606) (lf 8523341879) (lf 8523341879)) (node (lf 7315726437) (lf 891787498379329544) (lf 7315726437) (lf 7315726437)) (lf 3440941))) (node (node (node (lf 1122313) (lf 3383707) (lf 1122313) (lf 1122313)) (node (lf 15772016811) (lf 100066161770526) (lf 15772016811) (lf 15772016811)) (node (lf 100344827939109294114947084) (lf 138553498501216) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 139104127393965) (lf 9002839851673342902292) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 9346855575561) (lf 1008911880586788928) (lf 9346855575561) (lf 9346855575561)) (node (lf 101716973625493) (lf 8265096200508301541416) (lf 101716973625493) (lf 101716973625493)) (node (lf 135804250415303) (lf 16845668388) (lf 135804250415303) (lf 135804250415303)) (node (lf 1135041812513980596) (lf 101166210285606) (lf 1135041812513980596) (lf 1135041812513980596))) (node (node (lf 5972877321) (lf 8855247882485865283600) (lf 5972877321) (lf 5972877321)) (node (lf 499739) (lf 109962840309806) (lf 499739) (lf 499739)) (node (lf 16980353237) (lf 1130531064315183192) (lf 16980353237) (lf 16980353237)) (node (lf 70926889394241) (lf 8707908139066776682552) (lf 70926889394241) (lf 70926889394241))) (node (node (lf 1368227) (lf 8264961085922410414108) (lf 1368227) (lf 1368227)) (node (lf 141300197744825) (lf 138550679928886) (lf 141300197744825) (lf 141300197744825)) (node (lf 1892455) (lf 8781713103371979554824) (lf 1892455) (lf 1892455)) (lf 3473723))) (node (node (node (lf 11476770955) (lf 864780749122306076) (lf 11476770955) (lf 11476770955)) (node (lf 846771849111306380) (lf 112160789856286) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 130855441318030) (lf 1130504670667014152) (lf 130855441318030) (lf 130855441318030)) (node (lf 140203907735727) (lf 8707601875600417259542) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 9731932296) (lf 1144037461594194016) (lf 9731932296) (lf 9731932296)) (node (lf 65424633159703) (lf 7527082324569524437036) (lf 65424633159703) (lf 65424633159703)) (node (lf 5973401673) (lf 1130522264866586662) (lf 5973401673) (lf 5973401673)) (node (lf 1144050110474928310) (lf 108863999754296) (lf 1144050110474928310) (lf 1144050110474928310))) (node (node (lf 1286299) (lf 7822338300747308433424) (lf 1286299) (lf 1286299)) (node (lf 2056371) (lf 8264961099116549947444) (lf 2056371) (lf 2056371)) (node (lf 14967038111) (lf 8559955857719852957704) (lf 14967038111) (lf 14967038111)) (node (lf 1157564758318907584) (lf 1062968266563715152) (lf 1157564758318907584) (lf 1157564758318907584))) (node (node (lf 30239724216359) (lf 112160655638556) (lf 30239724216359) (lf 30239724216359)) (node (lf 15302557896) (lf 117660629778496) (lf 15302557896) (lf 15302557896)) (node (lf 16040911047) (lf 675618014800035854) (lf 16040911047) (lf 16040911047)) (lf 3490125)))) (node (node (node (node (lf 1335435) (lf 3260777) (lf 1335435) (lf 1335435)) (node (lf 31338833174537) (lf 8264898036627138740254) (lf 31338833174537) (lf 31338833174537)) (node (lf 48933166964745) (lf 131954818023496) (lf 48933166964745) (lf 48933166964745)) (node (lf 1080992019110461608) (lf 82473304375316) (lf 1080992019110461608) (lf 1080992019110461608))) (node (node (lf 112711552966797) (lf 918826693899681832) (lf 112711552966797) (lf 112711552966797)) (node (lf 1071961176664260774) (lf 94569274638376) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 14430134419) (lf 10403037198) (lf 14430134419) (lf 14430134419)) (node (lf 132507192107241) (lf 9002983967960930648086) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 116560313417877) (lf 6715326490739862650896) (lf 116560313417877) (lf 116560313417877)) (node (lf 9076653869361651925158) (lf 9371864818334892130348) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1827037) (lf 16846274670) (lf 1827037) (lf 1827037)) (node (lf 9445872513900345131196) (lf 17180917840) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 855771350710796430) (lf 6641539521041959993372) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 16980091061) (lf 9298122882434240004148) (lf 16980091061) (lf 16980091061)) (node (lf 1892581) (lf 127552476479496) (lf 1892581) (lf 1892581)) (lf 3408159))) (node (node (node (lf 4764917767) (lf 3342711) (lf 4764917767) (lf 4764917767)) (node (lf 828755251310133384) (lf 7084360459103108497438) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 1044953874296258696) (lf 138552156323916) (lf 1044953874296258696) (lf 1044953874296258696)) (node (lf 68727060930605) (lf 108861583835156) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 96217938927759) (lf 1080959579020197934) (lf 96217938927759) (lf 96217938927759)) (node (lf 64325255864341) (lf 105564391079976) (lf 64325255864341) (lf 64325255864341)) (node (lf 9003002018649834406036) (lf 1130493676490096662) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 2007157) (lf 134151425392676) (lf 2007157) (lf 2007157))) (node (node (lf 963870386419851410) (lf 94567664025616) (lf 963870386419851410) (lf 963870386419851410)) (node (lf 106115288719541) (lf 98967723868206) (lf 106115288719541) (lf 106115288719541)) (node (lf 6510321741) (lf 1130522267014070342) (lf 6510321741) (lf 6510321741)) (node (lf 9445881521099733975230) (lf 140753461313646) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 532509) (lf 8855211860285916020764) (lf 532509) (lf 532509)) (node (lf 12953575607) (lf 112162400469046) (lf 12953575607) (lf 12953575607)) (node (lf 7315693605) (lf 9002902895471056437256) (lf 7315693605) (lf 7315693605)) (lf 3457327))) (node (node (node (lf 79791760605864921497911300) (lf 3506559) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 33538124849165) (lf 7896071241543333707806) (lf 33538124849165) (lf 33538124849165)) (node (lf 15906611405) (lf 139654083887216) (lf 15906611405) (lf 15906611405)) (node (lf 9298240007368015970476) (lf 8560181044298291658772) (lf 9298240007368015970476) (lf 9298240007368015970476))) (node (node (lf 44531361898505) (lf 1144019869408149568) (lf 44531361898505) (lf 44531361898505)) (node (lf 134702322458773) (lf 8855446054063609479208) (lf 134702322458773) (lf 134702322458773)) (node (lf 118211661586583) (lf 972867689868099620) (lf 118211661586583) (lf 118211661586583)) (node (lf 1135041811574325428) (lf 129753513033766) (lf 1135041811574325428) (lf 1135041811574325428))) (node (node (lf 729109) (lf 8264961079325340647440) (lf 729109) (lf 729109)) (node (lf 94905178124558540946620442) (lf 8265096203806836424750) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 16980353181) (lf 76974940848136) (lf 16980353181) (lf 16980353181)) (node (lf 141304359002305) (lf 9445795916415010439224) (lf 141304359002305) (lf 141304359002305))) (node (node (lf 88255274378863047984037892) (lf 7527136358968959959068) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 1153027620231151800) (lf 7896125303430559924288) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 7047274535) (lf 91268860657676) (lf 7047274535) (lf 7047274535)) (lf 3408193))) (node (node (node (lf 7453250302387237781643) (lf 1080953531236483100) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 8707709974640019669132) (lf 8855401012569777553438) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 53331750395977) (lf 137997836746760) (lf 53331750395977) (lf 53331750395977)) (node (lf 16040911023) (lf 108861718052886) (lf 16040911023) (lf 16040911023))) (node (node (lf 12013723795) (lf 17046986878) (lf 12013723795) (lf 12013723795)) (node (lf 93696104730989123407757334) (lf 8855247897879028072492) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 6510288969) (lf 1130534359494672422) (lf 6510288969) (lf 6510288969)) (node (lf 2072827) (lf 129754720993336) (lf 2072827) (lf 2072827))) (node (node (lf 1286173) (lf 9298077826646756917264) (lf 1286173) (lf 1286173)) (node (lf 9224227824150015983770) (lf 8855301945472603127860) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 1843297) (lf 82472499068936) (lf 1843297) (lf 1843297)) (node (lf 3449251) (lf 1071986461069115472) (lf 3449251) (lf 3449251))) (node (node (lf 96218610196615) (lf 116558702215196) (lf 96218610196615) (lf 96218610196615)) (node (lf 12027736542807803314182) (lf 9298167925027583557696) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 15503777959) (lf 7969732108252646506510) (lf 15503777959) (lf 15503777959)) (lf 3424597)))) (node (node (node (node (lf 1409359877) (lf 3285391) (lf 1409359877) (lf 1409359877)) (node (lf 57728185999397) (lf 6641602572536254922782) (lf 57728185999397) (lf 57728185999397)) (node (lf 57729796874249) (lf 9372081006510169096264) (lf 57729796874249) (lf 57729796874249)) (node (lf 1080992018976014504) (lf 7969669061156398088212) (lf 1080992018976014504) (lf 1080992018976014504))) (node (node (lf 918828892453707914) (lf 1134999476013858856) (lf 918828892453707914) (lf 918828892453707914)) (node (lf 1466419) (lf 6715425583125804515368) (lf 1466419) (lf 1466419)) (node (lf 64327403610133) (lf 1130493676355878932) (lf 64327403610133) (lf 64327403610133)) (node (lf 132507124990184) (lf 9003083047152732979222) (lf 132507124990184) (lf 132507124990184))) (node (node (lf 5838725143) (lf 8855148803294062952464) (lf 5838725143) (lf 5838725143)) (node (lf 9076653868811560468630) (lf 9298122878036193493036) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1810587) (lf 16846340214) (lf 1810587) (lf 1810587)) (node (lf 2089087) (lf 135254426697816) (lf 2089087) (lf 2089087))) (node (node (lf 8191210140077751713934) (lf 7895918118056491204636) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 9298023808193998979228) (lf 131953475846196) (lf 9298023808193998979228) (lf 9298023808193998979228)) (node (lf 1925351) (lf 135249057988616) (lf 1925351) (lf 1925351)) (lf 3309861))) (node (node (node (lf 11208302727) (lf 3375485) (lf 11208302727) (lf 11208302727)) (node (lf 1044936279962468488) (lf 8855247890182446678046) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 13758980235) (lf 123159530176596) (lf 13758980235) (lf 13758980235)) (node (lf 139104396091627) (lf 129752305074196) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 10671480971) (lf 864790095440904244) (lf 10671480971) (lf 10671480971)) (node (lf 93091568025198314593222676) (lf 8265042157312772997160) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 65426915254295) (lf 1130504671606538262) (lf 65426915254295) (lf 65426915254295)) (node (lf 13724904574675183108148) (lf 7969822192339821985828) (lf 13724904574675183108148) (lf 13724904574675183108148))) (node (node (lf 188437) (lf 8264925050528321617936) (lf 188437) (lf 188437)) (node (lf 864792845495992488) (lf 8855256906177794457646) (lf 864792845495992488) (lf 864792845495992488)) (node (lf 8389369933) (lf 1130538759688732742) (lf 8389369933) (lf 8389369933)) (node (lf 70927023841393) (lf 9076689898154307928120) (lf 70927023841393) (lf 70927023841393))) (node (node (lf 6510092317) (lf 95667980976156) (lf 6510092317) (lf 6510092317)) (node (lf 12819292335) (lf 117659958689846) (lf 12819292335) (lf 12819292335)) (node (lf 1908965) (lf 1071931485487497224) (lf 1908965) (lf 1908965)) (lf 3473717))) (node (node (node (lf 110512261177481) (lf 864780748316999696) (lf 110512261177481) (lf 110512261177481)) (node (lf 11068532865973856059404) (lf 9298023791147809767454) (lf 11068532865973856059404) (lf 11068532865973856059404)) (node (lf 16040681671) (lf 698139315229851656) (lf 16040681671) (lf 16040681671)) (node (lf 69826572574767) (lf 1062930883168305172) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 5435957261) (lf 13691543628) (lf 5435957261) (lf 5435957261)) (node (lf 9002839869819446395028) (lf 131952670539816) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 9076798002144061571222) (lf 11141341222) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 13798700558169410289718) (lf 140748629475366) (lf 13798700558169410289718) (lf 13798700558169410289718))) (node (node (lf 466953) (lf 7822284257551779889168) (lf 466953) (lf 466953)) (node (lf 1548443) (lf 8855446057362144362542) (lf 1548443) (lf 1548443)) (node (lf 6376054815) (lf 78074452492296) (lf 6376054815) (lf 6376054815)) (node (lf 141304224686305) (lf 1062958370958999622) (lf 141304224686305) (lf 141304224686305))) (node (node (lf 125906229469349) (lf 8855301932278463594524) (lf 125906229469349) (lf 125906229469349)) (node (lf 581699) (lf 9298077853035035983936) (lf 581699) (lf 581699)) (node (lf 7986798663) (lf 129751768203276) (lf 7986798663) (lf 7986798663)) (lf 3547567))) (node (node (node (lf 42333143965709) (lf 756694358199435294) (lf 42333143965709) (lf 42333143965709)) (node (lf 11142328850567594852390) (lf 123155906297886) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 53331750395921) (lf 1130533257969762312) (lf 53331750395921) (lf 53331750395921)) (node (lf 62129856946281) (lf 129752439291926) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 1220629) (lf 6641530507245635469328) (lf 1220629) (lf 1220629)) (node (lf 135802102669491) (lf 9297978762848117375020) (lf 135802102669491) (lf 135802102669491)) (node (lf 123709622509769) (lf 13288824902) (lf 123709622509769) (lf 123709622509769)) (node (lf 2072701) (lf 140749837434936) (lf 2072701) (lf 2072701))) (node (node (lf 121506572181645) (lf 8265105194513416765456) (lf 121506572181645) (lf 121506572181645)) (node (lf 4094074925) (lf 109963242962996) (lf 4094074925) (lf 4094074925)) (node (lf 8657838161) (lf 8707538817509052563464) (lf 8657838161) (lf 8657838161)) (node (lf 3178761) (lf 9445840970003470270552) (lf 3178761) (lf 3178761))) (node (node (lf 127004935774343) (lf 123155772080156) (lf 127004935774343) (lf 127004935774343)) (node (lf 15503794375) (lf 9372026958916594040896) (lf 15503794375) (lf 15503794375)) (node (lf 13282160193960349040712) (lf 9076536752677232869390) (lf 13282160193960349040712) (lf 13282160193960349040712)) (lf 3490135)))) (node (node (node (node (lf 1105927) (lf 3482023) (lf 1105927) (lf 1105927)) (node (lf 92919941079177) (lf 8264916051025648255006) (lf 92919941079177) (lf 92919941079177)) (node (lf 13490512009) (lf 117661435084876) (lf 13490512009) (lf 13490512009)) (node (lf 15906726091) (lf 90169885884436) (lf 15906726091) (lf 15906726091))) (node (node (lf 9961448974183116652550) (lf 900814494413422636) (lf 9961448974183116652550) (lf 9961448974183116652550)) (node (lf 16308936883) (lf 98967321215016) (lf 16308936883) (lf 16308936883)) (node (lf 119311307530389) (lf 1130504671472320532) (lf 119311307530389) (lf 119311307530389)) (node (lf 7986913395) (lf 8707610890496253411364) (lf 7986913395) (lf 7986913395))) (node (node (lf 118208171532435) (lf 7084306408210998558736) (lf 118208171532435) (lf 118208171532435)) (node (lf 3825655861) (lf 9371954890327439704108) (lf 3825655861) (lf 3825655861)) (node (lf 1826971) (lf 138001057972280) (lf 1826971) (lf 1826971)) (node (lf 115457138711704186634616894) (lf 134155988795496) (lf 115457138711704186634616894) (lf 115457138711704186634616894))) (node (node (lf 6509813789) (lf 9297870667660967264284) (lf 6509813789) (lf 6509813789)) (node (lf 4362592287) (lf 7527136373262611120182) (lf 4362592287) (lf 4362592287)) (node (lf 1925283) (lf 8560117987306438590472) (lf 1925283) (lf 1925283)) (lf 3309863))) (node (node (node (lf 13355835527) (lf 3473789) (lf 13355835527) (lf 13355835527)) (node (lf 11745468587) (lf 7527091324072197799966) (lf 11745468587) (lf 11745468587)) (node (lf 1679437) (lf 139652339056726) (lf 1679437) (lf 1679437)) (node (lf 139104396091597) (lf 7305739396888977145876) (lf 139104396091597) (lf 139104396091597))) (node (node (lf 11745222791) (lf 1135006073083625524) (lf 11745222791) (lf 11745222791)) (node (lf 99517816152213) (lf 7896125290236420390952) (lf 99517816152213) (lf 99517816152213)) (node (lf 135804250415315) (lf 1130537656955863062) (lf 135804250415315) (lf 135804250415315)) (node (lf 139104664461525) (lf 9002983975657512042532) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 188425) (lf 7084360451406527102992) (lf 188425) (lf 188425)) (node (lf 105565532881064) (lf 7896071250339426730030) (lf 105565532881064) (lf 105565532881064)) (node (lf 15101305037) (lf 138004547862608) (lf 15101305037) (lf 15101305037)) (node (lf 70927023743041) (lf 1071957873766563896) (lf 70927023743041) (lf 70927023743041))) (node (node (lf 6510092305) (lf 98966515908636) (lf 6510092305) (lf 6510092305)) (node (lf 17114325167) (lf 9298167919530025418806) (lf 17114325167) (lf 17114325167)) (node (lf 15906676901) (lf 8707836055084459556872) (lf 15906676901) (lf 15906676901)) (lf 3424567))) (node (node (node (lf 109962438189190) (lf 756694358065217564) (lf 109962438189190) (lf 109962438189190)) (node (lf 130303739125925) (lf 7822338308443889827870) (lf 130303739125925) (lf 130303739125925)) (node (lf 16040648847) (lf 747682759421771784) (lf 16040648847) (lf 16040648847)) (node (lf 140203907735783) (lf 9003074038853966594068) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 79724123619464) (lf 14362632278) (lf 79724123619464) (lf 79724123619464)) (node (lf 31339772698647) (lf 9372080988917983051816) (lf 31339772698647) (lf 31339772698647)) (node (lf 1777753) (lf 1130512369261789222) (lf 1777753) (lf 1777753)) (node (lf 1144050111280365782) (lf 1062940778772955174) (lf 1144050111280365782) (lf 1144050111280365782))) (node (node (lf 10330573028832359645192) (lf 9298023783451228373008) (lf 10330573028832359645192) (lf 10330573028832359645192)) (node (lf 1564827) (lf 131953073193006) (lf 1564827) (lf 1564827)) (node (lf 17114603743) (lf 6789068426640514777096) (lf 17114603743) (lf 17114603743)) (node (lf 1157564759124345056) (lf 8707908146763358076998) (lf 1157564759124345056) (lf 1157564759124345056))) (node (node (lf 1026915284316102818) (lf 109961632350236) (lf 1026915284316102818) (lf 1026915284316102818)) (node (lf 15369674957) (lf 116561118134336) (lf 15369674957) (lf 15369674957)) (node (lf 16577798375) (lf 6051198666989325418510) (lf 16577798375) (lf 16577798375)) (lf 3260743))) (node (node (node (lf 95117487743115) (lf 918823944785068062) (lf 95117487743115) (lf 95117487743115)) (node (lf 96218744414351) (lf 9298239963929923944478) (lf 96218744414351) (lf 96218744414351)) (node (lf 12396644407632368042000) (lf 747682759690207244) (lf 12396644407632368042000) (lf 12396644407632368042000)) (node (lf 70926084202577) (lf 140747555733526) (lf 70926084202577) (lf 70926084202577))) (node (node (lf 46732801187861) (lf 8264843985735028801552) (lf 46732801187861) (lf 46732801187861)) (node (lf 101717107859607) (lf 8855301941074556616748) (lf 101717107859607) (lf 101717107859607)) (node (lf 123159866687688) (lf 14496784472) (lf 123159866687688) (lf 123159866687688)) (node (lf 114852675792889672658288700) (lf 134153707094086) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 990878240020267148) (lf 9298167898639304491024) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 8389107757) (lf 8265060178308352278580) (lf 8389107757) (lf 8389107757)) (node (lf 1153045214564942040) (lf 8707601867903835865096) (lf 1153045214564942040) (lf 1153045214564942040)) (lf 3326217)) (node (node (lf 8486322024707362447522) (lf 9298239962830412316700) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 15503909063) (lf 112163608428616) (lf 15503909063) (lf 15503909063)) (node (lf 13282160193960348811304) (lf 127552879132686) (lf 13282160193960348811304) (lf 13282160193960348811304)) (lf 3375457))))) (node (node (node (node (node (lf 1204359) (lf 3195235) (lf 1204359) (lf 1204359)) (node (lf 31338833174565) (lf 7084306415907579953182) (lf 31338833174565) (lf 31338833174565)) (node (lf 57729796874311) (lf 123158724870216) (lf 57729796874311) (lf 57729796874311)) (node (lf 128108474212521) (lf 972855590743834638) (lf 128108474212521) (lf 128108474212521))) (node (node (lf 95118293082253) (lf 774711505823563816) (lf 95118293082253) (lf 95118293082253)) (node (lf 131403384938639) (lf 7527046293573482151976) (lf 131403384938639) (lf 131403384938639)) (node (lf 16309199059) (lf 1130531059214909452) (lf 16309199059) (lf 16309199059)) (node (lf 13577380161132323242088) (lf 9445561710542689075222) (lf 13577380161132323242088) (lf 13577380161132323242088))) (node (node (lf 116558702747794) (lf 6198817656675055681552) (lf 116558702747794) (lf 116558702747794)) (node (lf 105015642742935) (lf 7896125292435443646508) (lf 105015642742935) (lf 105015642742935)) (node (lf 680011) (lf 15838699628) (lf 680011) (lf 680011)) (node (lf 141304224653533) (lf 15972810832) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 2080563215) (lf 6198817663272125448220) (lf 2080563215) (lf 2080563215)) (node (lf 16980123837) (lf 116560312827956) (lf 16980123837) (lf 16980123837)) (node (lf 140752589652184) (lf 101164197019656) (lf 140752589652184) (lf 140752589652184)) (lf 3490077))) (node (node (node (lf 2617368583) (lf 3211639) (lf 2617368583) (lf 2617368583)) (node (lf 128105521160357) (lf 7527055295275178770462) (lf 128105521160357) (lf 128105521160357)) (node (lf 14564270217) (lf 131955086458956) (lf 14564270217) (lf 14564270217)) (node (lf 1941613) (lf 9002749779680795328532) (lf 1941613) (lf 1941613))) (node (node (lf 87420906365063) (lf 864786796906020910) (lf 87420906365063) (lf 87420906365063)) (node (lf 1482805) (lf 100066832859176) (lf 1482805) (lf 1482805)) (node (lf 134704738771093) (lf 1098963531162615828) (lf 134704738771093) (lf 134704738771093)) (node (lf 16577880243) (lf 127554355527716) (lf 16577880243) (lf 16577880243))) (node (node (lf 118209782145159) (lf 7527046280379342618640) (lf 118209782145159) (lf 118209782145159)) (node (lf 4362543157) (lf 9372080991117006307372) (lf 4362543157) (lf 4362543157)) (node (lf 1663131) (lf 1130538758749208632) (lf 1663131) (lf 1663131)) (node (lf 141304358887615) (lf 135255768875116) (lf 141304358887615) (lf 141304358887615))) (node (node (lf 6509813777) (lf 7084324429206577840156) (lf 6509813777) (lf 6509813777)) (node (lf 4228243487) (lf 109963377180726) (lf 4228243487) (lf 4228243487)) (node (lf 7852597349) (lf 7969885227341442498568) (lf 7852597349) (lf 7852597349)) (lf 3457325))) (node (node (node (lf 2751602697) (lf 3408255) (lf 2751602697) (lf 2751602697)) (node (lf 8633859947400709554314) (lf 7379562407478526738462) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 12249124504285802504204) (lf 139653010145376) (lf 12249124504285802504204) (lf 12249124504285802504204)) (node (lf 9298240007368016167116) (lf 9076626827968315326484) (lf 9298240007368016167116) (lf 9298240007368016167116))) (node (node (lf 1140973581) (lf 1080969474624847936) (lf 1140973581) (lf 1140973581)) (node (lf 134702591025317) (lf 8265105207707556298792) (lf 134702591025317) (lf 134702591025317)) (node (lf 119311441649815) (lf 1130504672546062372) (lf 119311441649815) (lf 119311441649815)) (node (lf 1135041812513849524) (lf 11140726822) (lf 1135041812513849524) (lf 1135041812513849524))) (node (node (lf 5973155863) (lf 98965710602256) (lf 5973155863) (lf 5973155863)) (node (lf 516147) (lf 7822338317239982850094) (lf 516147) (lf 516147)) (node (lf 14832803997) (lf 1130533264412213352) (lf 14832803997) (lf 14832803997)) (node (lf 70926084087873) (lf 8781695115361749106744) (lf 70926084087873) (lf 70926084087873))) (node (node (lf 1400995) (lf 100066027552796) (lf 1400995) (lf 1400995)) (node (lf 141300197728441) (lf 139650191573046) (lf 141300197728441) (lf 141300197728441)) (node (lf 7449944167) (lf 9003074032256896827400) (lf 7449944167) (lf 7449944167)) (lf 3522875))) (node (node (node (lf 13624254603) (lf 900809546141335580) (lf 13624254603) (lf 13624254603)) (node (lf 1062952877763674276) (lf 9298077834343338311710) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 130856783528078) (lf 891797947497889800) (lf 130856783528078) (lf 130856783528078)) (node (lf 16175194287) (lf 9002749780780306956310) (lf 16175194287) (lf 16175194287))) (node (node (lf 10134659219) (lf 16107462768) (lf 10134659219) (lf 10134659219)) (node (lf 93694038668630720082395158) (lf 7822230229749414133804) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 53332287332425) (lf 1044926383417786406) (lf 53332287332425) (lf 53332287332425)) (node (lf 9372058511608756486326) (lf 12348686392) (lf 9372058511608756486326) (lf 9372058511608756486326))) (node (node (lf 1302683) (lf 8265060158517142978576) (lf 1302683) (lf 1302683)) (node (lf 1400987) (lf 100067638165556) (lf 1400987) (lf 1400987)) (node (lf 2089183) (lf 8707529810309797806088) (lf 2089183) (lf 2089183)) (node (lf 1157563658807279808) (lf 1108004263508508752) (lf 1157563658807279808) (lf 1157563658807279808))) (node (node (lf 88859811084653856798556166) (lf 9298077833243826683932) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 15302557900) (lf 9371909865326282195008) (lf 15302557900) (lf 15302557900)) (node (lf 16040911015) (lf 90169483231246) (lf 16040911015) (lf 16040911015)) (lf 3178833)))) (node (node (node (node (lf 1335443) (lf 3309929) (lf 1335443) (lf 1335443)) (node (lf 57728185999399) (lf 8855193846986918133790) (lf 57728185999399) (lf 57728185999399)) (node (lf 57729259986953) (lf 9298239987019668127816) (lf 57729259986953) (lf 57729259986953)) (node (lf 8855486620552901755048) (lf 6789077440436839301140) (lf 8855486620552901755048) (lf 8855486620552901755048))) (node (node (lf 774704907479523466) (lf 1008898686447255592) (lf 774704907479523466) (lf 774704907479523466)) (node (lf 1071952929991475342) (lf 9297933724652820332584) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 16309182611) (lf 16845488142) (lf 16309182611) (lf 16309182611)) (node (lf 141303419363565) (lf 9076770944255903072278) (lf 141303419363565) (lf 141303419363565))) (node (node (lf 1237015) (lf 7084261372214724771856) (lf 1237015) (lf 1237015)) (node (lf 9076653869361651925142) (lf 8265096202707324796972) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1810643) (lf 16375832692) (lf 1810643) (lf 1810643)) (node (lf 9445872513900345000124) (lf 127557845188696) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 999886538786652302) (lf 7084261378811794538524) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 12684992669) (lf 123157382692916) (lf 12684992669) (lf 12684992669)) (node (lf 1925349) (lf 129751499767816) (lf 1925349) (lf 1925349)) (lf 3178789))) (node (node (node (lf 4765048839) (lf 3449251) (lf 4765048839) (lf 4765048839)) (node (lf 1044936279962468516) (lf 7527082316872943042590) (lf 1044936279962468516) (lf 1044936279962468516)) (node (lf 1663051) (lf 139651667968076) (lf 1663051) (lf 1663051)) (node (lf 62129722466349) (lf 9932767252) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 10671497359) (lf 11678277678) (lf 10671497359) (lf 10671497359)) (node (lf 64324987297813) (lf 9298023796645367906344) (lf 64324987297813) (lf 64324987297813)) (node (lf 1761367) (lf 1130494776001740822) (lf 1761367) (lf 1761367)) (node (lf 68727329415221) (lf 135250937036836) (lf 68727329415221) (lf 68727329415221))) (node (node (lf 963870385950048390) (lf 9297933711458680799248) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 101717107974313) (lf 7084369475098456277038) (lf 101717107974313) (lf 101717107974313)) (node (lf 8389402717) (lf 1044943975603830854) (lf 8389402717) (lf 8389402717)) (node (lf 9445881521099197104318) (lf 135256305746036) (lf 9445881521099197104318) (lf 9445881521099197104318))) (node (node (lf 794653) (lf 94568469331996) (lf 794653) (lf 794653)) (node (lf 12953575599) (lf 8265096208204882935862) (lf 12953575599) (lf 12953575599)) (node (lf 7852564517) (lf 972852292208951304) (lf 7852564517) (lf 7852564517)) (lf 3375413))) (node (node (node (lf 92918464454791) (lf 3539327) (lf 92918464454791) (lf 92918464454791)) (node (lf 59926403915789) (lf 8265006123018195828766) (lf 59926403915789) (lf 59926403915789)) (node (lf 14832738445) (lf 9372081028500401651824) (lf 14832738445) (lf 14832738445)) (node (lf 9298226494919463764140) (lf 8707754996888236507156) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 5435957263) (lf 1080973869248479299) (lf 5435957263) (lf 5435957263)) (node (lf 6936804533563976614036) (lf 123156577386536) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 135804116066455) (lf 1044925283906158628) (lf 135804116066455) (lf 135804116066455)) (node (lf 2023543) (lf 130853024677926) (lf 2023543) (lf 2023543))) (node (node (lf 3825377289) (lf 100065222246416) (lf 3825377289) (lf 3825377289)) (node (lf 1564861) (lf 116559910174766) (lf 1564861) (lf 1564861)) (node (lf 6510338135) (lf 7305541231908302716936) (lf 6510338135) (lf 6510338135)) (node (lf 141304358904033) (lf 9445831945212029468728) (lf 141304358904033) (lf 141304358904033))) (node (node (lf 88255274414891845003001860) (lf 7822284264148849655836) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 140750441922748) (lf 8265060184905422045248) (lf 140750441922748) (lf 140750441922748)) (node (lf 7986864231) (lf 6789149493632830849036) (lf 7986864231) (lf 7986864231)) (lf 3440961))) (node (node (node (lf 1155085) (lf 10940022812) (lf 1155085) (lf 1155085)) (node (lf 1062952877763625100) (lf 117658348077086) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 62127843418185) (lf 1130522262853320712) (lf 62127843418185) (lf 62127843418185)) (node (lf 17114718383) (lf 10066984982) (lf 17114718383) (lf 17114718383))) (node (node (lf 14161207443) (lf 5829873768000938803216) (lf 14161207443) (lf 14161207443)) (node (lf 93696104730988573316399126) (lf 98967589650476) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 12691792317210438565960) (lf 1130537658029604902) (lf 12691792317210438565960) (lf 12691792317210438565960)) (node (lf 2089211) (lf 130854232637496) (lf 2089211) (lf 2089211))) (node (node (lf 1946329101) (lf 8265096187314162008080) (lf 1946329101) (lf 1946329101)) (node (lf 1548349) (lf 105565196386356) (lf 1548349) (lf 1548349)) (node (lf 70925010280529) (lf 6789077433839769534472) (lf 70925010280529) (lf 70925010280529)) (node (lf 3482023) (lf 1099008059235991632) (lf 3482023) (lf 3482023))) (node (node (lf 127005338443943) (lf 8265105201110486532124) (lf 127005338443943) (lf 127005338443943)) (node (lf 98531217821732469624815622) (lf 9371954901322555981888) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 9076870068535266164902) (lf 8560027918612425900046) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 3490133)))) (node (node (node (node (lf 2483101701) (lf 3375473) (lf 2483101701) (lf 2483101701)) (node (lf 57727112224777) (lf 7084324430306089467934) (lf 57727112224777) (lf 57727112224777)) (node (lf 57730333745161) (lf 8265096220299510841420) (lf 57730333745161) (lf 57730333745161)) (node (lf 1925227) (lf 8559964871516177481748) (lf 1925227) (lf 1925227))) (node (node (lf 918828892453732493) (lf 1144006675268616232) (lf 918828892453732493) (lf 918828892453732493)) (node (lf 3691421747) (lf 7379508369780556333096) (lf 3691421747) (lf 3691421747)) (node (lf 12544200349672429731860) (lf 1130494775867523092) (lf 12544200349672429731860) (lf 12544200349672429731860)) (node (lf 140753663541484) (lf 9076897045045469675542) (lf 140753663541484) (lf 140753663541484))) (node (node (lf 5838921751) (lf 86871082516496) (lf 5838921751) (lf 5838921751)) (node (lf 1515577) (lf 8855446056262632734764) (lf 1515577) (lf 1515577)) (node (lf 1827027) (lf 17181139072) (lf 1827027) (lf 1827027)) (node (lf 70927023792239) (lf 140751984918616) (lf 70927023792239) (lf 70927023792239))) (node (node (lf 253981) (lf 8264852999531353325596) (lf 253981) (lf 253981)) (node (lf 1564735) (lf 9298239976024551850036) (lf 1564735) (lf 1564735)) (node (lf 1990887) (lf 140746616209416) (lf 1990887) (lf 1990887)) (lf 3162407))) (node (node (node (lf 13355786375) (lf 3391869) (lf 13355786375) (lf 13355786375)) (node (lf 1044936279962452104) (lf 98966650126366) (lf 1044936279962452104) (lf 1044936279962452104)) (node (lf 1925323) (lf 131955623329876) (lf 1925323) (lf 1925323)) (node (lf 132507057873069) (lf 130851816718356) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 11745222795) (lf 1008905283517022260) (lf 11745222795) (lf 11745222795)) (node (lf 101716973740197) (lf 8855337967672552390696) (lf 101716973740197) (lf 101716973740197)) (node (lf 65426780905495) (lf 1130512368188047382) (lf 65426780905495) (lf 65426780905495)) (node (lf 139104664576213) (lf 8560118002699601379364) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 1543675913) (lf 8855220860888101011472) (lf 1543675913) (lf 1543675913)) (node (lf 105565532897460) (lf 100067235512366) (lf 105565532897460) (lf 105565532897460)) (node (lf 6241755165) (lf 138003205521488) (lf 6241755165) (lf 6241755165)) (node (lf 70927023841377) (lf 9445624779629170049080) (lf 70927023841377) (lf 70927023841377))) (node (node (lf 532497) (lf 6715425576528734748700) (lf 532497) (lf 532497)) (node (lf 12819292319) (lf 9298122883533751631926) (lf 12819292319) (lf 12819292319)) (node (lf 15638241445) (lf 1098953083654373384) (lf 15638241445) (lf 15638241445)) (lf 3506485))) (node (node (node (lf 92368641532038) (lf 10939924496) (lf 92368641532038) (lf 92368641532038)) (node (lf 90673421238057828838834188) (lf 9371810767442782191646) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 13624729743) (lf 698140414741495816) (lf 13624729743) (lf 13624729743)) (node (lf 140203907735787) (lf 8707836061681529323540) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 5435957257) (lf 1135019267223158860) (lf 5435957257) (lf 5435957257)) (node (lf 9002857884217955877012) (lf 9298239969427482083368) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 9076770979996205891734) (lf 16845684774) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 140204310421719) (lf 8707691956389057855526) (lf 140204310421719) (lf 140204310421719))) (node (node (lf 729097) (lf 8265006115321614434320) (lf 729097) (lf 729097)) (node (lf 2056381) (lf 123156980039726) (lf 2056381) (lf 2056381)) (node (lf 8523603999) (lf 8707502788712033533960) (lf 8523603999) (lf 8523603999)) (node (lf 141304224686273) (lf 1098987168514834502) (lf 141304224686273) (lf 141304224686273))) (node (node (lf 125906229502117) (lf 105563585773596) (lf 125906229502117) (lf 125906229502117)) (node (lf 14295867593) (lf 9371864829330008408128) (lf 14295867593) (lf 14295867593)) (node (lf 7986798631) (lf 134149814779916) (lf 7986798631) (lf 7986798631)) (lf 3162439))) (node (node (node (lf 42334217707533) (lf 810737553727979550) (lf 42334217707533) (lf 42334217707533)) (node (lf 11142328842320922066958) (lf 9298167906335885885470) (lf 11142328842320922066958) (lf 11142328842320922066958)) (node (lf 62127843418129) (lf 1130537656016338952) (lf 62127843418129) (lf 62127843418129)) (node (lf 62129856946257) (lf 130851950936086) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 3557007381) (lf 7379400270195359711248) (lf 3557007381) (lf 3557007381)) (node (lf 105015777091751) (lf 7527136367765052981292) (lf 105015777091751) (lf 105015777091751)) (node (lf 123709622493385) (lf 16845946950) (lf 123709622493385) (lf 123709622493385)) (node (lf 70926889558125) (lf 13288210502) (lf 70926889558125) (lf 70926889558125))) (node (node (lf 121508719730837) (lf 117657408552976) (lf 121508719730837) (lf 121508719730837)) (node (lf 4094074909) (lf 9371846808334429126708) (lf 4094074909) (lf 4094074909)) (node (lf 106390194929471084095537232) (lf 9002686722688942260232) (lf 106390194929471084095537232) (lf 106390194929471084095537232)) (node (lf 3211529) (lf 8781713156148537688168) (lf 3211529) (lf 3211529))) (node (node (lf 100617059360903) (lf 9298167905236374257692) (lf 100617059360903) (lf 100617059360903)) (node (lf 13490512007) (lf 138551351017536) (lf 13490512007) (lf 13490512007)) (node (lf 13282160193960349040680) (lf 101164599672846) (lf 13282160193960349040680) (lf 13282160193960349040680)) (lf 3277145)))) (node (node (node (node (lf 1006706695) (lf 3506545) (lf 1006706695) (lf 1006706695)) (node (lf 128104447402149) (lf 8855211861385427648542) (lf 128104447402149) (lf 128104447402149)) (node (lf 128107668906183) (lf 8855446073854818779212) (lf 128107668906183) (lf 128107668906183)) (node (lf 15906726059) (lf 6789140490831622602772) (lf 15906726059) (lf 15906726059))) (node (node (lf 9961448981879765196806) (lf 918828892922937388) (lf 9961448981879765196806) (lf 9961448981879765196806)) (node (lf 12282388627) (lf 9371756729744811786280) (lf 12282388627) (lf 12282388627)) (node (lf 14295916693) (lf 1130512368053829652) (lf 14295916693) (lf 14295916693)) (node (lf 16577896691) (lf 101166076067876) (lf 16577896691) (lf 16577896691))) (node (node (lf 118209782145171) (lf 7822176171160722800656) (lf 118209782145171) (lf 118209782145171)) (node (lf 35737953558569) (lf 131952938975276) (lf 35737953558569) (lf 35737953558569)) (node (lf 1728715) (lf 1130522266074546232) (lf 1728715) (lf 1728715)) (node (lf 115457138711704186097745982) (lf 135255500439656) (lf 115457138711704186097745982) (lf 115457138711704186097745982))) (node (node (lf 253969) (lf 7084306414808068325404) (lf 253969) (lf 253969)) (node (lf 8523358271) (lf 8265006136212335362102) (lf 8523358271) (lf 8523358271)) (node (lf 1990819) (lf 8707691939896383438856) (lf 1990819) (lf 1990819)) (lf 3326247))) (node (node (node (lf 11208417415) (lf 3506557) (lf 11208417415) (lf 11208417415)) (node (lf 11611234443) (lf 7822239229252087496734) (lf 11611234443) (lf 11611234443)) (node (lf 59928820162573) (lf 131956428636256) (lf 59928820162573) (lf 59928820162573)) (node (lf 139104396091565) (lf 828743700665794580) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 11745353871) (lf 864791194952532022) (lf 11745353871) (lf 11745353871)) (node (lf 134702322573461) (lf 8265060171711282511912) (lf 134702322573461) (lf 134702322573461)) (node (lf 119311441748119) (lf 1130538756467507222) (lf 119311441748119) (lf 119311441748119)) (node (lf 139104664461493) (lf 8707908128071660404772) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 466967) (lf 7527082309176361648144) (lf 466967) (lf 466967)) (node (lf 516157) (lf 8265006131814288850990) (lf 516157) (lf 516157)) (node (lf 16980386013) (lf 138005219033168) (lf 16980386013) (lf 16980386013)) (node (lf 70927023611969) (lf 1098979471933440056) (lf 70927023611969) (lf 70927023611969))) (node (node (lf 303139) (lf 7084369465202851627036) (lf 303139) (lf 303139)) (node (lf 17114325151) (lf 9371954895824997842998) (lf 17114325151) (lf 17114325151)) (node (lf 2007269) (lf 9002983960264349253640) (lf 2007269) (lf 2007269)) (lf 3359035))) (node (node (node (lf 109962438246537) (lf 774708756574732316) (lf 109962438246537) (lf 109962438246537)) (node (lf 130303739125901) (lf 7896125284738862252062) (lf 130303739125901) (lf 130303739125901)) (node (lf 16040845455) (lf 1130494775062216712) (lf 16040845455) (lf 16040845455)) (node (lf 16175194343) (lf 9003083046053221351444) (lf 16175194343) (lf 16175194343))) (node (node (lf 79724123619464) (lf 1080987066810892384) (lf 79724123619464) (lf 79724123619464)) (node (lf 65424767508519) (lf 7822203208151649861676) (lf 65424767508519) (lf 65424767508519)) (node (lf 53332287348821) (lf 91269867634726) (lf 53332287348821) (lf 53332287348821)) (node (lf 1144050111280365750) (lf 1098969576328790054) (lf 1144050111280365750) (lf 1144050111280365750))) (node (node (lf 1269787) (lf 8265042144118633463824) (lf 1269787) (lf 1269787)) (node (lf 2056383) (lf 139649654702126) (lf 2056383) (lf 2056383)) (node (lf 15101321375) (lf 7305577260705321746440) (lf 15101321375) (lf 15101321375)) (node (lf 1157564759124345024) (lf 9003056051943247773766) (lf 1157564759124345024) (lf 1157564759124345024))) (node (node (lf 1026919682362613922) (lf 7822338307344378200092) (lf 1026919682362613922) (lf 1026919682362613922)) (node (lf 125358554317000) (lf 9371900858127027437632) (lf 125358554317000) (lf 125358554317000)) (node (lf 15638257863) (lf 81373390077966) (lf 15638257863) (lf 15638257863)) (lf 3293511))) (node (node (node (lf 112709673787531) (lf 1008895937332641822) (lf 112709673787531) (lf 112709673787531)) (node (lf 131403384971431) (lf 9372026940224896368670) (lf 131403384971431) (lf 131403384971431)) (node (lf 12396716465226405969936) (lf 1130494775330652172) (lf 12396716465226405969936) (lf 12396716465226405969936)) (node (lf 70926084186217) (lf 828744800177422358) (lf 70926084186217) (lf 70926084186217))) (node (node (lf 99516339626131) (lf 8855139796094808195088) (lf 99516339626131) (lf 99516339626131)) (node (lf 135802102669479) (lf 105564659515436) (lf 135802102669479) (lf 135802102669479)) (node (lf 123159866671304) (lf 16846094424) (lf 123159866671304) (lf 123159866671304)) (node (lf 114852675792889672121417788) (lf 135253218738246) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 990895282651873428) (lf 131951059927056) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 8389107741) (lf 8855355988668131672116) (lf 8389107741) (lf 8389107741)) (node (lf 123709958095064) (lf 9002749773083725561864) (lf 123709958095064) (lf 123709958095064)) (lf 3244303)) (node (node (lf 8486285992611741450374) (lf 9372026939125384740892) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 14430036103) (lf 9298077857433082495048) (lf 14430036103) (lf 14430036103)) (node (lf 13282160193960214593576) (lf 130851414065166) (lf 13282160193960214593576) (lf 13282160193960214593576)) (lf 3408225))))))
set_option maxRecDepth 524288 in
private def p30306 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x3e042248fbb0706208481183c9044a418c1328fe706d2071c11f9073047a1c9438350238e4e0ebc3384821884e1acc7f585bb07ce3e047dd84491f5a100c02a805308521074144868f10420d748284821870620841e44fbb931e38046f2c55f0afd263e0db819f0356263a410c22520c61664213805300aa09941b4823f20e608f4383872508be4162383d0530a5203040778de48d67100c02a80530852107421382890d1e16ec102849307ae191c37a86ed0e0e1c2441085990bce3eec83182650d6608bc1ad902308be11648294fbb8e121c1c376842700a608940e8825d205a0f247dd816909120db407484ac9f7700440b58fbb020a12b428b857f1c0140b6376835d1f7640b408284ad0a2e41fe2bf907d837241d60d589f4a05b0d7424484ad01ce41f46f2d07b1bca403e0638dd090431c2438386ed0d1e409c41081c303a209742d08487205a12b47dd810501d20db43938671075e38060dc900e9043418c132836106b6071c83985a1091241d435542898d1e16ec102845104c2098c12f83e70c8e1bd437687030e0e2084393907f204e19c41448e00a0ff124c2cc86b300c60244008810102fd2086701849310423ecc1b686b320ee381e03180909c0705ac0b280909c0308141f384930d661c9c33883af0ec9379670381411bc937f624386aa90433ecc1b685a105460a743549077020a12b2359c5c50bc637f46fc8f0b1e023a8c7848ef700521a7425885af07aa0fbc35987d990421f626fec0cf1bce37f47018e010b5e1a742fd86b3101620864198820a0fb117c22c8528a0f7033c06a8dc8a0f30ae40825077810205fc0748010a0eb1c8c35390290ce141ce0e3823f002140b629385230a3a0d9c1b1835d02d605a481687230d554136012904ca0e33e1c082506f85be07a2836c3af079141ae05580e28ed31da43eb83eca0d317641f6c3d507d9208e1ea802f07dd1e4e3c988151045419e14c836ca0cb1d9c3af87250afd418e1aa836704c941860e285e70b41417e39383c50ebd41767ca8774a0b703bc25f8490a0a30d7c82850598eba3f9c2f290578ab6118a82ac2210bce00d40ff50518e4e1d742ad9050a0a714a480c80ef0066004402b823f044a0992828c5290afe126c820504f9f2a20223f3d0370fcd41361ea83ed209701343eb88310ee9412620a840718d1411e11e828a9a47348c1548ca89fcf1d7c33883831fcd41160188462a08720ec3f6c82f0fd9410621383e4a07f168437886a50a5140f62ed860ca0770e6c1e1503987aa0faa81bc8310fad40d60df81cc9323272c0d08990a06700cc02c503181a2035c6e84e0f829204f40aa8e0e992300c462bc03708c51be637486f898ab324462b813518a932460a4813d19211bee37483790df540be2ed860aa05b165c2cf8671002202f4145902b8086118a812c6f1204940a611e836ca04f156c2bf50258d4214a2811c23d00d20302810c6c10e1d407e0738106a03b15ac1df872e8d7b1bbc2b186db0e591ade35e86b70b41406e1be86310dfd40660b381908a03186c80644478aba4062221c4430a02111a40cc5350c56206280cc6ef0ea6405e1d9872ea02b14542868192a027067c4cc5011987e310e39a8c4697d3310c5f78be90e6a2fb2621d01118861ce462050118e7a1d0c624500f835606dc4e947118a921c42806c6ed0e1e1c4434f85b90b410f4e0e185c1058e08940ef43d187a60d3c1e8500b9f121ff2804c1650206040419b8339078a0f1c02980110a8e0604803c12f00c606323c0c82f0f0140161de8730a00716d41ef5001838a0bf411182009fff16a40e64ffd894e13e27fdc5b30c193fe62a184529fef0a641864ff5801604aa7f9c07513ca01dc4d74ff181ce04ba398c6ef0e613fbe0e180109fdb12142944feb8b7611341f34fe98a8614a27f3c23d04c93f962e183e28f2320cc3c84fe381d20db2036c16b00d91fde40a87f69e57171c2e48f2a9fc31bbc10185e70bd61cc27efc5eb04013f760e282029fb703b40944fd981ce04a23c3c5410f0d3f5e08080109fab08f41484fd38cde119a7e8c56902ce02fc0c94fc382ca3f0a7e7c6ef0ace19bc3974fcd838a17b41014fcb870a0f3a7e4c38307953f1e1c383ce9f8305947e04fc58dda1c423fac5ed04011fc642287f08f4720e43d147f3900a1fd23b6c76d0fe53ef60b28fbc9f87152c7e0c38503013efe1c18fb09f03152c7c04fbd8a9a3eee1c981809f73186c3244817902e1a22421c7b3105e20ea40dc5dd0c1518562c686de8c27184c2c68614902f210c42288168edf1dbc40d4fa386f63e8a7dbcf8910693ed61c183c89f67071c0e4836c9f6308f41354faf886a14a27d6c6ed072219143894fab9f3a0f0a7d4c1d1071209927d3c0ef03211ec641c87b09f4b120c25c4fa38a7218b437f4fa185323e7e11e838906d93e7641b87cc91ef06b40db88f69f3706040be838b02113e662df83e49f2f1e3c7cac8310f2d1f4e42783c30ee71dcc3e94f938e3e212c3d6c81d0f593e4613c88170f5321143d44f8f81ce00427c6c16703253e2e24284ac90331a2437f8819106f20e441b478b908a1e2a7c4c84510853e1e1998f8587020f227c1c38904cd3e060b2808d0f0f0e3c0c047718ee21e1a03acf81161601d44964f8180e601e44b5417f82ca05fa7bfc62506ce14a27bec43708c1) (ReplayFast.packedGroup 6 0xbd41b64191a13a0a241e2875306623cec0b38de50abe064428785130e0e3ecc2c8858d0b1e1b7c268812f001603b41b68fd1048d427684c83c907623cea84cd08f1f51425e0cf81b710f142061da830aa0ff039c095507b8ce2118283bc58d1e7b163c3384f3ba0ee409a79ccf391e7a19d479d50778a82420a7dcc51b08c53e4e13c86eb1f2520463e488108dcb16ec7dc41cd837e006412781cc83031b94832907d02ce05ec0c0850d0a8e3bdc0b383b11f0e064482cc0e70211403e83d900f1bf11b9682c86e4a0c7186c32750599dee0ec4832500980c603027ddc5610a511b960ba8427083a014c02a86e50b7611441f38093012e151c006806502fe040c77b83cf07920cc47dd900920c940b603180928dcb1b941e78ef68dcb1b947008fe72126401c81680930022112c227907ea05b401c0b2808300c642040c9850d0ad61c4c3b050078dde1bb43b046e59f0e0f2419886e51f7641f48328165200e024c1eb844f02fe042407380e920c5401e00590069f7741f40b28fbb205a4164084817f0a1e144c2688fb306da1a9c152505987ae121404984d300c6064c094502d82ca145c286851b0aca05fc7d9836d1fb20a9435384d69f770594005848d0126113c0bf80e701d2134c28d836c8dcb0d9c1b481c700ca0044049808f0896113c0bf80eb0a5215a483246e18dc2165c3724e079e0a3c1c33a8f0282eb109c20e842900a601540ba8fbb070640b484b83b1079e0f24112833120ee19cc83e90991c0e099c1b4907320a6416283fc5691f4d41de1c183b1079e41dc703909920f941de34a826706d241cc8299059035606e44f94fa782ce3e9c29450599f0242040b3817f0e26039c3ae856b03211c9608087249c0f059c2dd845104be0f9c703854720fe416483b4e0782ce0244703800b031a064c2b2812ea0ff059c2a3817f20ee127c080859f0b323ecc36f907ea137067c0dc8a72a1333e040b2817b030212a47f583e70b8609ba84bd02d20c9080e0e285eb040541960dc9064a05b3eec2138055205a425629e9026a02706ac809502d870640b48135091875e3f52841c19f0356266a816c5410a761c1c7f585c32059414e286826c9f77109c77b8175083a1ca62ad857f04db14442304175884e014c0ba859d0b1e09b43948e0102ca3e041c783e70a8e06040bf80811fad1ca6383857f1f7614747c0838f0f0e02040bf8fd707cd09b60ba861b0c46163c21380530706099c135826d20fa409c383c53b0a7a0f9a136c08120a505d6213841d00a605d4144826d0bc61c1c1c183d10b0a0f3c11283310766099c13286df20fa1144040859f0d3e420c0084707851238047f3909302ca3e041c790810e520d841ad823f20e64244829850d0e0e15340c880e705ae06e40db8b6b17b241448434729871e3e0439487071fd620861f385c304cd1ca61c78f81210205942f1818102fe41dc04083b70e52004407380eb210615a426986e684db109c0ba828900a609b48488820a12706e40db88c4a1230d6c1a9836720e616147008fe702fe039c2b481909043109c14488211ded41fe28d84d1025e064283bc165071e0604040817f002241dc073906386da146c0c84ef7837206dc5f54821884e0a24029838307a2089413382650b7611441f3907d02fe020408080110b0f06e4470426d884e05d4144842900a6161c8318e010e0e208477b838f1fd60f9c04085c304d9418e213828907060f4411282671fd6151c83e4ef79c021c1c1c790531fd6099a2c3c5130a1a0d6c11e872d0b0a1c1c4108feb07ce163434d86708b0b0d4c1ad83ce8513161c286858482eb194c213841d00a6015414481750706418c1ad9073047a3e1c1e48225066241fc7c090812106421477b908f8a82409a77bc3c9062e3bda846c84f0f8f0d343ea87c69def067c0dc8a7516ae2e3c5dd8c21052e3bdc61c848d0aca134277bc3a10e66045c77b8c3f0eae1d446228c470dd2154c368871f21170ba4844c8490f7b20bc3de4ef788ee3c2c78084b11ded421e07d8e38a10b178c39186dea107164424783e70a8e040425650818b7e0f9c2a384ab02fd41fe1c1826f20e640b41eb844f20fe15a4086836106ce145c07981b902621564832506382ea0e0c144841d00a60154133826b044a07441e483b120c6020403180670372118c2ad819f0356265a831c38307920ec41d78fef0182414c04883d70896043423183b1075a0d741ac851720c541960cf8a74a0c7158409880f2a0a7170c7c083e720a61c962a3817e82eb0a24213805302ea3eec0b28f81071e05fc0c080810e4a414c13350598dde3eca829c5c31fde04041f347259f760e3c0bf8f8106d241cc08083e70b7e1c4c8298725204e1d82829d0650afe198c3b04175851205d47d4502d84ce09bc11f8090a0470eec7e841758e0e20841f385c30b2616fc2c685150a1e10a4029838f04ce09bc1b09073047a05d416b80f3205a0d8481180f2a0a306e40db8bd916d61ac45f65023a0460cda816c22f0406408e08d8fe7833e3eb60db8a529f5306ac0db89d690433e0429e8e008e0f151c29d8e008d6705940c042898d1e16ec213841d0852014c02a840305121acc381864707ae3e042268fbb07061c1c1e4835b20463ea42cb86ca8e0f0ccc36646b3880601540298429083a109c144868f0b761acc1f38feb1f5a)) (q (ReplayFast.packedGroup 6 0xfc85a4f7f80724292422c5cd209d20663748818907305947cd482f8bc644aa40ec37d103920ae0e28fe090531bcc7bf48158816445a402c3c12139200e07490788ff706fc7ff47f98dd2406a3f7c6ed20411c063748700839f06fc0e7417182c205c20c4c16303110fbe1ea83ee83cf07040f3471b8dd61c6a390c6eb0e411c76375871c8e331bac38c47d58dd23e8a37ec6e90df90fc61ea83f08dff1ba437f471f8dd61c7a3c4c7d50f111fa640288028fcb20143f747c9900a1f923bec7c90ef9000e3fd80028fbf1fec3ef47b3905e1eca285c8390a151dae41c876a8fc720e43f147b9908a1ee23e2c81510551f0e41487e88a171fe4285434d8f860d323e0c7c506991dae3e0834c80071dac00150f982ca43e286dc5411bc9427e278909ea19300bc8644dfd881a436a0bcc1c302f116b63788dfc839b16b40e64fcf8dde3f3a834c02f20d11c463768710a2970ebc7da50178dde405a3c3c1650f0d03ce0b480f28d571bc43554247838e091a395c6ef0e551cb6377872c8e5f1bbc39741ff838a07fa0fec1c503f905ee0b2817a82fb05940be418382ca060a0f0c1c303c1077e0e181de83b7070c0ed41dd838607720fdc1c503f5189637986248e1f1bb4387470d8dda1c32385c6ed0e150a960e482a4831f059c0c7419582ce06520c6c16703191c4e37687129fbf00fc7ef50058ace4012888c5e92221400601f90008d7b0ee435e501d8dde40727e6c0431f9945261b0835b0619451e19c8381067542d60e2812d015a07ea1f5c5cb07aa42d41f55145814200428a1c22f00b94506052805884df151c084426984d20d4c137513f8a22119a883c6670d290276210805c80c3018404e50df81620382189c421098a0c4a82ac61b0c8d20c628687d78a22118a3cbc5bb21bd07a60e085cb07aa05dc40488310f2e1f5c88381e89f430ed47d04201844200d40e290550bce09fc14282008f3f1f243cf513d8e461b82878c20f21e1080610082f185e20db289dc43108a5448e2f19122a273109c85551378c363df27efc1c506123f7a89ad0b30bf144ce0e282ff0bd607f2898c569225f10c423046518a961942868c1c521a11fae41c87eaa2370f5488d512d81d614a2895d0b70db942662549098a253070413981e6a24f169c2fd5125838207a2878c1c10b9a43c2891c7230db94486062804ca23f172c1f647f5838a1fd205bc0b70021447617e8ff0a23712cc1f747f585fa1fd288cc0670a51445e2d38176a1a317ac86851158bda131c20c840090231df440885f8a00b19bc80250a38082428a24ec49d0a51444e22d8528a22301042678400a21f150c2564833845641ba409c833102511a6218852888cb119428c8468904b1e7c35a87c9104944363a7910b8aba160a3dfc8450f7e0d32869c5df21a544261d98751079d441e08b83eea20b156c2be510387663e1a880c1c50fe9201e36a88070f3d43fe25384fe8baf00bc2eb50fd8706099287dc4a509f543e62a3817ca1ef177430650f586c20a2a879c353051541be214906ea1e30b740f450ef8a3e1342876c33d06760edc15cc2c305720db22ebd0c52176175a875c43108cd175e0e085d6a1d312bc37050a38bbe107c85150e7891a1352872c5990021438e179836ca17742ec3ef50e18b62106c86fc45107c54376227844b0a51434e2da90d2a1b7009486250d98e061d7a416c5892099201e3e4882c8b1720cc403858aa1af071410050d58bbe106c837c5b50c21175e2eb906ea1a7106c30550d185fe0802867d0b10c8d433605880e2848b09141b650cb8382175c17281e8a19307042ec81e8a003178480050c7894a16d421283e4a18b0f542ea84b107dd430e1df90c18ad6406285fc4a5020d42f625382c9021142ee3fd879ca173178c3919085216f166c33844c3898612fc29450b58bf642ce81b8808a163166c36144d9883a0f9226bc4d70a2e1362857c69f0b7e1682856c5bf0946410216cc2e505b11dee3fd877aa15700cc02e43138bd200dc200431186220d6418950a981b240b2853c5b30c210b660e082d8a14b04b40578058a09f070416f820f03d2413c2fe477f90521dfa851c4c708010b662e6802b03d10b5616c835105a942862b083f309a1427e29d85590afd1fd602187f4904f156c2c146d38b161b4c4038833104d3f3e2b386630e552b761de8fce826304c43a2873f15b904c6568873915a504b6098800702594276192909283b3070c0ec509386562dba83dc43108c5414607381049fd71ac44f64f3b8a761b3627b857e8d8f1b342c886c68ca3002c0418f9a8c9b19442c7864c95cf14fc3aa8582903b1ba429a8077203618c43d3c255032720f40c0c81d0f4d05de2e585fa82eb06040ba842700a6015479d907b1fce15a40bb41798b8607820bbce0107160e4c8498fe706ae0d541a79019032605dc573817900c60044049844b1f4d2b9e700817d0a8e152c7f583e70b7e170c57380d520a2375a573cdd11c5e3c047848f051d461254157824f15cd05de073817700d600420bbc38b06ae0d540bb81092133127c294507b870a41f280ac61b0ce13f4634f86c49e7706041a78427083a0a2479d87530eb60e148418de50abe405428887070b1a163c05f907a9e77109c84c419186aa0d3c2af8192830305d4213841d00a606040c8909885f702d400842f585f6) (ReplayFast.packedGroup 6 0x48ce3aa8288a46315048f9522f8b7a077a916c383241948ae1d983830e9a0f3a914c3832411489e24284d2a44b021c7de5223810e05ea910c53f104d487e01d8010a437195440b51ed8b2247b24c8c5411321291e41f87e90aed1f060cb81a30f82486c523521d844a017290dcc07243647cc4ee521b8a82277290cc2c90d8d205e40b871e948f067c4b049918eb6209a3e0c383071e26440d68197148d064e0c982508f5b0a5c0f287c10f5a09d290bc387241147f61dd91fca42b1b4461d521390860aca908c2d706c2099a907c3c906b6099a906c3b30ea60f3a905c10302fd27f631889fca4130ebc1e75207875e0a42902c5412301480e368871ca4030a5c3df51f98ab247e28ffc3750a6201e407e8170a3fb02b48aa51fb8a7616028fcc4f10b0147de2f081fc8fe71fcc42651f58f9220fa8f9c0870d6547c613291ef8482191a8f6c59b0c8d3e161d6832d1f0947ae25386c6a3d316dc0ed51e78a823f028f2c5410d6545ae211916a9f1f00e47c751e381d20a926f6c03b1bd9042e1c7810a9beb16a400b87770eea1e447ca87fb039e37d41ba823b224b17340118df5224a0a5c1d0827984f21eb43e04de9807637a28f0c7bf0f4209528efc5c307c947762b28f8ca3b71a8c15251518b8645428ecc03f05fa435a166c5c1059a077a852c4192149475e2e183e69023172c20780170b5220428eac24706d9474e3118246a243166c2c786c8803f004c00f91209023204402644c1898212ec29451d184e637d28c4c4a507c13ad62e38eb4843f087c8c4511388ae444a8e7c2270b6e473616281dea39716cc305505d8ba6004c062905c8ba3174400980d3209947262198624a38f0a6418751c581ce40628e1c4250c21470606b804ca37f174c01180cd20bb09cc026905d03cd46f62f681fea37700c406c8058a37317040ef51b7855e2a728dac03500b946c62db81dca35b12147dd45178a2e15fa8d2c4b3080a0fba8bbc5db22ed42ce85983eea31317842db9151a1ae07fc0ef8fa103b945162e181dea27b170c0ee51358066015a88ec56109a1446e2b49018a07310a402d4fe181b2015a250c2fd1f9a12848804df58b9a08440f34df18f760ba26f7c7670eba0f143984ded850e179c7ee4deb81ce451483f4de9850e44aa6eec01102360302250c1eb017e04b224ec4a10939027e04f8fe11d452ace016911a813f027c6ee8de1156605046f64ab3884e2aca6eec09f236237ac89e8ab31d4637748d684031be237bc8008de89be33f7c6fa84b10ae2175401a8df10bce435c17e8de982b237a26f8cdf10cf6459c81c4ddd813e44f401a82211bd2052c8af8ddc84bf097c30f80649d770eb41e54eb78cf63aaa731c51d0a4e118a711c4ab07cd027e04f9151156525d6811812c813f2acc04f913d006a25d42148141029a398c88e8e2292eb2acc04f84291d6d027e8d28ea3227a2acc2018975013e44f401a8ebb0bce435c17e91a09d770fa4232409f819e172c01483ed0fb61f0c04f867b2269387e2ca8646813f00a41f687db0efe00d475d81ff04e2027c0c291a1006a137483f8e1e9d77179c0ac8eba92eb3a8c8d280291566100c2e583ed206e202426e83e9040a01542c48815019e1a148c484b10ae225d28d9c62300cb01941234eb782b23ada8d8c41d156546be0ac8e9ea35b109c6f651ab87660f3a8d4c3b1079d44f66f38e9b156610a4559913d22a3109c752513d9d4e2acc20191a51d4641a43ee87f70fb61f0c06784dd0ae205643f384811d3e10f4340867b0d0a3aa47558eb10b760f9c24984ef0282454489e8e60a34f0ec480d51a59566468e20e8ea0a3430504730519f8a76409a8cec5db0b621a3430649758fae25d23f3d0690fce11f28cdc5b10c194666239897ea32f14f42be519587720db2385c53f0e1544f6180913ca3270d4c35951918b760f9a8c7c03320fd0bce179812ea1e300ac878518d8ab63cea8c5c6a52245462633d8eab1d5e3ab48c48eb0a26b15c42404eb587da19ec89a4e218ad63e3270fceb51c42056470f4eb58296053475a51898d3e448a852c4a507c92ace8528e61026a050470e90fb1d49282655981151411461e2da83e2a30b14642c151838bba18428c0c38502fd45fe1d8818ca2fb0edc0c6517b80ce02428bcc29b01e545de348860aa2eb07142f390d70022453e14f80f28bff453c74f45fd8a3215fa2c4c5ff0b1217f28b9c55f031d45c62dd913aa2df12ac7cc516b806e3e8a665c56b032933266648ccb0a5145a62b4818e80074494001879ca16b00cc81050a58066017485290b504563a7a8b2c55b09f9429685a803322ca42ac02c80c322d603848b490a504423a7a852cea309fa15b474d8ea120d242948b3516d8bca10028b5c03322ca45a47518ea1080e3a9a8b4c4010b1a179427e855b08ce10c41f151678fce12028b2c0332042039c7529163829a387285dd0bb219145862dd83e2a2bf039c810515d8a2e147c231515ba2ae184a8a8d1511d49456603d8010a2af1d6c1e851558abe3e328a9c54102f945462588eaea29f3a9c1078e9aa29b409c2ad913ea257179c0ff50b580664084073814b1c39429675386810f2e3aa284ec53b104d41e62ad907aa09f15a41df8f8ca04304ac09783b7203715a47c64fff8bda10027f0c0cf1bcd3e8e2ef84008faf409c2ad87d69f37))) (q (q (ReplayFast.packedGroup 6 0x31c6308031191937f62c980109beb1a4c3064c5381f6410a44ec16502ce227244fc16902d6004244ec85d032e21d243dc42b0c21214e05880de90a316c4346902e90232bec4d3819d142d1c0e293851d08d5183e111860c83d300948258dfc82bf009440841118a4e147423040718c364182001c15f0006056467840198416330a001c15f0c1e34040b48167000604ac09483010a4613740b3870321421f02001c16902d6000c00881c519a9000e658802b0c1e34042e6815f0e0632041b3816906aa05ac7f7801104ca330c00c85a90416000c0a28c61083a07a467a4003805607040b2816710a2219c44e887b00e2044408980028e07104467c424d8b9217ea0afc15f19f9092e1028219042e33c48e68cc282bf183c6808c531902227c0b4815f02d633e400881c3038a164c6618cd5003216a42e6820b0e06214c2fc880b1012203c3c88f950ef640d40e7824d049637d492790410832318467a85d1003e44926fac4a5094632641578d0e90a7070c661859306aa0d8c20183e5094a128c64c82d71bea343a381c89f0c1e34040b581690022164c2ce835506ce070c1328cc319f20d8c33986850c92345c3818d0f10a6100c1f284a519320b5c6fac2af1175214e67c8d010cf6070c66181c519aa082c640801918a6057c8728c610462034c0118853009a037c04c8df4a1cb059c21387c08c1f05a40b580110c1e33f444f85b11902070c661835502ca0d8c863842519320f942518d0f05ae0abc0b788628c1f32040e18cc300320714872889f0c1e081497b840319f24b8c2148cf518c2009497a80d30eea013297bc5b10c1633e426e851d0a2a1a4c68b857d0ade2382307c4dd0c1e3184872906ea5eb071466a802f0bb2070c661816902ce3e5481b8ab3218a0fbc6588d13095e04cc18082db19e2081c864460f9902070c6618019038a33541aa836704ca439444f81650412008c443885d0c1e01cc201804d0eea40dc20d906919e943960b4816b21c94bce293851d0bb6177c23052f18b2a193a977cb990e722e6a976d0c90f3a1f7c1f84ab585be2a52307ccfd0b62147428a860f0d26345c2be8cf90ade104c55a52eb82ce1f02974c41508ba34ba973c4c5061d227e1aa836704d6149c28a8d0519024b942298cc3049e227c21f8cf88ed3100c3b452e582d205ac7f7489f82d205ac44f8010a5c7107420d8230a5c3015411852df8f22202c2fb52dd84761bac12a91e10f423e243d4872105c609d296dd083122e065c48047ef8a8a0e343f751518bda010c8a852d98de6188429452d7823a048c00852d584860a4235fc6390c6a168235cc6b90d7e1682969c3b70aca049480c52d18a9e15445f352cf8b2e16343644259876e04840c6425384b20d0c12952cd87620efc3b247c18f82068452d52cb83d60a3a964c0ab07fe1192821c5330d621c048218498a58f013c07152c58982118a961c3930e1d126624184e109311f063e08bc8a4ef153493b52ad8a9a4ab295dc35325754b061b8927aa57f35f475f82111d39210e42182b4a57b166c36542938b820782147c29306b60a3a95dc0b10cce0a423fcc52d148e1fe295cc1eb06214ade3638f30a56b1ccc41352b38b6e0782958c3b90dc54abe29f855d0e96160a956c39302fd0c6e037831aa4cf14fc933417d811205f2955c75b05112ffe29f8bfea55315642c052a78bd607f240ec23b10394a9639983d0a547123407952a187fe41ea94fc7a90f414a761c38fc4a5370e1c3ac83cea53300ec0fd52978476079413a5289a2021192943ce93030e382a3f6c7ed10754a161d585570e3d47fe1d9874d0799258e77687031de11e2621c806c86f70dec8ff86b10f12210493c47c194b61f049429287070a067c0d18c0712c22c142a091e70fca4a34037896317fa304c1d58557251230441be85350e6a1bfc41a883d1f12060438f927b0ca62d1405883af08ca0f240718293006e4a56110805c97ff1d647e249638a820e14316862f12c61d645ff50b78b2e42da949c5350dfd4a4611d91e083db07b40fb8338a51f1a94248528d8a82442a945c53f25131d644135287a50e296a942ca5b250a4a1e0cb89dca50b296c94289911819442e3a9910aa50b068c6035283852e4232938c7bf0f4209424b1c6270c5a18bc7e2896301122ffa18dc375052e0c6c0e582b124e20962940c541104d47e629d91f88a07111428185768d0f08ec41a883d0f5206043b7827504a2082c343527f8ee205c293ec5c10b7a1c4a3f2c0891f851ede037927a8a130acc3d787b70f7e1f942848498a4f708ec12a52798c6214d4380527787263f1293ac5350ff149a61b892690f9a0f0c1a4834724e7095415992718f661e92934c7a30f6249a2937c6b1248149b63638f4ea4d715642c1526984aa0d2c15952678eaa209a3f6c7ed0931495621c9254a4cb1b1c7b95263873e1c72930c0b105151bf61bc86b10df91f063e08a5a89731fcc25c525f86620f2292ec53d0afd496e11e80b10cde0ef414852598caa1c7a92bc07d00214956052806ca4a703d415a5251851215fc2ae875ea49f16ec1f2524d9f561bf2925c3c31f3a1bfa924d0890e39491e04580e4a48b1d3c14452438aba1d2c2c0524186f2484c37e523f8bce07f291ec03b052148c61c79230a4773e2438f5239891203ca91bc2091d9548d60fb80a90515) (ReplayFast.packedGroup 6 0x85c0af4cf180464742179c0ed05e523c62ab88f090a30e944284ceb8ab643aa673c55b232d337e29e913a8dfb14cc37e4cdb870e47fa66ac37d24f1332e1c791f29983151c9054c918a7e490a646c0412229173e1d8915484c316f413042bf857e173a640c5bf1c452ffe1c38bfe98fb15349614c618852461a62bc0431ffd282604986b2924305fc35980631fad23c61d5871c913b07ac84048518aa6480a416c55d07721cb238dc5e909961002322c76715b91416092917c85c73e2438f871b0a0a0b8c3df45498862152432284528ff71d5c7e347998abe1d6c2c1477f8ad21de60578f8c8e07137c7d246d38ad60efc39646418cc6407231bcf8d0f81185e146829100c6487a101c03b0405113622684668c1f426492745d18a961aca226d009007a1182224c3bf1995098613081e085db1124226852885d70bb41a382ea8b9f03a48ed456fa2d6158421185b509b2461c2a1848508d1148e2a184312359092e0198ff083d3045408b8a4483cf16e486740c7832e068c47e4061855e073a00ec01d18c2031c03081df80624bda030cd0500c2315c20181e880c3031c030811103be4bac0b4816b00aa18da0efc51d0a46059c01b80510066013c2698a091961031e68280c70496000a063c1df00c20444682851d0a4600dc029803309a6079c12580c683cf059c4838921022a32c20efcc9100b101860ef81e7006e1084030800287f7022c32341e7803a31840f38d050a4e147482281e98f2e000a0f3c42703bf007463040618f2e341200ec5cf003a109467c8d0500c233d40ef8025003a16c408883550a2a33f40f38003018e320400480130ba201340f48d0b0ef2344c30d868d0bb61f0c1fd8d17201a15bc323843d08f90fee293851d07f602f423141e79a0a018467a81df004a04440b2816b03ce114404a8e03049209840618cc3009a1ddc3c8882d2069173e0308cf525d6077e2048cf880c3173c201860f007a32349748cd5004600740888d0510a2342c0ef82730f321dfc87080c700c232022e7c60f007a32349748cd5004600740888d050b9e33f420f88511a16417464081e7237e33e22e7c60f0082173a307c01d1a0a438400145cf828a32c200fc0fb01f223d200ecd05003e00742018796803b340400f8d0508a2173c974860f003e01140888d0502d205940b580951c06092413080c30462185c3fd87950ef6013400e8637913a004230bcd0502d6059404a82611985183e00f81e71a09173e00f81111a0a05940b58cf5004a173c0f3804d0eee1e4430784510129183e0888d05049209843fd8cc283cf05940b581e68b9f030c682824b82ca05ac228809083cf005c661845104c2025200fc1110006007c0f3803b0b9e092c3078c7d19b633ac2e88cde8c1f007c1258d010c2e17340638111209a33d22e7cd010222007c0f385cf018e183c2e5904d0c2f004c640460f803e33d22e7d1251a72103c69443fb8c361c8c34786708497092c20784091a71092e69784151a51079e00f8e6283bf174c0f382731919007e1ae8003007a0d9c021828b008200240888d0519aa32346808c81196233e42e68013082a46fc00f8d0b0eea1dec30d85e51f2a203c16c8d13215e343c2d385f90ce61a1433887231a2d044668282050222092c82183fb25f6000c02182050222092c1fd92fb0006410c01d81de87f7340410b8cc283bf092c293851d03be11aa125c01918c1077e08882052086179c0ef91d9022232c46808217198616f412581371931077e680821919e10446102919d040a044497d8003003231840ef860f0076010c38141df8b9e177430b82050b62044497d800303be14741ae8523233a43dc8c183d511e21cbc19686e107f6470c2694617840a044497d919d00060104293851d007211aa2e7d2f30b9d183e66a820d19e1173e1b18523022208148d885b103be070c30686370c82168435586bb23ad044600c8c610032333c0888cc287ab16c46fa41118bc216c4102821319e246741ea8df502210f561b3835d226648f4868411186ba14748ce872f1a2e342c8008cb1037e17840e285b106c6148c68992e90222173c38b8cf51a1e1aac1ea84b70d3a16bc36986170b4104466899001196217842d8851d0a46183c853868d1a16044420f8cfd09aa12d46604ccf99aa330c1048c6099831c5c61e4c5d896a2ed262ccc5d18b231c262ecc5d19ce08246674c5d8422085c6604c5998ba082c62c52fb8b7a09840ee52f990d6066443f4ce391c221bc0ce8880999b338c66652f781b2000a6fec423085613426a1c16902d637f2671cd430416338a00cd2f7040a324402e889f038a0062648c5270a3a324200cc4291a02006466a52f7840a149c28e85bd03ba09846488002a5eb059c84152e982d205ac0e280430021106e20d9176a5c7099c0b2816b011d46f6104804ca24b102497450bf8bd210027f7c9850e7e256a478cfef11e242fa872c53906fe1bfa85fc003007a0442850d0a110ca06ec43550a1835a40be0cb8878a057010c8de47d183021f4203ac07512013fbe7f788f191e20384478868d205e000c293851d18ae3184815904298af149c28e8c5691e31a34001803b0062318482180c702ca059c072890711e2066c48e504b82d2059485f504399aa0844680502f818e24927f7c5270a3a119a068c4090ba1031e0018c8101a2)) (q (ReplayFast.packedGroup 6 0x1ec325859b0b3a1b247eb906b809e41aa808ca75188e40442ab8c3f188a2d5c610837927d734047db8e02a7d329d40cb89f48ef315a41d88778a7cf41d44bd53e583d649829f1cfb70dfd4f8625b8e60a01b153480645c18b821b129efc5470d654f76198833305494f6e06085a0a7a700c402c4305860a0db26aacd5515e54d0e1df81650dde0e4c7d99342860b0c149e953d9a06236229ebd38126291a963528528a7ab0e1c8d553d381da1a9c1525075a0ea3bda9e8c1cb159d05860b08163132d4f3e1d683ce863703d418d47d38fa621427cecf9d20754f361c191a8a0eb41d483253cb87020f3a83ad3bf20e902361c7808c864b0c945f553c984223b529e3c3b122351c861d28720a74f03dc9d34acd959a072c58b53c580de3ef296cc18104a11eb632a823b0f5920a61398ed4886f10dc96c8828a4270dcc37f4701a4261c029e1c54723594f069ba8058a07f17a481f43a387460eac5df476b84760dd43b553bf870a46a2984c297063a4c22380c3790e014ef60058108a37f04249564c23872646a260fcc1f18462c6c3178c40983f307c31591be983f307c58b53bb8ad205947d9854b08623e9c97953b987220db29dbc0ef0a514ed6132861b268316f4323496392c64d0477740c1801a002406053b3863a0ba237dc83b0df548061d092008d471a8c362539797d64e5c5dd53b181ea0ac289fc50d227d1aae24786aaa6f74dec5dd53af80160242920c6b10a6603ec92053ad8ca61c629d5c75d245140468088c44a4bf0eb492f47218aa61c829d4c3f308594e9e07d89e8a74b0de470153a38d5e162a9d0c1c3038a08ba9cfc58d0ce14e7608b908aa7370a7c187539987060f3a9cbc319171d4e5636d9004a727182434d52fd87724bf29c8c5df0b414e3e34f92cf0dbd4d3e9a78b33074a2d6a6aac23b16650a061408d54a71b0cc41e8538b86a60f22845c3a50da2422c428427b842e3baa13bc27b069209da9c4c53901fa49ba9c3d2a7247e1cc29c2c5b30d894e0e1d783caa703001c02b537f801a02421e6c38d23a60f329becbbb188e4dee3688c38a6f30dc412a53779b121a146c65375800a024a901c38d0d82151438951f5a4062faa221c44323ea49d260fc631183d3f4e2188fd2a6e71ce458e5289a5120a3a9b8c59b0b2a1b8a9b7c1c7038a0a329a3c0b7268d4db621b91aca6d7158c39847218da21c82122c6f304894da62d8860d26cf165432453659f124a129b1c121023600429a3c28f25aa07dc00850f78de243da336c66d052141762f390d69fdb41745f545438a863fb28e9d34718f9355603491d281934d8c62240c58192355406280cd1ba14d0e2a692772686186c80e5363988e1ce45f55361890a12b42798796a6bf123429452f38ad24bca9aeccc102ca152c328935ba26634ba9acc5530da221442708483022e12e29abc43901253ad614c8eb4a6ab08bc11b80351fb909d61d487a904e94d2e1d9934aa6170a64985535387623e329a8c5e90dbd4d3e1d083a9177d4d3610a8eca94f30e9c1d48a78a6971d4491e5349a5d6311a9a3c2c925594cf62a692ad05921c4a91bd33d1d4e48dc6c6533da67a084410b8e9a863f0c7c99d8aa8a68b00c401a828a8cdb19b486b828aa6871b4c80e85e320194d0633a8eeaa67f365c76a82091d614cf66bd820b1b014cee1918bbaa673179c33853378caa311a99ac08100d94cce17d9168a66308bc34983d0a65f1d741e8532d85320c2a995c5692653406401c8f8ca64f20d46fccf8910a1372617d818c9aab35546e480d31bf14c966318cf30432340a064cd551a9a03246c45323806604a2990ccf319ae0834631531f87e64c762b08460a6370d8413253198d860b5a844d08926014c5e2488528857b0af41b65315806604ba989c7bd05d54c46148828b0bce4c3e01a90d6a61b154c6804d0f858a099231dc63b1a1d3e962708fa4a6170494187530982260ba2983c6630d314c1660384eb18693ffe2a38ffea607152c89d5301822e1b4417552ff8246063a82ed05d18891e4e3c986b49c4315ac1df8e20a5fb1b6c39852f78cc61cc2979c2fb1f194bae39e8c3ea587158462b529383a209a293cc3b9247b198c91e52598c7a1c42921c3f308c902fe2b48667017e43aa8bec1c923391996332901c85c71bcc120836c84eb0b8c13a408d811a45f217dc0bb05f548f62b3872e816f02f405b4f9f82d20a6c7cf51db8172476a18fcacf063e2eea90fc4e11869482e36182d4a4070c845dd51ff87360e745144e21905600ec71051f383ca0c7c76251db816600428e8d0191f4e04ba8e1c29d0d55237e46f85a0a37f18b458451a58a6a14e44f0519d853600428bec54b030544ce07f8010a22b0e6c88a50d180764342816d02d0d6544960e88230a22b0e6459950f7853a0db2870c5910b1a1b8a867c00b025d1a9635285a0a14f00d40fd509980d2091a840c2b706d941763a18c3ea08715ac1df87309fff040c0c149218a8e248275ac3b706d9388e0c092c099830e2c6604e038c564a4a6fac1d5046d34e632c865f0b4134be1c5817e9a53074411b4d138ac2119a687c38903ae08f4133465b8cb619842d04d0b880e3ad2680c3a924b11c0e2a78702818f067c063424d8b4e0932030c5af00c1106e2da841a99fb088489a4c5386f2314a67cc0a9258d33d601691a482bf) (ReplayFast.packedGroup 6 0x32dc69a82dd18b90216112946f28ca42bc0429479082233fa042c03728de42bc201822506d214941ab83650a42070c2e183e3215a51dc16980f303c20044042914100d951e665c813f1a3951de2e190a4a8eb169c2fb41a5834a275c0cc895a834b066c0d28900a8e7433c527ca4f0342065c4e94a4f949e06b44cb546fa15e100c112821d06be0d94019946f22220c34a3984c71efe45b4a11547399fe42bca329471882233eaa37d46528d642baa36c40b080e34daa35ccf7080e33eaa32c2291a0542be8578225043a0814a3254698afe401aa32cf9506be0d9466b8cf328ca0c3468a82df219251a467b4f7f8842131c7bf5469883a2e9aa32d03720d233dc2f49460a24f41a467b50af844a08741148205038620246818cd719e6519468a85cd224e34443798589215e178ca33cd0d0cf633eaa32c5cd224e34442c49461215a33fc67d85d728c719ec67b85e51a19518637986f10386170c2d0545f8b96173466e5447870e511a4b6c5bf1f1525a64b689810c6225a24b6c62f0c5a25b2a2ec38502f5516e2ed85e70461516625885d50da90fc601684b707e1515e29e8826a8ab40643e054538abe0ec480c4fe988623fa28dcc2c7237151461038ed4a89f0b6c7ca90c8a37b005c8de48238bb2208aa26cea31e7e0abc71f4d9b9b3605046b7544b83960ca474f4ed7870a4f7a74ece9d1afa367c1038d849d3b3b5c109820d1d393b5e75c82091dad51261098ea883ff00d40ff4a8f8c5e2a3aa23c7590e1d3e2e29d84f11f15511614b939ca5d70f441d9875ca4b30e1c3ab9258a11b1bac11d908d1a011fb637e86b10fd906261d581889a27344c23251a58e7e4baa328c1650ca11aae29791a480c3006c03042a385461aaaa21c367003a189c1aa826a8c2f4dbc30b52c58ac24b126f5c0391bd5377601c8ddca8830e2c899917d05ad50fe1d28b2ea87b02bc071541f898e507a877c56121dd2ce61cf839b07322ce2a1dc569015e43aaa1cc779286f068c0d7899aa86b068c508543385a245bc1674ec19d823b22a18c439012950be0028094a85b36241048ec6a85716fc1f35429807e41faa13cc5708c9509696e8610a847146c2928466a8431584269541f80821002a0ec5ed0b41344e6898400a32311448c8541b9fbe1342a0cc58d0801505e1c68712a82b10e4231541386b20d3c168541180462112a07c00b012550360758106a80b070ca02540b8a9a1c4aa04c4b107d5501e91b82c11a06318c108c21119ad3ffe28d852508c116b61c58ffe853b0a742d64eb582ce3ad2a02c1c704cd2ee61c5913322fa2ee2a01c627003950062a68fbd00c62822858c5b92162193a9ffc5b507c94ff61c6933ca4931b445f242efa4920bba9fdc3ad075e3f32063d07d018e245a9fcd3ef27ef15b483253f583724fce0d78900a7b306e49f95031a7b240c406a8d4ca7e7245c0ce8900a62f3a9476482091b150a6e14d8365053a4c5a9f8c38b22fa0b4c16881c322654fbe0d18916a5bb070c96e53ed9fca0b529e7c0e3271b00dc02e534f8862435423052f18b26167432746bb8b1a4bc22d6c6bb0b594cb61a7873089cf234427388daa613015407152dd838a08b27b1c32f046d3d467a88f63081e36ba908c389242143be8778460a53f16ec1ef525386b20d3c16b508185360b5a02dc03700b50b061609080a32b1bbc14c91949b030d841a982d6980306ec3d6421998023b1476582191b0130066008d8d041e361a600c211041a3baa26fc4df17c913a627484ed1801467601c803b2659228e1b88373114525e64bc8751219f06ec808c1a314a53c461c581651f6646741b64ec184e63c422cbc5970b1a1b0a718c4e914d5174604485d09aab0b9452244df89be2f725dcc1830022143c0794bab9fce068c0dd890e92370cac190891a96932d246c5814f1c612d5627184e918652d267748d8702a238aa571d27512592b362718be494e70014867497983761d4417487ad8372256a3d2c54719950c6e1db877e85d302bc827416182c20ecc5394161971e311c174838502c241d418d938d12f50c6e566897905d20e140b093e70ef21f9490481d9269e0f4418b8b551772058c2ab831b0f4a1eb458c431b96662b8c5a481cb0c5e2eac956831b1f792eae5718b490c5e2d6432687351d811e966aa8af31756072c1ba862f04a21e843d28f890f66340439a8bbd18fa4ab43569252977328745148a4114c2072c1ba929f047618bc8084b558dd628345528a89157e2a4c0b18557052e0dd431786550ed64b74423806f1a023ef439a8ad08f5b0e941ba86eb0f592b361d68a739f960ba24bcc6eb05d20e140b0907512f21de43f28a732412058c1d58b5526122ee414b8acd271b021c7e5927186b6099458bd22f04d52b365668b1706ea08ec938862724ee307a984c385279d4a7e32a929685d30ba44fa51ab86720f42808d29f04a13cf60e58eb08f77065c50e434d8a8a1adc38742e9a7ce1de40cb8a7484f340f42ed8f3c82c340441d98fcb02c20c5c1e84161971e4f9c3bc90110ace0ecc39690170ca62b749c68fc714ea05840cb89f682c329d4367816123560e0c5ab86e9074e09e44e289ab26120a5c3b587ba84f32eec58c823b06ee058c1d082970dd20d3413c87bd030e0ba2808cb8f27ce1de49f487e5070a48248088c7d24ee4ab47de92250b72)))) (q (q (q (ReplayFast.packedGroup 6 0xfd4696820f99ae083c67943f587a60704a30824d0bca179c23f8cfe80b751841fa805b1a190fd62f2849487a70fd400a85c30002144c29083d31a81016e2558653002a0004126841d00b6508c2ebc0af0f8112ae3298ffe87eb00542e186f30de2136463d83f4892b33dc68a84b119fd0fd62e1801509b23ffc2e18015208233fc2e1801509b251842f181c1000209341fa84951936473423f43f58b86005426c94610bc607040009145054e09341fa83d308fd12562e186f10dda12543618d1088ff33dc6798cd70bae34521facd110b4e33dc66b8d15005e1a7486287d90d69070600a81c10852340a0e0c01503820004292851b208a01720e0c41d18dd00560e085ef038233dc0e185c30dce335ca3085e50d5e00048a28c630386170c37385f11f7231fc28d85130de614941b5903f08fe0b1c0e083f50b8a09340118015009a1dec40784aa88ff318c0e0946108fe17b467b447f838211fc2f7cbc519ed11fe0e08cf728c2170c12686f30a4a0dac28d8513038640fc2f286af19e6335c01188451a2907061f486f30de2170c63d8c6318fe070433983f528c217140009145049a342497d8cdd190610f4009847f1f72413223fccd70ce61bb437785db1a1a19f468c87e70ada1d720e0c3f528c2093400081c10bde31fc6848d0319ae4bec2ed8c831a1a03449909069239e1f6c64d87c302a211fc67f843d084a3f922f7c3e9195e31ca0e0c1c118c617c41f494610bde0fd40009145049a1bbc0128fb9156e208c63f804d00262d8a63fc3f50002034c5b1cd0925f6320a411c775289e208a55bc3f5000233a467692fb01a231fa0e0cc6319ae00048a285f11f720094a3085e307d2093468a8845038233ca00ac5f10b8609340008015156e4bec7938ca5108a47346904ab78b860934000801316c6473455b43f587ea318c000913d0c4e0da41ab826b19160004292851b1a56118a645c001227a107402d808b1fc911d623a8c26990f178c7ff48138a36144ca3445d7841e175a1fac62710260fd255bcc8718fe322ca088c849027518455b88130bca1a5255bd461195e170c37881c31a721a521facd35008a51841fa8bc51fc232bc2168ab69fc319dc68185db1a190fd669a80450be21a041fa8ab78b86093400085211fca477c55b93252372473488743f58be234d4022946107ea10b26a0d1cd095934d6a308d410bce34d420c84250b8a00048a2824d1fc21a042d28fb90bf2202481b8cf720d2335a7f0cd35084a340a7dcc04506d20dac1af94072649350669a84191ffd34d600085250c4e3f9489e851308a6022c12680d712c134b62f68ffe9a5700c47f0409d806e0272677c62b0c5a2c2a66ec6f30dda4d0266cc5251f7100a6014911e995f176c7ff4c978d223ffa63dd0611ffd2abe8559454826304c45574ab18a360d7ca2a4aaf95622aa439b8aae98bb1e040ae424d88063f9412680010a3651842ed934e849b325c63d824d18ba31ca64bcc7b049a324a4abcbab1fce255c0d0891291fb38046008957035a23f2649d04918da103c6954c7b98f600c428d824d0a4a118a63dc40300020172126c403049a318c637c001271909361268bc59a06204e0e185b7176d1e6e37886ef0bd21e6a365d10125ce315a000cbc50d96000410d81c30b861b9c0aa8d1a8dcf1bcc378941c8d9700041f486f30a4a1bc428d85c320c21182357c67b1a1918ce37886ef0bd60c24373458b8de21bbc2c540018002335a042c26101c90006042800118c51706636841118dd162e2f484c50db912aea3084ab0b4e3442255ccfb082a518c2fc400198f60004126c41519f5000663d86af040a1bcc29286f106d6146c28986ed0386170c00081c1207e345412685c11a2107060008cf7222e34442e186f10dda0b1c36584ab0946326c0a88cfe800351840118809206e000468685e5223e33da000ccfb0cf6203c3bd880b1026170c01185cd03821bcc292836b0a36144c0e18c9302f2092464b804d0002004c00a8c831936098468485a50c32342c319858b19ee10f481f8c811a2a1a746884c9782f20924a3080d31906098468485a50c32342c3198cf7087a0fd47f24c93858a326c00a91c090471dd481b90e91045170616385c098bb31746984c7b8d5e089c6814c5d881234ea357c6af010a08d2357cbc519e60d5c1af836528c218042ee8603061a1abc07983cb174e0c845e446af838616dc5db8cf706ca0d7c1868357081203cc1e58d411a2a1abc66b4bc7a176208a5e2c08518c52ede37986f127212d8e009801518f5209625186c28f37131437346af85be1bb43778ba1178a1ce45e3421d85be0b9465a40f386ae0d7c37686ef07921d7a042c6f106be1bbc1b2821d044a42bca37830b010a4d44079836506be0c2c28d86ef0a42134c37040f38806477c2528cf3193604e4659408d894e1b0a042d46f28ca42bc2018225043a081404280f30a36148426d835706ca170c8ef83e3215a124c25282d303c202343578d27197e04e465546af86ae0d94169835f06161abc66c8cb51a36327417284b716c603dc4e146afa8be1abc6578cdd192e33bc17084b7055a2d8a357c2df0d5e32f46498cb70b4e0ab434e882521911abe878879b0f8a1abc25b8139193d1abe16f86ed02722edc5b186d50d5e32a2079c51b0a42136c1b2835f061651b46968d1b19ba) (ReplayFast.packedGroup 6 0x35220bbc00106ca0d5c0df82d1011a16a44678cff1542071428d835f155e204c35785cb02ee202c4048791206e07345598ab5190a32d401f80e70b8d2ad60e282ab02b6322465e8c77007e039c008934d00b12abe000836506ae06fc1688b7515430234a388cfe919f023446785c1011a17c40df8001119e08cc502c20f157126ae7db88f0919f06fc000808d0be208bc4d590ab06be0d5c1e480010be208bc107851b06ca0c2c80c8a051542233c68f4aa199ca0b7465d84111971281628d8513154228140d4857f154926ae1af81bf000202342f8822f0a362aba467c4111a39209668e8cb902723282409cd330556346a3fac7f510262b943158aec902718c43168b7e8feb2e0c578862f172d081e63c800118b631941af836518be0c341038ab4811b340c0468d19037e16d400086f30de21fd45db85a10bc2204c1168612902718049f147f58b325092046cd03037e3464000835706be0d941e487f505a2023440947f59a060d7c37686f11a324e140df835707921bbc3b087f50b6a0f947c593510d22149428d916b08c11fd61af835707924d4434886ed0dde1d842928513192e177c01b916b00b2427c689810d01b21aca3ddc03301ce04bc84f81088d5f00043578cc719a20ab464a46af9a460aac1578c9c8c3300046628c83049e3422302c6930c9117de0008cd3055232aa2ebc2ab16e9171e00880630c6d0b6699087bb135508462688c04837f00042fb81bf0b5233120dfc5d7037e18142e382d90bee084466b8619101e1dec011800119f6331406b91bc8c331734a3385f88baf318c16c8605037e171c292851b08ce00c42eb80588bef181468142d98c0a340c0df860505b1162e37886ed0b7e209216cc5c70002335c67d8cc526d6173410586af082a10442d485f718c633fc40588090b1642b43c88f951a2a344403082d9193632cc26390fa8b8f146c1af83651a06335c67d85c726d6104422e85e519fe323c2c5941f1f1a345418a8cb3030e35522e3cd0319ae000466285a9041617342fd8809206e4f6c22e91268b83170420a84171a6d06fe30281bf0a360d7c6818cfb0b8e18dc9b5841500864a5463145c78a360d7c22e8ded26d60bf4a2a41bf8c0a06fca338d02837f18147ff8001198a06fc6868d030b8e16a4a0e81c50dda1b9c3fa820504421ad4631880b0f22005c0e785bf0b76344468486950c32303c46793a28feb146c1af87f528a950766818cfb26d610542088c6319fe088404e536ba8d6340a672cce108223392468c2210515181637986f126d63464379836906be1bbca0e88d10c094f6e1af851b0c6d23462ef845d0d220a2c3384605a1aa50b428d85130dda1bbc9ed822b19fe33ec6868c631a12104c33b88d10c0a3032a16d0a321aa08ac659813d18c518163028bb6a83b507468c54238002335c662820918c55076292851b08c250462da9176a80f408c3e053e3992e184a9edc6930afe1d72976c5d9005e4bb29cfc22121554e4611091b495634444558408d80021bc41ab86ed06ca16cc0469384a71b163436e536b838a17842da85a09f4f03ac7d3834f02fd133e22484cf08c9183e307845293130ecc9b54811931220444d5819b14394d4637686ef0ebd4d3e0e582529c1f01fc0084d6f9c1e357409a8d6ea69b01ec0824a9d953a0c9c55649a789be269a9a0c5bd00e1285e617873f17a5269e5ec84e117c126264c4819d0352269a4c4c989036a285a990c1a3035e2622973c0ad07763f5295ac565156d4a762a092b4a4f31d7c413524d8a26146c2c1521b8ad647028eec3a924350bbe14b82eea2830eb48a04ff7865a3fda702c5511a0120a670288291e59471e0438264a3831d3480b51518e6e49d28a0c32d238d44c62b084daa23f3bb4a248d8ea22f0bcc1b645ff8bfe43168628207269942361d4908ca21f02c4147504986d24122643cc870c8d43c6a168ea28fdb14cc24180fb0fd943a63999220a18b3b141058eea84030e0c10050bb87621fea857c0ad0a09023604682cea0d30e048d44ced870233b255bc0ad156d41869f19284a09b0d4c17e828aa0930004133420198f608048a5504780020da41ab826687970ccc1e55045870a0f227e3c3b30e9a3f1a81fc0ad209d402e3a492789a5b17449128d2c9fc3021c070415d821e05727dcc3910c7e1c327d5c1cb1d3d3c5604485ac9df31d340b04ebb8eae350631f929c9a6b0ccc1e841838a9602240c14d2d8c9649da679c393030533b61968eba85a70e04169417d8a9605f2674c76520e933761b9924c995f0de47d586fc85a70a6419682d2994b402c2bb4c8b8ea60a22643cf810c910bde17b8ef898ff0ec48ee4c7b875e411a637c5410b012f1611583d08bab0e0c88443f18baa0fc25b1c5630a512ade1dd8f8c908b156c29448238af215ec29447e7a2624f6a17bcf15096e39c2178c2f705e1187e30d861f05211f662c685950c951ad62d485f88bdf0e1490440cb9bf6032c6c545e986fa18b429786fe89570e14490449587f2284223fc2151dc90fe62f98a7a87eb14ec2bf43d387a20f241c3875c849b3c0c10a8ee68383186c9cf864680b714fca23401580024ba48a8400199f6000489e801500b6109c7f2805d00be00c404580e080b7518402d85e9190d016ea308001049a146c290805b03822b2455c83f909a107060e083d328c2)) (q (ReplayFast.packedGroup 6 0x236e7568ed10412364a433c38510de0e04433800f070a041445d88db28ae4bc246dc0f71c6922de056828a90cf0e1443142ab835e21720bac01d1f660e141c085990b260aac1e3817504561844215828910c723840d7886e904b219c4314175803a3ecc1c0838502ea2094450800f020a224c0e588db0386387243bc1c31d61219e0d788b6904b0e0445d4175803a3ecc1c0838502ea0aac1e38857001e0154838882510c6065c3bc8876904b164c2ce81c310ce21bc41280f70c9e3892433c867055e38d4978886f104b065c0d78881104a2382433c5930b3e1b1400e85991c723c9478e8f0902ee1e5c77e8dd7080e05bc43348db81ee21ba155c3d10b3a164c155896911b64e824b4c3d1112616742c981c5038617fc46dc6051dd90aae0e281c305564e842ff889285570f442ce85930b3e18149c285990b26003c0e1810502960aac46d8863085606bc3059157116d236e0ac8e5690d7361c1048ec48fcf1ac446d42ab9c8639741558e2482eb00747d98385001a030c047896902ea375406a8f0482eb3ecc1c2800d0186023c2ce8593038a00240e1864925e21f9c06a90311d463b1c4358f03041605d44e5486b8b3a164c00490390c0a2f123f3c0c31f660e142ce85990b2607140e3859f201e40c46e8886b051a05dc3f3486b8d1e37642ba81ab10d505d60ba805892d325a42ce85930c924bc43ad945692d30034061808f12d2375255ac009001a059404780029567071c0e48383280a500c1b64ab187620e1c7d94aaf955e06ec0d78864955f21ac0d688c495432d240a6815702b235720a0c141154204f40a48e14954305046b181351ae505060a68157028235621a4c83d108206043b9937906920f0a54fc38f01252a5e2ce85931f020e3c323940490bf21c4316885e8db31b4436c4a95873a0e7c44248b5863a0c8445a48bd82ca1bb41c98fb2861716640e2859f03920c2c18883b90db922e645e862d1171281639c88ea893f127c88949cb910e01cc42e496990de01cc450492f91921cbe3a288ea8db30a5c9d946258c6a1b64397850d0a323f141a986248db30d3c1ad8fc50a2218922ebc6d90b890a861da823d052205941c7836d053e0a842eb8081002124ae01c80411061249e4b48927125618ac497461785224dbc8ed436980020da482482650d1e185a4a8c005012123de2b083f320f5233e1d8929a8a171ba4299850a888311042838496904b157c0e64813873e0e6c5e1903f16691e6e05791688e570eec056818c8dcf0ebc7c3420f841e1cb236bc0a11f1d1b2e1c2854123ca18cc0bf46af8ad219a67c69329124118de36c86d70b4118cea2983eb0b9d17ee1d893ba8bef0fcca1045d7847a0a2c7d8934104c9171e2ae875307661cb22e2c5630e5516a62af91551f1e40622d1c66b0cd21682280c2fd214d0b7617082dd1da50b7e73d82df1cd10fae0318f8e84673e3410ec34f0d65083e2f185011f89081e30d85e50b41073629e8582837f46441f385bf0e2500a62039167005105de01b841d0802136429183e281e71724a3a408d9a3206fc046817701e6073410785f1000214941ab851b06be1bbc1b283eb043a4444a0f84c7061a16342f284671efe08cc85282cf0b161abc54a8207153e2a6420a86d11a7d08762c583eb0be20874670841518be00dc2d1421d87d6083c2f8821c8b4700048a1421d80020d941ab82d106be0c2c3cd85a3043a16a435784a507c2042408680070ba201641198aa68b5308bc54a45a39a4e04fc65f44d5894a04221f5c00106ca0d5c64985f10de2146c1af86ef0a4208bc1e49139200e0c2c1f584db09f6129441284071a3604fc65b43eb8dbe1b842c6909f20810736079808d0be206fc000822f03990bbe47b89510356272a0e6c1bf011a2814079c1cd07d607341778d19037e02340bb80f300021bcc1b4852506ae146c28986ef09aa4ce4347826708c646ec89d86191606342467d843f190513560798ffe839b34640df808d039a05da177cd19037e02340bb80f305de324c17783eb811a17c40df8001046e4c9455c42ef9a3206fc0bb808d06ae0d7c0e683c9200e084401a8058842347f43e041cda8d603ce07985ed18ae010c1b2835f283e1b2c262830f1f9a17c40008369046e0a44058805881e70d9462b84c506be17b4a0f830f1f9a199c0794177837e2a840bb808d0a360d7ca2a82050be242ac99241779542233c0e281bf00020d5c28d835f06ca14840bb86e718ae010c2df82d1039a13545ba86af01ce00443e080b50c6d07360bb8aa1156105de4678cff02ee148429280010a36144c66481cd15420bbc367821085df233c67f81770a421494000851b0a2633240e6808d1542071437986f119a617ac2d085a307d5073600084af096212cc6698633195905de0df808d119e2a840e280010de61bc41ab851b0dde0d9429085a902ee16fc8b785a1059e17142f585fb09a2202c3c881cd152e2ddc5b981cf03e6006c5b086d11955073604685a9037e233c55086f10de607140bb85bf0b4245bc2f58cff039a502468d82a9193d07362fb8d2682ef02342d481bf119e33fc55081c503c6000437986f106ae146c37783650a420b440bb85bb0b4217142f585fb09a220246028ab918262dd481b855303e6204c5598ba709620e94177417780020d941ab81bf05a22a840bb8d210bae) (ReplayFast.packedGroup 6 0x69e42b809b8136232450281bd11c1030631f940481372814061800d1396026c06081a725f103063ab9259070e15346a08a08813728144e581b3117a06e406183af018216742cc83b30ce2164c2cf88ab10fe237c472809b0caa37fa576c3af156506ce4e58a0525f2272c0d3c1b3034e216a502c1b714092b9627a9026940b28143ac88c895730b2419b4a05940a31f429f800f119248141e890bd220922c61cf839b11612ad646388a70caa2332558c55323b9281643781b10332232444089cb82ce1bb4558496991da1cf447348e990c221b432a887291bb50141ea82aa836b06d447048db8b26003c2cf81c3020e482a46bc74f0da5235650288ec917f16642cf8fcf256248f2039c07311b522e6a019404916b066c44048b38a7a379244ac74f0c81223e0d6886e910713d4144487d852e4902438c73f11d91c460b3871090c721f494288d890bf07140e383bb116d20ce375823b0caa09d2412c8eb0e86239a397c5990b26071400481c300b2182c11847118dde0efc7d946cd8e5e238216fc74711cd05d62a68cf2823322d44598327117d016e0ba83ad0232016c1d783b10012003c16f8333025207144498881115e07940898e6885bf167c0ba83b3075a166436f81190762071436682dd8e220b7416f8e6a85bb0b9416e8ec48e233bcc16e8e7a8d9b002400781288c0b1814440461991d61b344704605832e21ba08cc11902e90d760e281c31d62514477a4119875a230202dc175075a230408c86f500b605d41d683b3076206762cc85930b3e1b7c3628f2f038a3b44004800f05ca04a473c41338e6a340208cc17502320ec4440411982324a2c47541198346238202dc6ad0232016c0ba83b1069e04cc389854d19c504ce356811900b605d41d8888111c2069c42b819d0b3a164c63e87e50eae192a08cc1751142181497888eb0c0a0ecc1d683af076222040b188c106fa1f9c2cf85990dbe002400788bb11da22bc11d86190d9a23841ae813311ba04643688e7a86bb0d7c1ae84850ab20bb2302c3b3075a0ebc1d8860511ce23ac1be88811182058c45d88ed115e0a5c39a8557211918161d883b3075a0ebc3f3839706be0d7430288eb1102209447088c10e2223b2412c75b19ce337c2ad87c789364372388c3b30d9a0df43f383af02c622ec457823b0c331ba41cb835f06ba0a5c3e3884f10a2148c46e46058c3218142c983e28c331f9c29d854719c506760ce886e8c0b1f9c1eb87e70b3e166436f88eb0dd20df446a85350c623c9c45d88ed110223044578163052e1b4411d87bf11ba20d427986ff22a21ccc95488e08a4313dc882417582ea1bb429085930b3e1b141ab83cf1a221f9c399808d0c0a0f5c978460582ea1bb429085930b3e1b144508357079e181468887e711c21ccc046800d0c320f5c04981a30ef22202366c73711d918160ba8357079e228429085930b3e05d437686c50b3a1ccc3ad808d0c92181444a83d70fce3442302c5930b3e1bb4362851b0a26352436687e68a433e1c0ba8357079218142cc85930c2205d428d86ef0a4207142cf832d0dbe224c68a88ed11821b4446e8dfd28451b262cc81c520de508a302c6c90c0a05d2364c3332741181644982ab838a070c6818cc50416335a0bac1c7001207240068175070e22f41b68515003a000c55a8627012a1c4c92c82ab0c0a1b241e4871106660172388c0090006036420e8e628d9307140e18ccf0462224a302c5990b2618348e5833300aa4b72155c175117a003400481c703920e1c1b68003012a496428a801d0c4e1c4c2cc85930b3e1b2415583d723950aae0ba88bd001a00240e381c9070e0db40018095156a00743138bff02ce22f40e281c30556333c118852790ba21d40ce888e855700741c386270e221d3492c80090006149c28e859d0b3207140e380d9051619c423341758b26167c0ba860510c622844b48381070a0f1c36288e90b32164c419885f045618442158289055620940e181cb1c4e053475e485f8c4e1a6c71c88b901ee217c43648338c4e1f9c438862d11ce1a6c2cc883290e321c446b853b032e220c2af858292d3218c30281c700120724006836d02ca000c04a896902ca23a40048167001e272c0948ab893970594474833113952ae664c81351961272e2cc81c50012070c02e906f1126109c666814d193125a62c98009001e167c0e481c3066601741eb8107263123a6007810490c7228443183c891c7070c0e285ff040a16642c9860c91af21c40d788e2912b2254474862f11ad2256318862d11a5218e0ba838511d618b4473915710c5219e6eb824f1d5918160ba8605112a219a46dc1c5038637346a682091b9522561c2838112d2225446d42ab8556223a46dc593038a167c0e186c511b6224a44ac1c50386225499f889292d3164c007859f20e21b144b48e3b0292365a4b4c8951c7205246c948958dee23aa433c3cf0c0b05d40e381c90c0a0db40e181c5199e05940b3886710ea217444a8887033a18b4470875b1121219e30283c902ca059c004800f066241c40948c548c0b0e14302800d0186023c8184605878e0e141c081c50b3e070c30285ff270a070c0e288db0bfe4b742cc8593001a184442b80e5012a0f5c3f3c8eb0fce22ea302c3c725ba224a0bac01d1f6605d443383c725ba224c2ce8593038a070c2ff86051d39))) (q (q (ReplayFast.packedGroup 6 0x22f41c98fbd255a069c1db83bb0c7a49dc4e588d30eaa08bc11686090d22016487f80d911c2161c45388250ae2139c7738cc1023120960e288aa8c7b224c0ce81a710c222f41dd83b7077e4ab47de88250b0e07140e1800d0c7a024c573887110fe4e841188ab9066e015406c8c7d19821a3c27f88e109ce229c455cec11bf5229e0dd88a690ff069c95685870d26182463e90ff15723bd47868f170ae247d2439ccc111b52186449819d0b0e215e46487e78342220238bc87f11851b1604480e4834f069c45e45878b0e1ccc9df81c70386016c2938857033e22022c3c59300b620942cf88ab0e2e0ccc36281c70386149c4308f310fce215c84e858690c3071c0e1805b0a4e1d6c47081b910ad1c5e02d8383280a07140e19330833b223c0ce88250dbf016c464409b8136209402d8855155e216c5738b48833b223c0e381c3033a232402d8b030706099c228937e833b223c4648893038a071c0e1805b0706099c0de93311126016c1c181bd119a22142ea81c3038e099c45881c50012003c1988333025204141e28873033a08c434686df1cfa04f46cb46df8b26167c36285990dbe23ac79787171cbe04d474a419d80b60e0c0de88cd110a0f1419983310baa08ac34c865310c223040ce88eb8fce427430c486180b60e0c0e181c704ce189c4758861250a2202466c1c300b6071c1c18267038a0d7c1e787330d264b8404648b1912607140e183fb00b62c0c1d8888507064f3428d9047037a4d4c34980d9046121e629d84fa90b321e41cf8a951162217c42c487990aa23341d583a910f2217c453497992f21902573c55f15cd2d260d3877e966b0cf47784b03838e070c87e805a95e34afc5788ee104123702578c2170416361243fc1bb10fe06844614aed88560a2255ac38b0ba121c6464887111c10b7e16f88e0956702242a58569153f02bc1194a9781124c0a137c26f02f523160078f3b0211230e43c81a311891e9e453889b1196230c11d837d0c621e9c93a419386fa49d43188192940f1bbc1dc8fb291ab2354464457d8a7613dc2be48db8b2600242cf800d0d864fc446d4a058ca648ea297c52f148e1bf24cfd09710ad261e2a0800d02fe2a7c8a9492fa0b614a2366c92f0d9a2312435c1c5038621ac74f46a3a202506a181c30706060db215dc2bb0d45258e14f92a291d3166c325421f8086087a473c5c32399239621391b491bf16341f145898806162246cc52318ad121e2438fe8888718c422148d38726502a45cc55d0a76184430684f70e9e15f210ec18f031a143410e48b5894a4642457c16924ae510a456c8ad130e06b450348ad832e06844cf424d849a3a8a445c3b5111522ae4128a9691530c74a2248a5876a4f9210fc001043d228639d8e048a4314ec29046258e92189244cc3ad1fed225e2d98fd08313155c0c44891800233122f4c7410bd1223699491d084eb1bac13a488ba6de4d1a1b1ca7301250a6e1b1829a8583000416048898a46398c0b5816907fe0042443c3ad0ff521d62b1820f870e0ecc107486d890a13cc2fb420f8e9a083c8e042cd859a09a236bd0c10dae413a412c0c1104921a646481b710ad0da600788af24120ebc1b48aec904b0e4445c882481830e440604825838e07240d3882490c70d3c3bf4861908e20dc872886e90bb071c0e486ef07660db2412c6ed27710ef61de836c8a4f0e3c8e343fb911e23220dec59d0b26071c0e1826507f650120d9c8251191069e29381a70b3a16640d9885d0a4e22ac0de888b118e0d3c0d3859d0b32164c91285d11136230c325862f11be272c1dc83b50ce22ad4791485d90c20efc42f92cd0ce22172430c52710b506f6455834f0a4e069c43081bd10be0ed442d8527034e16742c992250ba2192c43189cb11cd218e0d0887490c306cc455834f0a4e069c2ce85990b260efc1dc874b0e4e2394850854d244a174432587130d5a272c46f88910c1a258a0dec59d0b3219c40de816d034e149c0d9876510bb14fc43141bd8b3a1664338834f115621840d38593037a224444b885d0caa48942e888870c9622343178f22837b06cc29388e7062e06f429f8764837b16742cc86710366149c0d381bd244a218e004800f0eca409c42d83b70f3602bc09784c708c906f61a781a711be06f42e8886e837b149c0d987650b3a0d3c4558861037a164c325871311420dc4436903b10d2234c46c87cb267a19547c48337076e218a436c1bd001e0dc481d87cd0f462224317886d116a4ab2444c59d0b3219c479192c1278a23a2430c1bd034e16742c988ad111206b4430854d1f7a4ab491285d100de03d446f88990c9622a418b8713267a18bc35692691149272e99e833691cb239444948e791be069a472c31711bd238e06c8264916b42f481341b3869e06cc2939221155d21de0e288771daa082c79048ab840a0d3c29381a70b3a164c47188ab244a1744325933d067922ae47182050a4e0cec1db885b915622d40d0885a915740bc4324605840a0cea293c5990b2607140e186050a4e081430688ab078a17fa46fc5990b26237a293c6050eb2272c0d385990b2622ac1e2805b244a149c46fd3a125ba015430548ab8dda2216559805a8c0b272c1c381b30c0921ce442819710e506f647381bd11561ccc39d88c927aa23b2455c8e70e8e06f687488e08367069c2ce85931a59) (ReplayFast.packedGroup 6 0x5f2416c733011920a60d49172904b189c35688d2900b14fc3af47e789ea1f3e1f987d68f4f15041c7878707d605fa3c9c50f0bed1e063ad93988e5f157c2a085828e2f0e0483347138ace4bda064c0c90e261d1439f8c508e2703245fb873717f11c4618e832116dd1b7e01e8fa28daf14fc38946cd89ce464c03646cb971e30d43588c448d9310a42da8c610a460f92361d3af020d1afe2af82c320311ae61b883c28d6f0eb444e92b903d60d8436793ad05191abe2b484310a96070c352835f06ae406422f817e8d4b05947d385288bf70e142fd46698726500232dc6270e6649da106cd97041a3b52319c63318161d0460a464980220414084808127bd18f61c786b28c6f0a5c93746338e761cd4604461b8ab644ba30cc2af039f1e4c0e7400980121aba302c009115d083e004820e8b53002443a45a3801222222d0c0090dad0fae00483ea840f0024103459f8012168a2cec0090c6d166600485a88b27002431942a180120a822c3c0090cd115c600486ca89cf00248ac44ab8012383a22fc0091f1d0fee00484aa87ab00245db436980124d6a1aec00928810d360048bb88617002435242fb80120d3217ac00922650b7e004900c858700249b142ab80124cca136c00926b907260048d38838f00246e441c580124bca05bc009016d070e00482fa837b002449041b58012196a0d9c009113d06a600492d6834f002435f419d80121ae208cc0091fad04460048dea80e700246ee405b80121ada015c0090b4100460048010801f00ac865400d8012186c2f1845f0d4900260068009038e071408c820500b604440d4819d00ae508c19e899f076e3c442cc8119040a003c02d81c3038a00240ce8057246e0f540e38111067a3e0c4478072833b067402d8119040a071c088833d0d9206a40d38eb510ad069e02d8111023208140d3833c833b016c0888119040a0cf40ce81a787160fea0cec05b02320814088833d055606a40e38eb510b60464155805b040a04440d9833d0352071c75a800f033a1d5400481c30e66003429385411e22174435983b500de1f9c3d3419d80b604641028111067a06a400781c7033a06d40b29195034e1d7a0dac1190556016c1028111067a06a40e3819d1d6a216a0cec05b02320814088833d0b3a164c1c58389071a223c324889b118e232c316819c836706a402d811106361c5a0d4c05b02220c2a0cec119038a070c78c8ea904163b32047ce69041639ca02dc5990b26071408c81c30bfe0814308800f0c1a1a4c02d842910d5016e08c81c703860cac19488c911763e0c02d4073801a023c08c889b10aa01cc4324111801e0464102859900b60e0c46e800f078a2212060c50d2031026e2a0857e801f026c1e080c1001e046410285990b2607140e381c30c1a17fc43b833d067625a416f838d232a14fc7e28019199d026e060800f034e026a060c00f0182016c464819d0222003c060805b03521c5491988708353044400781a9072623b44378c91036906a6088800f11da1c44648888103522382088c00f0182016c08c8111036621dc10281c5038617fc19d81c7067a0e3434d8019232a499c43841b3823208142cc859310f5044600780c102321b7c088832b10d5044600786ed0182016c08c8205067a0e340e3833b1d6a474c42d400f8366003c02d838302325014313811110ba2c0c10281c50012070c0de923700ae017406c86190512209c2108830837b046410285990b261834007811900b60e0ca02868d0366189c088885d040a16642c986110c320a242ad8827083e09b20d9c00f00b60e0ca028b03023208140e28009038621dc99f8057037a03641b4868d1051003e08c82050b32164c0e281c70386072400781b3067a0cec16186bd11aa345c68c8877267e0bd415c86110856108c17c84d68367071408c81c30bfe0d7400782050b32164c36688830c21003e08c81b3001e0c2e302811883670d7446a88bf0365003e27381c9023208142cc8593038a002400781c302560c2c19e82c30ae2139c38b45718b0e23542b845878aba281c28a858289cf0724273811906ba071408c81c30bfe08142cc85930d9a235445c800f11b60422273c1670392046410281c709ce1b3468c90ec89cf161c46a84e72185161e08c82050b32164c0e281c30ae321dc99f8aed0c21139e08c820506760c0441641c9833a072446a9307036507260ce85710392046410285990b26070c30884e708560b54464880510d5072608c82050392070c27388c9067a223c1c582d68ae3067436688d511921574637888e89cf046410285990b26167c36688d511721b0a0cec119038a070c99f8877040a166483741198232224c0ce8587037623220aec3a91f250466449819d0b0e2384434886110c6224c0ce858710c204642738541221a23540e381c30a4e05940e286b30ba205fc2b883b702ba08b443987bb01b245ca2b8c1c503863ecc8aa808d21521824118415d912606742c388610232139c2a0910d11aa030c42c81c70386149c42f86b300de17443d388a3062e0f0c3e7878102fe03d486d84dd0ae2011406c815d22e515c6a1e886089cf224c0ce88610232161c2af85410b061d7c17481190b3e224c0ce88610b0e15042af85830ebe1c441c586ef02ca003c3978ae5118a3cec2488469130d04664308893033a161c0e280090386)) (q (ReplayFast.packedGroup 6 0x197c17d8bd780b61a3c4694bd182ca153467286ed08ca21d41fe8c768e270efc0578663099e1c4a344c62f0d111c460dd87108f1302bc3bf879b06b6047409184e70f1206a25dbc1a920312dc61b8903a90c30dcc4304869814a0bd242fc0e101ca02ac02e421d8aca217c10e807b0d9a06a40c745098dd21ac418e829701f6142210ec56510be08740d486cd176d1c4638892d320211c462b687ad0e22158443481af0346276c5e88a57174603245fd80af0efe1e6c1a7811d0246139c119817b176e151c17a8bdf10fa2dc25e8c7ad03460ba452948698e221eb42b681af034621a44edc9db05d251ca388c7ad0e2a15b43888761035e068c4eb886990e6294a388c5610e2a15b40d781a313ae294c057877f0f3621a41a7835b023a048c06484e70f1205ec17a885d0e22302419b926c964f2f4439d8bd696432c843158b26976f3e341ad8bb70465081e83b8206841b083477a420b84163a8a672c6f326d9338e1c1925e9397272c7434ce194f61cec5414cd78b720b5a669ccd3035e2802669c737035e280a105cec704163c0a150cc7b03ee0a82668c23d0706424463d868f0436099a667c0391fb53336160826499931bb42a291ac96c71bbc5b14cc782863a22662c56325f932fe2168cbd8b6a40f230ac5910c2932ee3928b8a997337b411a4c9380b200cc01b922684d709ac649864692c710b430383e6823f047c4b14cb78462516c7ee4cb5834628d20e9c1d3046132c62b09019023a070a26bc4d709164212656cea51d92082c7874ca19daa3c841058eb098531cdc6144c9f8b1a387a64ecd8b028e35b264dc3af047a0e0c7df8c930c3e191a64cc1691fc5325e8f88268992b131c4184c9384d616f41324b83890a2e0a648c525263e02325eacbd50e6e2f5a3a2cc910e8e1d146254c8f991e1d1c39f8745189d175e33585d699232fc43a08bf6991f323c39b873b17e5323e5fa874117f532265fc873b17e1321663c86d29907075c2cf45c58b3a171263fc1a925452dd65ba8a8098f313248614941816a505247dc16926bd1a86218846122e2167a26dc6a109b5007e00f88fb01ee25021dec6ef047a0ef25e2c7ff106e2f1263bc05b10dd21de2a5887698cb215c3b34c5f80723f6262dc38f02fd30ce8ae84da8ceb36c46da86751b65303e89088d28e23303c3888ba096eb2dd45354c0f8e22303a406c80d01e511ee093811f002111d623d8474982b07447c14c0f864e2d9a604cb6f17ee1ac45ee4bc59306251c37e8972978725cc4c186b1128d142e14c8314868b0d1428542bd80020af25dcc39f075250fa5dbc51100d92e5e88984da971702040084b83871e143c246810902fd2dfe02c90330062063a576c56515d90b9e0f282e696ef48fc953898895bb2b749f78add27ed2dd63588a3696e72a043a08a7a96c32a0c39b8a809693068c48a4b3d83462422488c1a31221242e0d1890a960746644b54aed87763e3480c80b303512b765578c009573099413485b123dd2abe2b283b1152b406408e81c318fd23a61d8904490fb0c7443e48c790be0aac0e18123035241cc46342bf857e478c469859111d1281e0038108939704dc724499f801603a48ea498796aa30e20e2c569238a07124b4c007080124868118b3c91db13e478b427783ca09da475d313109123863ae8fca91bb22047e148db9f6e1bf246acb8b0d6230ca466c12f06c6039c8a94291852206dc4bb4617871e22ba148c2910c2d232e20f86989193126c7f448c5875e0e0c11e90e3229523069278cde8c770e04904461793e206ac4bb44778ea6515a1a1c655067f18ac23b88190d120d0c19f8f9085230a44537819f12ed10be1c588ae852323042b88be4836b10bc020846a817308f41c783bb02ce18ec87b81b50522185c05c80b3118a3e7a463c43926692316289836891873e7c7d0812e918330e40dc8976917f4cac13648bd82262ed245dc42108c922e694c81fb007e45fa458d14128522262457d1e50d7f0edc35f806322a922ae95683eb1f79229e1d683312089228e2a68eba913f1d5c44ed1d307a119a629e87988bf70ec437685690bf619a47c6489b8ea62b72449c75b0bdd1cb61dc86db0e590f7e2df83de911f1b347c648898916470a312c6570c491cb62b3872c910b152c0b284310ac223dc29480a50156123400848778aca059421888f70a5212340e141958aca06a40ca45b38bba16cc306487190ee3e6443881749103020c00845b38b6616c446945a1877e168243fc565090a151c0b2818f1f1a08cc0d4835f22311abe05a86ae90f70e3c91148658aca1b344324877a2de493c469487582ca46b49648439023121ce2b288688d831b0490187970b5921c68c888d290df05d42a6936111a521ae2b28c7f07623ef495683eb20311b062a684850d82040c27984ac90d315340578865831e08cc03d81a8841f1534107475187661d447e54731877e1b6c985472d8e5a1cc4331876690c33e7493a485f891a047407f9178841f159c107421d843a1b3605380a10021146612c83b70a8e06347c6811b0a32139c366885c84b3029c12c485d823243e242ac0a710a9216e1c283b10b0d06fe1c9854d037e05d464083e70b76234a26cc0372832136242cc3b101824602175c1e505d5215e8618fbd255a0fac8274433886600aa2c0c53f0eb2160242ac0a10232) (q (ReplayFast.packedGroup 6 0x7be0fc81ef0671140e2398a7a824f06ec0934175a76205d2093c1a3024e294a276c0a301520042269cb9924ea2bba24ac62b13390ef62b68c89234a1d1c62643a595061cfc529420b8162199c0718a7f25964b2402e41f7953a0ca4849412783260ebca1b8fcb0e66411454281a3024e082c7de8ccd00de07dc71883bd06664ff43138a7b08e6140c40f8a83148a15441d288170d16194c24a8a7f14b50ef60d18193286e2a142b68127041607dc2a692ad0dda0ebc822816506724164084848d01621584866852900aa088427f828f08aa134a0fbc3af208a1b040fb420b832650dc54281a3024e15b41d78fcb0eba1edc3378a7f07c107de3248338824f15b40c983bd075e3f2c399852d114e3e140ec8add255a33340938e310a5e46fc82c8a07091a02c4866805d07e617dc9218c330856194c13f86cf041629ea093c193075e3f2c2b683bd114e3e1456e8ccd03b21ccc0b6852d144a07dc09380a9051e0a2c3298361062a1b3c2d9886d09da18e4105c47304161c6450946398a5a18e440c8a5895bb2b740c943bd875e3f2c91283bd0eb92b762b68adc8c9333e451243bd870a059404386d9077a326ca2e80e90152192256ed3950eb92a5611e82ea950b064c1d79437208a02c4333924301c64e441474a7f8162490a51cca1103962882512c3851dae1c94273481988da1c6236cc0870db11ede1d790450e230e146608ed70e4a0ce467c84e68b5302c43339288857302540704193832627fc3888779032621d20fac1af0346264a0c9c711032607d41d98a2483eb4fe4388877903ea064c38881af03460ae42d4854d13350ae60d18a810e22064c0d194370ea22dcc1d986ef0ada20643db8cc11c623e1c5bb8a390c56284415c864d148a079476642b999820e140b28087208a517415c82c501fe2ae48398cad246e014427f4a398ea229ea4c6c3a1252d1ede3a88a7b0c56291451b837910fa380c535883d0f4a3b5c0c087b7144120667c28cc50ca6068c3a88b7314f628dc23983791031064e0c9898d13ff06e44b54911837224424c6c7110ef2064c43ac1a314c9064e0c98adc8f9306e459e41938e221de40d1819314551c7e2b6909b1691064e3888aaf0326147a281c52d0fd21f24281451f83462a0a0c9c1a30326147c39d8a7a8a3f147c56e4717a26e192a297d2ad0dda0e140b283ad0e2e32648df451f8aa2068c4ff852d0a3e11cc4508655109621343b787e90d1215dc51087a51c61147e0c981a314f507d60d18a2a8327064c0fa81b9127107d63888875034628ac0c9c711032642ec0fa434d837224020fac1b927de1c440c987570ada07d4a1b41938e22064c38f81af03721de49df89008327068c0dc891703462a0c0c98711286e068c5b0834d0a3d064e38f834d0e220eb40c98fcb27b1064e0d18b61035e15b42978f8507a20b644ce898d066208ec0c994348e3f1c44557871e944b159454a48758762159480c811d0d9a4d4a38fc1b90346245c51281a313fe0d343888a8303461ccc28fca81075215440d181650ac2288493a88351f121c7c38e86530d9e324496488751c621fe423687c107e64c7c92190530a3e2e5c7ec9180944b06e40d189ff0e660d3438892d3122e14be96988a71f0a2a042978a25150a28e4509823b0c620df441e81cb25b114be1d48551070a0eb41e492d302ca15845109275106a3e2438f871d0ca61b3c64888751c621fe4236852e90eb151c43a91808a5f1f041f9931f2486414c672851f21c62e5a0c9c1cb03250d36388834d279a0f449cc835b15ba068c5b09437010e149c29782c528b90d363998add0e22068c4ff8ccb010e1e94286945d14fe0d341d8821d20b240621a6cadd010e5174399852f01fe03940709323006202941a6452f83462b743d28e31199614442974a7f95ba332c28887a525a63e14718852e8e33154465287188a5f29ac5408a83146e1bf42a883a9106a14bc7c4846d0e3e194c65d49ff8e2250e456e49fd8c5e27f2435c631189d18e64ff886b14fd0bee7e5808706b60f44687945c85d70e140438b170a4d0b7e19182ea83eb31f42a685611f960b7c17d9181075a0f4427f82c9021241649c790e680b749dc31c88a303c231f431a805b070a3f2c1d683d11f7a1c9419c84e70c0207d4027823099cb0a047be9098999b15342d44cbba63e296a542ca8524ea2892276c4ed14b52bd61bf8379131921be881875c8a8b18ac3178a22838f18ac3178af4823f049408f81c685971bb416584390a8a059467283fd07fe016c43742df8eae15348c082fb05bd2f5e32c8bd696071cd49f5447588ea2c0a1a1c735068531de3a18c76840f42dc1034c8f871e32ea165c16527850af616582bc8bf71de42fd4717875a1c5a243c6f1090d2fa627087ec8c4b0e943124bd18e8a3fb2472cc8f17d1136620e84d8843f4ba410f481384422392280c2210a011c3619986c68db3452c11e83af28860e0c666434986e20d22312c1170db1133e2679042834f0e64409419d8e9218941c68cf3033a143c3868639034e16748e144db835e275a16fc3f30ac20e4c63e927719f64b3c89081a720b20b7c26d42fb872615340b28ce505f60e4c96481bd17a12f5e32f8bd6986715846194cfb8d8206fa679c38d033a1c3a600c56d13b7276c6004c778c56484a437c11910dd16b604385ac85f7) (ReplayFast.packedGroup 6 0x14ba222c52d144628543448a1e879b3f1c9a5844486bb1d341e64345824e1de44bb41fd8ad60efc99490c3209e059c37783872436336c14091168013016c2968127034600241a281fd1982137c24b8291121e25542a783bf0ad6413c861932910ae043c4ae897912b211cc31585770ffa1ffc3f888370e061be436786ad038602d482182a319060d7224bc05b03fa068c1c4808702f6168452943458012068c02d812703fa0e3c1a28291127a243c1df856b10ae161c4ae8be912a90d1602d81270f4a48941748a2d149a292c5f48a5483fb06bc38a8c008013068c02d86ef024e15b41d985d500120d1424b8165198248ac5aa84f903fa245c2b590c3265229cc4618f1110560bd4a2e825b1f0e4f5c98b892483fb0e0c36c88e1010e41147c3945d058a325c55c858d03fa32b45084497a8724fca1a2c5d507060ecc0d184972456141c4bb854f09c60d1438f4507a456238428f44978baa0e0c1d981a3035e1bbc296849712ee23d447f88ef0a9e138c23981670ad6430c9948577025e1ffc076883706da4e94481874d0b09125e2ea849680133e1402d85d507060ecc0d1852d024e141c91585fb12ee153c271871f0ad6161c0048bc50aed1c7e296871f12162464344c473148e4e922fdc05b2456049c3bc851f94de1e944df4507835e240402d85d5024e125e7e38779088b068c0d7852d133e26644ce854f09c611cc5238a5883270e840c942e7a6e2410a150c087071e18f40bd82590a2603fc8398eb480b706ec02d40b9a0b24e6c084405b8372016c05c895a838b0edc0da40b980b602e40dc8984836b0714956419386460b9a05cc05b032606e4093829109c6068c05c81b50bf64fba0dac6ed024e0a4445192ad036a0ec40e241b5870a1544296891508e615dc3fe8f8910a222844868909075a08f41508c99016d02e605c81b9088a049c1488497036a211a24bcf85092d11160938291070a06e49fc83b1068902e6093829127f206e427185510a5a15b405c85071982147c2bb93ab0889147e1d8855108e625c42b4848326a6406405a810f05862f0442884b98da212e2222c7fd1f1221447c284448a0f06e4093829127f202e41d884e3070a154429680090aee408c283400988e600244c045078ffa3e24283893b11422602283c7ff106e1ff47c48507126e4e944984507914200264a28be9001225c2222cbc1114224ca05cc3b1024e0a448228317088a02e47c28f87092e21243de894f127224940f29300892f21444a74445824e0a441d88385068b260c4a38be9001225ca129c0b5058509468a08899007e04aa0dac83715c6260a0c9d3f500b714b4093805b0326094412992d117ce2fd427184730aee1ffc40087e30ede147c2b480af0f360d14580862f0ff21a245fd86531f7a4ab4037915f036a11121a2d2d117ce1dfc1a7852d08e615dc3ff87eb010e1e941a2817b17be141c07a8496868b20dc91287a517f62f7c70184830689147e128881904a71de428f42518326016c29681270aa2094c12887b7145611cc3f484e30aee1ff47c488a110a22a123f4c92108e61544296856d11421954425884d0ede1fa4344857715f21e944d34a2b97822f8c42886d11152045c4248b6d0eda33047d28bda8f6f154429687b708e628ac27181a30aee28ec6fc87fc9457068c526425184a60c6c808417586ea0ca40e5934f04a201bc1a581748f6f068c52842538326016c0d182530ef21eda470c3b1010e332ca2e850d26523fc480c47b78aa214b409388e108e628ac27185770ffa3e243db4a2b824e29ba470cbc114da214436888a9022e212465a876d19821c0c53442538346064c02d81270ef2229c2b6881f070a15442968a7b08e629bc27185770ffa1ffc7c487a3114228ac9048f850eba3ef4510806f0c5e28dc51c8252903f0eb491288e0832750dc0c98a7f09c6153ca1b805b0a5a1de40d789d508e615dc3fe8f8910a2207a542d023165d29fe0939439035e274252ccaf51c05267e0d781a3132918d637684db9f7a18d403d82c30e55016e02d8127133e136a52bc18f0496036a4cfc0af06361dfc3cd834f133d28fe9248ba0933f038c125931502fe1c9426c883080b7016c80844db89b6016ea1c812700b521a654181e9148a1b447474839815a2adc395850d10724604387c24b01c512660d18a6e80b7068c4cf877914ae147c09684e3070a068c296856d0f6e211c3f588690a9a1d5c956870f07a203d43568ffd23a61264748805b022e28fa434c1a31502153c271852d03461edc42687e90aee11b43e08847106e49d451080870f4a517407080e500a221a40d189be94af0eb43fd8f8509c6153c0d189bf15021e9452b87f91441295e512846d0c921f024dfca8114d62fa451b499f8ef229ba41cc2590a32046c273883891f3416495648c58156014406f46359f7a01ec95683930a9a05941db825909ce04641b4899f0c6a303a324c0ab0c9119863958ab70a3602b41dd8167279a452c63d8fd5118a334401f866121ad207e18d89be9033068c52b47b790a229120c9c77917f1049e09381930f6e408c4884817839618b475447b78326068c09392b514c91d1e0d781b911f11c663178bf2824f064c81181268d6f0cc435b46c180aa0392345c1cb1d51192602880e28c7323ec8df4127824e4fe22d9ca1f0c6229f2297c7f91501)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x29d45dd8163250a0eac941471fa7d205d432d871f0ca62e3c1b8838724be4ab4058888b01ce2b3c0e58de71cc2061c53a471f86e23ef4037838724be485c3998fc7188e30845c7862f159e4d3c3d0936514e905d61b8877914ea2c6439f81970e3e0dc44fa8175266e2d5a0bad2ad01ea311c39b9285108e1e8c3d88b8f159e0dd419481748e7f2c640cb89f50e3e3ef40378371070e497c1d18163171e2d5c5dd8c4718420dd414b823b0dd618bc8f0473b823612aa39bc73302c10dc61b88bea8e3f0dc477c8bea840f02bc2b490eb040e41ea381c4e5180d1be60e58a0c8dc7159c0588fd2864b0c945c746a7a7a20ac20bac17503961a9a307c5610112059421888850c1d1a9e41282b48d3f10e40ca463f864219021b8cb190d121a7c9a483c106e218fc8fa81a1188e2eec53a864110e630e234fc69f05d20f04527469f8342215c53a463f834218fa344c1ad13e914661b885188ccb43d418a465b8726153493e81e08baf072c552425584761ed43d881810f9a095432d8b70833b1d242eb819c8caf02ac0084641873e1f4a31fc31b14e9189629a924a8c331b2c95b4325864a2b3a2fdc59d111117a611f92548993171c3a984c9051117563ac92808b0f18c483045858a7e1d642c1457787e6414c57245758f3602bc495913f22da20c22b9c8d718f24912297c6310a5e49d22a8c5410abe1dfc3cd80af06360d3c119817f00f6039c0d493152879153e99392748a5f388c41e452d86fe154c581451f8c9a3c1228cd27b0fa22dc2283c565176d140e6748c6520e9138e36f846689bf1d6c9e644db8662455a25cd23f0d31126694f90030d35125e1c58d2f01fe11d627386b285430874150444985320b5a1dec0af01c108061009090848f325c1b08cd6841f02ec0de41fd8a6a31da02dc6d300b61b8a004c3bd001227fa093c3bd041e049c039800910ae2442093c009077a049c0dd81b912a5049e09383bd041e0a44039800903fa15ac42d8246877b07f41748072868b16bc30c42df822e045451e4247985a0ef45c041f5a186413c08d86cc838b07144dc80fb13bd071607b80f916f101ce16f82470012049c2a8807303ea0d140e281bb035e2f345ce89cd09c622a422292ad16d2120c0818bca838b00240fa8073037606bc0d189cd038a29221a2c73f164d07d6039800903fa11d41d881b480e715441238009024e11240dd81af034606e40398bcd149227344a9831b173a214445481170da221245b4876d19823e945e540738372002412384490aa2049c0fa807308ea0d143bc894b10a222a408b86d1109224fc3b68cc11f4a2592039c1f50ef2408c1d8856926a6406405a807288eb1de43a341f58346002412384490aa2049c0fa891114be11d451e88511152045c3688849145e1db46608fa514b911d65338a630ada207c50c85e9106a3e244508a270eba17ba224c73b1851111642881170971091e16f8247041e002439f87370346112422281fc88db1ee431244498e662f549df8a66888b112450b4247801230bc123820f001206ec0d1844508da227c5244445824e00240dd81a3088a06e423a844912a62da423988a9173911d60d181bb0012292451788a90ff60eb451e4445888a297a239c6ed244a136a236cbd308931d5c6114445a1762f32123c1bb0012091c61742df801230ba123c20f05be091a1e6c8490eda3e9216fc009024e30745e9820f024e00240dc855103fa25ac1d88f871f0a330441c8bad10a2045c36888490f7a1db47d28b4705be2aea123c1a30012091c5c081b9034600244548a6512d62eb4004835d185a0ef65f48c18848f049c1488bcd0ef2297a107c1bb03fa00240d787470ef227320fec875001306ec0048733048e083c0fe8445079a4d0c1de444583fa00242b684450e7606bc4ed444583fa091c0d789d4879b07f41238745001107f610780090e664efc1e6820f00121ccc0938445279a07f2222c20f048e00240d781b90ef2241439d88fe879b083c0048733277e083c1238009035e06e44fd87410ef2240a1a2c7790521083e1a29437079a083c80843cd848e00240d18b72868b002412381a319c1091e0048733068a19041e6405ba03a195c33286d3077e059c377869f0d4e3ee41b682472132016a1e6c3452696433a1d2c1170da23e921aec2590a3202840de885d02320d4427382c324710d161ae80090e66049c2b68345079a31f41d28c23037215d49568fef1ffa18d43708bf9159a28fc7b343a5824e00241a28733079a31f42b681a30ae64ab41d28ffd1f960eb409686e110d229ba1e6c009068a50dc0d790bb13ad0d16399856d01920d141d88fcb19a50a861c78087054205ec66580ff0a1a1b3452b435d86ba002439983cd0c7e49dc0d793cd13ad0f3600487330ada4f34064435d86ba0024399863f24ee50da1aec009068b068c5b040098376002202dca73089100260dc800906ba0d144ad805b05d20d721a2c05b0ad6049c2b681fd068a138c1e6934b10b6193427c8779124e11d47b243cd868a138c2a7812700b607f40d78779120623cc3fc8473269623fa1aec1a30012294c0d1805b024e0ecc24c84e3079a50dc1ae854f26962884281852e879b049c02d83cd041e049c02d84990a9e138c1e681a326961c7c222849708da11cc3e08a3514fa2fa453486491449125e271854f0346) (ReplayFast.packedGroup 6 0x85c63148db91ae10b246cc9d50342266246bc4f723ad230e0cf8a52917f068448b48a18ebe48143ae48798aba0a2443c8582913f2fdc0d081ad1339227611e93b51f611c7e2ac879b015e32542c145758abe15d438f485589ea215238fc58305d21d7a020c5410d5e45cc0c8871f0082457c0bf46a58d4a070c96247a78f4e430a44cc5b120a91bc637886f30055222e48d83231291222600489f4910f3f9446c91de910b115c26048758a8234ba434ca8114ca0dec535485b8116337a32dc0090cb521562ac925c909b00245758b1b195e2c3a425c0090d8e1b2c7a7484380124f9a31ac0090c690c9600483249073002460346a780121a9a067cdf7019e3b9a415c8db11e118660048618904b209441587430e723132415cbf10e6a2fe2412cc4b18a21cf45fb481f8d8e352a40cc009154a2b4c2a78abe9003002456747ff80122eea3fec00916311fe60048a748fe71d0c5ca47f180122e3a3f7d17320320d3c81645038012140a2ebc0090bad1fae004937c8fd318b43158af68fc700245ab45d78bae2bca3e9c00918691cde004897a82c300240b0465d8012311a31cc0091889168e0048bea8ac3433439b82a500b90dae0458fbe83771bb431c41b988623eea080c65d020106be243816906d615b42d141a381d60422004c561001206ec0d781a30372275c5298ab312b51af63b386bc8ac31f4c3bc856100111f4e0dc93f9001206bc38189008fa3480441a43118bc20c421cac39513e1148e2918984865300cc09542b586ea072c19482b48e831d045fc47cd8cce0acc0589426820317441a7817d011204023e4c03301c51efe3bc87c08f7b2ee45a183a117451ede17487c08f6b409415146578b5e195a3a8c6d10ea11b4e10286d281fb0ddc07e44458aa6111231bc5330c6d1d062578a3e8db31d04621437196aa0dc22fdc5910bf51a8636c8a94823f0edc08f44e989d24c122f4c38520d90a9605582a480e701cc595412781e2049a2d7c07d0bd114261bc85088acf159c35041cf8b5e073a1a2c01b06890fe61fc8a5a8f6318bc34547ada0da0d4c3d647af947203f453547ad8162481a38cc6310e3111063f187eb08811e8e3588c2c8f4318b4618476f87720c52149c2931dd901d67f9807486330a5c18c908a8e9b408c49c43958e9a280a140c3950ece0a023a8c8eb10a11d3636889c68e9301fc3a4443596422c3203fc243014610d403f806c8e9311cc07180e5015212aa3a3d34500b91cfe98880e28e6f02c447b445188a20382398c4091eb11c7e2b4907a8e1f365c9e48f2082731c3c09c4607806a015a301c6030c0e00aa354c2f502f515860d781a30ac24fe22b6c0ab014a0042234c6ef0ace11a22b0c7e51335134e9278a96869b018c00842a9814a118a152c561254101ce5968073054a1f2400487e5034606bc4c542a580e60a94004856d156a51ca152c0731755057632a823b02b906362698b8080e701cc3bc873082030d7442a810105520632093c6a9054901ce09380730699049e0dd8073024e1ccc9df8b6e824f01cc38f81268e6301cc0dd8b6e8e3f01cc0dd870316dd1c3e4e5814f0286386a381c5690d5e4d4a369c1d90bfd0d360d781b911e904e66bc8da3027235aa039c07305d20d320c9c34b032501ce0dd81af069a1de40398ab513ad0d360dd81af0f5a0ec400488bf0699148e368894e87bb059c2b483dd2875121e29183d701190f7624383dd03910ab61df8505198a1cc436d81250a160cbc6f442a9a62a0372149ce3505520ab475482931e490a060b386ef077e4074369904f0502430a37cc29707421dac6f846a78eba058207ec6fd0d6203f4421468985d22392307c54b0c1d197642a887e88673fe41ee84328cb74dcc58d43059b3e0524721428185020c12327cdb11ea2102c6d24635943a1be4519447380a200421d2c5b9257a193a1cbc70318710e3603d87f30e410676125879a80b706743bc805b244a4fa21b8d21f130d06765f5805b244a1a220bac08b0a9101ee2a983a480b701ec02d81750eae22741b8405b97d61cdc03d847300b606748fa86890fde30d438a88730dc24dec61c84f923a613847a1419d872e1cda02dc07b08e61cdc0ba871f188e0e3480e819d0cba016a239c73700f605d43998749035a311c1cb89f5177608746608c3926b230d21cbc1ad02ea18d44fa42b38cce443a12ac0a325a901ee58c825502ea01ec1598371a1764fa2159c75721761d447e5854d230217bc63e83d1072e03d43568317188e2e3c1ba829705661ebc5ab86eb04761efc0b18a7484ab11cc5dd407b97d61a2458c8473255a1cdc03d8aed015a1c3c395407b88e6196c19b91f500f62e3c7de806f255a03d43a383751f561cfc1b882550d4d01ee39b8fbd00f64ab41c9874d0e4a046436692c68e9b1cdc95690590f351cde39b8bea8e8f512c554447382ea221c5f584730d111cfe5958fab15251cee1db8259031a1cec070447382ea11cc39bc1a114e91c7e623900b02eb05d461f437195360a5c552417586e21de40ba42bf8fb2466a0bad3e906e205d43f28cc1037d05d61b881750ef21f949f44175963205d481193e9171e1bb41b8838702ea0ebc0b292ad0e3e0afc1b6823920da0ce439b8653070e1cfc836474581624c2239bc37506e2485c3998fc70e6e311a39fc0b1051e088407147378dd6)) (q (ReplayFast.packedGroup 6 0x27ae251942a898b131420c90be93af155c581493b93ae195e0d081ad133503761c4808702f603fc32b80dc8f731ee455648d991b206b40cb8a5084eb09d42ba432386560c8c5d048d791ae3f92498c2df0226297a418c037084245b23e5c733244220923dcc32b06422a9a13ac1ad0729037641880dc8327239418f8865122a06b41b98905121624c44e2903b0caa1f2c3dc819304e920c61c485af199605ec17a80371061245649d81ad1229275e529819713ad17f62df86d68337066c5e9443b8d9a45ca0cdca6503362792135c511230908fe28885fc80db08fc03e806d087609aa37cc19913f51bae0d08bf0834f069c0d08a7a8a132e5407d89ea834f25fc18d897f1206069c5e089fb022e0c844bf82e923fa0f0491884af0dc22d7461b8c4d163e330437586d1172a0cdc69286f8834f240c18d8a1909c22f040d3855f23fa31344fd8b5d077e1504918885726522c7c6258497047614cc2848b949433138424189fb12060c6c5e0929d08892856242848d021127f61c591e510ea413c1f590c293f3240c5f889cb8eb2312a4c5c98b11d6272c454896487a71d741e9904d079d278e0d6895493631d749e54865933a06b44fb4741835a242a320c8e50ec63cb22baca3f0e822f9a1a0c2e913620c6c609873d0aea2e9c1908c050c820d049ce4575907215d429f879b023a21944d8871f835a27722bac8390ef219cc3af871f0ae926c63bc8bc8900b0a24402857e873318b41be83990642492a439c73d1825213e9e591aa863347f443989fd05d20c645a88b3b1696213c18d8b30909f1cf41cf832110a2213c3b981ad0d7228544d8431993c60ba44fe89f90e7a47f418d879b021e2d4c59b81ad063226d46608b2c942b48c456f49fd90e647f484f8b4e90e7278c43989fc8e3f1c7c14449fda3fa06b44da487393fa0ba450a8673250221cc3af4a15a3fa2d4a4fec2e913c627e439e84e1090611148fe831b166d27e68fe8b5e93c747f45a0495f92be016c49449ad8e6a2fa24d4c553079a498a4a1c7fd03961fc2487c7f90b73030444442d18b720b42474c55b1e7642542188ff9011a1f1a435c58d26cd1e8653d8a810c56299221ac43510d618bc3d0486b90d630aa45cc9a90c5a279a2a2c545143218b453345b38b66298a455c9ad13fa278a42cc115022e290a381c169016d1c063ad92088d67000c972836706aa007431392e28ae30d9400082ce8a0f0c7414b86b10e010e863bc8736847338d40a48d8e81832abc0604121942a27e443e807281831de409093c714e603041c287030ad20d8c42c817a81830ec41c283c90762446c1c283b10242030404087790522408c2b891a707d622ac01c91810a0e24345c58c8f0a56253449a8a5d12de0e8411c825b09c214244a183331172015c48784f9262d030635980c10a1a4ca2289cd95027a39ea090c3b12236046c09090210236048446e857111560fec289945d171642a44744305860a05540a58d6691d313e41b88aa1065a1b2c3638dbf02923962289c12107f60e141f586b30a26416452c82f4818305ec3598ff1018121661d8935308be4062283c0810762141c8c088590a1a0b0c994812f01ce4ab4474811b070a1c9406183b109f20dc453480d714c2362a534c4f91e0129869eb8f870e1a1b2c7894a5d87620e140b28a5d26a64064076845f06da144c8c04a5d87620e14286851b1932460252dc3b70586446a52cc0691d6928a62d18a29036e068439b831b0ff124fe08a893e94ab016c3b341838716060a28fca2d0a3d293e2da85bb0d3528ae5e887671456212a525c90903ca27c2524d2371001291e1a8931a801300241b9924a948324cc39c8930947b10a41f246b5a1661ad2303c2210c0d15762ae87070afd002600491fe947700249d34a3580124fa21cbc009072d016e004805a8d9700243654029801200a2519c00919d128be0049074874700241d14a2d8012307a515c009272d28a600491f4863f002418f4a2780124cea511c00914f1287e0049114943b00245d8494d8012253249ac0091269285e0048a28942b00245ac447d801211f2506c009188127de00489f693ff002461049678012259a240c009090113be00484ee93f3002459949c5801227124fac00916c927ce0048ba493e300245cf49ef80122ef24f4c009177d25be004896e93c3002460b49df80122eba4edc00917b1274e0048b4c9397002458849bf8012300a4ddc00913dd26e60048be09367002461c49978012265a4d3c00914c126860048a40933f002451949138012244a4cec00917d926660048bce93170024575498780122df24a1c009128526060048b8492fb00245c4497b80122daa4bcc009172125c60048b9292530024494496580122bca4afc009163525760048a1c92b30024584495580122bea4a9c009158d252e0048a9a92930024549494580122a2249fc009141924f60048aa492770024554493780122b42499c00913a524c600489f8925700244f04923801226ea490c00913d1246e0048ad292330024562491580122682488c009157d243e0048922921b00244be490b801226ca484c009167d241600489f29207002461f48ff801229da47bc00917dd23d60048c2491e7002462448ef80122d6a475c009163923860048c0a8c7b00244af426f800e09bc31e47f396de1fcc5cc42179a06) (ReplayFast.packedGroup 6 0x378473380a9037a0e92187c2fd056507ae3d681eb07a10b667758ee5005237da0f5c6250c8a0ed48228f8520da0d441aa835707060c3418781eb050e108c03f86651002076439d80e308f6027c31a82d90396065c491466581c212ac07785048c332e540e58b1e8a0b14f4218884488473e141da906d06a20c34143838303d607641c3836f0e66194c30c85050eb61d4c33386ab223e19948ad842308561f5a355d06d070e0e0c1da85050eb647f4822869f8d3e16cc0cb88aa8d3f33bc591862f1859199e1da830d03d6199c344c6890d3e2a3c561469f8c5a18ac5434689984e2a2c3188ad68ccf47f41da830d03d641143338a110ab6038c07082b900ce118c04e90270a56418456c4667a3fa284c0cb89a48ccb3bb475482151e31141683683831f0a0ed41a8830d050e07ac0ec904501c620042828943013d14162828a348c8b0ed491a462584fe452230cc68f0c99174e1da86648a1301b447f44e9941a142447f806d09d114260d0899c89d326740db890c899f1bb451f44878ba644a2235c149027a386a1d4cd6b026a35e2107c97f041e256a190c3a906b211ac243832088d700b42b2846b087220a2243c3a9005a186c0c581c30aee12348c4942087ff06dc4b043a99962159434f846a864302d463f81c2859f3b9c0a58e2e85972e5407b850885870ccc16742ad9792304439c8c12841f1cf44c24203846208dc17f8202840f06ac4f241bf93ca06ac4b54195836e3022079c0f31dbd04e68298826824b256c08fc1ad120104664ad8321129d02fe4bd899d13b621f44f8407d80fa24241d488f680fb0e7c1cd88ee805b0b0c0b3802d00fa33241658439017e04640ca92cd17ae119208cc2c3005a01f41c9820e817f28bc156407d858600b42a3848501820ab406180bf024a06fc21c807d07fe115c22a81190a0a081c267833701921d8402c813880fb0b0c060802d090a151c1568125037e10e42928167017e01f424385050176046408f44878ec2032451483371e823cdc41c8049080e368c3648f48840f0b0c060802d090a151c09281bf087206a20dfc56502ce14a45b180c9011904962b283f310da25040d4402d8586030451480bf005a049439686cb0d8e0cdc7784125805a215c161402d890e0b0c0df82ad058603045198a29017e03243b086cb0d8e081c19b833d05b6049474c802d09fe13a430c402d840a19cc257840307e618247b08f7b005a2f1c2e586b51dc6086c76144878586030405f81670a96121c31288770dde1bb480380c90d96207a243c431090a332424384690191189616180c1017e13fc274807d10e2186606487610d964992090c12113a515ae07c898085870b0c70082ac858714b4156c7370ef2168c0d687891111048e02d8736817f048c02d828102463f1c05f4123830a048c1de83a1024715ac09180bf055a059c2d18bd10c8a06dc174894d12fe2434494893506420e6443085330586259a2b5c0bf26961c4c14041af836e1cda091c8c70246061447e83bd035d0eee0d589f6835f1cdc091c2e9017f15ac53481230ad61de42d1821d00da06bc1dd80bf0e8106be2b587790b46087403681af077706b448241af8ad602bc070856b02461de42d1821d015e1d041dd866725aa0252091c56b015e14143bc85a3043a016c432879b023a048c0d689c5135e0c8407084ab035e2184495456b8e6e0a04296c185077b06ac48742c3890e25ba140cef70e6d081e0648761109506be52089f683270cdc9aa40a181f6141a03ed04f077e32c2036c77900da02844aa807d14be064c0d78933156a087418d82e9133226e44f8854f11ed06be0c980a10ef2297c036895506fa408c48487d5106a0ba418d88f7106627c20c9c77900b619cc34440a1835a222403e8a5f156a330405085330a6a2782050c07d14be19cc036874303260e6c18d81af0c5a02841b986ff073220d450e8f89261a0ba44f441af86e6016c4d78965156a28b44ac83210c49064e81187e28143297c050807d043a1d0c0d692d3138a0e6429986ab035e2482050c07d00da08740d689ae80fb01f41748779204601b452f805b0ce61d8c4728ab3040e3ca431689e3135d01f63bc806d00b619cc516864d00fa1d8c4728f2880fb01b43bc805b0ce628b4326828100fa168471a407da09e02841df856b2652016c07a823901b221743b38bd10c3101b68118a5f0ef20ef41748a5700da29a4485819280db29a43bc8a5f20460ef41748a57032601b403e879b0586287c0d68a6114cd064e484899911ee26e4296893280db295c3bc867305d20ef4811879b0712016c4728763021e29d4036811b048e07446ec8e3b02de064c4994247871209a4123826494eb0e2402d80e700db1b3403680db0066004252bca5714d316bc0d4879a94af332c286808710f60c6c0578a5694cf1aac3a18373249618ac0d6892a921706b44854a638b4221ea485c74306e61aac485892b12460e6c315832724950ef604583bc94c30c844e24a5f80b618e2099c557026529763a18c2c94b33ce452c8f4b0d023d1a52ccf3914b219ec7a24a598cee3ce2310c62108a5294652184071b75290e3278731082210146d44731882a104c3984a3f8dde2094046464f8c9e3d4420b840d1ea521ce5ba81a11811145e4398c0c8a1f143c28b44498712112250cc4250c250fde1ff83f709f5))) (q (q (ReplayFast.packedGroup 6 0x95c1828d6f0fea0c745e081c71759095e67c805509da004414580e100ce315c82b41ed989a48545e04105875e04143a481ed09da1d1c0714105a13e02748fe810483db01fc67c8010820b04b40518169247212241b285048147028c25290948147437c1d7809d03da289404a800b014619b4373810483db0ebc054942f051633040f6904484ab0ebc04e884f075e0f3c1a983d1041702c446890cc83f302741d780b10e7d02b649882df175102761d7809d015a1ccc1e883cf05fe07e20f7cb75032e3fac5004187827a359a07ec10d093a47ea056c0ad113602b41d7929b23fa07bc1e981bd03de0ddc29c818701fa0daa0edc591271903f607e83af013a076c10583c905fe498412b823d048602c415882b8841703f405683530c8a156c8668f3b00b907e61a9926083b7061c7c2809d075e02b494d836f037a1b3c105914b07920d4c93081f90dba16440ed82b104a90a5675b8ea684ab19cc2e98254841707bc056809d075e0bfc9308353052a0f3a0c3c1bd03de0ddc04e80ad23fa1b3c0c3830f062e0cc414a9229032e1eba0c3c0ad03de47f40c383c7015907be12b81bd015a0ebc94d91fd013a1b3c500899b140623c442388370dfa27b410589fb09b6455c0f789a2841702b412b83af253628047c2867301fa082a1b7c257037a02b41d7929b013a1b3c1b784231402280c4788847106e1bf484f89ec8847065c1b7c36f04ae06f405683af253647f47c28a8113362bd429c836b86d603dc211436b875e02b494d91fd150219cc3ea90e51442189c1b587a0884720fc3b8817100de437a1b7c0ad0ab2095c0de83af253647f404e86cf213e0c3c17f834b0f021c043ad836f06a60734935828d0a56194c2118a2110d2266a211c197135e2804501858713c90d2e0c389fa861f0f448ab89cb189a29ec4158c36856302b404e80b10ab6433484a831320f5095e05691e700de481407a83af208a0c5c45386a10fca224c94d8f850562095c62542b1914e1a841d780ad2536224c3f2864d1f0a07640de91fd013a1b3c21182b1061e26ac1a541bd815a0ebc94d91fd013a1b3c7c281bd086a15844de8a370fca229c35081d9251a06342e9c9ab061d15860de80ad1f0a224c4de4435837a0ebc7c287331f9626f20dec0ad23fa3e140de41ef813a0bfc19880ad1f0a0ebc3c0875b03de076484f85610512178c65086dd085616448c140ad8ba628d42e9843501fa02741d780ad27161cac7ef88b68ba710d404e83af208a0bfc1594435886a3e1402d86a68b731b644814435886a0ebc7e5903f146910d604e8723086a0bfc8874435813a1c8c3d641eb8ffa18b448140fd86620ebc1e483531149027607e805b013a18e207ec3af253603f40f584351896224c5004435a3fa0ebc94d80fd07a7065c54041eb81fa0ebc94d91fd03d60cc47c28a8107a6108e56c8b990ce61f9435081d9185a19343d88b2287a7065c50043c78eb642721a8cf190cee3c6a0f7c3af03dd03f607e918d03d60cc405880e300ba02a43e4835083df1c043ad869706a60a2434c85b1051a13dc0f78610876b14fc02d409d83d6027421a83b502da0f1c056c0ad0846198439d824305710ed637a83b5078e02b41e9917e8ac31c3c8f4933e886b40fc04e83c782da28d207ec09d03d603f41e3816d076a0f3c1a98a3508470ed4056917f05fa22da1e3c0fd1f0a1bd40f5809d02da043419891fd24520f1c0de80f7032e1b1c51c913d1c4d0f1e8fe809d1f0a1bd41d2c19716e903f60f5809d074a1ccc7c283c702da043419883170dea1b1c1da87f10fa62fa407e90af13650e960f5809d052b47f41e387331f0a0cc418b83b5052a065c5354295a3fa1bd4363816d021a03f40dec197146d03f607c86b101fa4e246548ca7032e0a548148a38830f065c53d409d830e06f43ad87330b8e47f437a81eb06620c5c7c283b504161a848f387e503b22284326806f01ea095c158830f0162423c866809d0ca64a144238837031a0d2e9d28ac1102e2c2a04ec09d08c90c3e3268b9b15b610d43458b24856328dc5088a210a8a1a2a12bc2b5172a309c56a8b1f0c6249d430c883b107a1ecc0c082b10696095a15ac37906fa2bba12ad3a50dfa3062105d1fd140626f44cd89fb06f2082c0588561212a41e4866883119d5082e4f2862b0a6a418432982550162424415c41bd830e171c0f583311f0a17bc91489af037a07644d189fb140626f439a8f3c837b0ed495d83ce830f061c2f78888830f1bd40c38673200a1d720c3c90303d61ccc37a83311f0a06f4087872b06a2061c18786a103b2289436586c70ffa0ad44cf8115041625f215ac10f0e560ad449f820b12a50ad60e58df3027a04d46bf82b51a561ecc43386fa861f043c395830e830f043c3958187061f265c08a830e830f07ac08783510e560cc47c286a103b2289410586c70d960dc427c81870c6a3af20dec1eb0dea3e142dc81bd0132222410583a506a2289436586c706e213e474643a586621a847c281d905fa0a3c34880e30066463c51286cb0d8e0dc427c8cad1cb2252c07d8918861f082c4dd41bd83d60f1c88483311f0a0c3c1a888890dea1a843f281d9144a197436581bc86a307ac7c281ed0152174a0dec6f5037a1ff41a88987039624420decde11cce02a40de86c686a31bd43188cd5106a1e2c0c486351cca) (ReplayFast.packedGroup 6 0xf9a1a0c67b1ddd051e6d781471ae10cb61c8805b02ea0c8c2ad86d71e7650aa191d1610bfa0f8a129c3b50a7e094a190c5bb2081049e3398733145e1cdc09383210e660ecc51787371f9601b451a43218ce61ccc517873700b616e431c431d8a4625da187c983130a1ce44ad43058dea01da17fc3230f710bbe89e94328097012c0d44105885a04140d442ed85da4582173c69d0689094e37a873704a601dc33982e70a5a140c70042e7a0ca1cda129c2531f0a255a129c3b70ad23e34129901885bf15641d692050a960594218850511f64b1450a88dd065a467215cc4310ab619bc802861b08ce02f438d42b18e5e1ccc04682b8855b4a2c02d41a9855a304c15881a917910ae686d855b0a82059421886a500810ac615c87c101820ac215cc7bf12c10ab641c87c1055a2f243a982b912c20d04606857310f10ae641c82ad17924a34158c1ab13b90ab63db83fe835306a404688390f820ffc1a08c0d055a2ff429e88b302ce0f743cd8431098613ea156c71f10720ffc3e08341181a2b9c60891fd168a157c0d4854124622c14297806f153d099648381a11239080651d856b124506ee526819713a106a641c83c10e2a145c93382ac812305942ad853f0dda231c10081bb1706444c22c832080ff01fc1329001275206a417e803f1fba01fc13290010572041496184cd056200b47ec812925d2002c16f82e707c60f842df84ad0a8e433439b809120610b9e86e885320621cda16fc5c11a7635142098c72856301fc80082b9020a099426682fd007e0ac47ec92e9057614144168ce685770f8c4b683e085730bf401f81a9280e3f72158c03f03520bf4147d0231fb906a613285ed0bd6179c877407f84ca0bf401f82210a02476403f86a30a1a146c28e85590aca4c8c67e8fdb1fb242ac19c833b00b6002c2c68221075e0e048c08f9f06da077413e8d810b2e0f5c15c407f85fa00fc077812904ca121411091d90b1a14040d4860700fe0f9a136c00b071609b4a0786a8851723f40369472834b069448b426584ca0bf44ba8fcc84e303042d14265a0020bf40f1810f062e09c4145842d04ca0a3c15889bf13e623843a887330c6628bc02d863c85630a3c13282fd05620aec2e78ded0e510aee2af867310090ac6800828b085a09c43e0428f84ca4004145842d04e220e43e0834121b6322c177426585fa4004145842d04e2078c087883905120c5c132428ba0020bf401f8221262a4c3c280812d270241747cd92e723fa01b402d89030d2a114435d4271a002100c9cf810484cb1ccc6068839180a2e9c3a787511825095e6ca80d71e1506f60cf8b75031a03040de81ab13d906f606086b1032b06ac500418d831a1ccc3659281137a06f4365818d032e2dd444a92ef18121de4132418d837a1b2c0ca8991137a0e940ca81bd17322e1c29986cb0cd2137c0608b8115de0ad40c689bd107e03e403c927e832b0654365887304ae15444de4195928e06f45cc86cb033e2dd40ca866909be408c5c08aef103a2cb20dec28b037a251c138828d833e2dd20dec28b04e22dd45ca8b99170e14cc365828d251a48c43f28b9b056a1fd45c0873513ae41845968653037a43342f480b1051e088419c428d851609c45ba819713790a2e604828b03422dd2145c6cb051a1504604828b15de332c0db894685171fcc6048b9517322e1c299839916ce4b4c46a828b036e0ba45e1428d84ae26f2145cb9917362e5439a8b8709c2120c2228b6704e230240db831b178509c60608779137a09960d5894684af06b46044255972a312c3588c3680cb0a0437a821d054233041b884f900ca1d843f586e101923dd2032c38b043a1bbc86183bf048640fc5398f110d52019431182e6848b0dcc1be89548487430c01c904e847b175c4fa4225a07e3882108c1230c7101de31c812300ee3bda105c0271f2a121a100c56510fe23e40c741f980aa50f2063c27103f647ca053c565014e4bfa03bc1f9120601dc3ab88ff01821de41dd890c80ef18e40fc890300b61cdc10080c7070e482492c81ab235225744cb899f1342269c50b823b00ee0dd493b8c7d255a0a5c18e86270d5a03d49394201877a0802063c05b11464f34063420180b641a448941f994be067c39b412780b62f42035c06b093903c671986811c6902a612a875b075e4a6c1c1823d229607e40548265044a086c923889d051902a60fc82550e6602a43a2808c81530ebc04e929b04aa1d6c1c181f90dce452c91880a3021a022c05481270b22189c00e823d06da4f7400390cd00aa0802054d14b03f248c405186e7021a08f41c1825523fa02741d78267208e089410d828d0516116438180a909da0db47ed80f10415049e8fe86270c8e0074379861f0c3a091466780d9024e082e411814083f308f40fc40a384aa1ccc04e83af014608f48a582110806023410583391f3e13b439f420b8146452c11e83af04150806302914b047a0e0c100921d11c50846051914b246208f41c183af2536084429d84f71e76143c28d851d06da0f6c40182bb0959028e12183af01460d4c1e4809d0e21090e8cf84f7213e4334121803718ae45b488742438146090c05890790571071e1158612820b193c521873114a2369a051c105014648140e3800b01620ae20e3d09f013a041405183af253609543ad81f90dce082c8fe812d0c9a)) (q (ReplayFast.packedGroup 6 0x179c8ec82fc80270b946bd817701be13dc1538ea71d46008c3408ea9005246446e580131d4200942e584a8805310640bb402385ca35ec0bb8ea3054e3a9c0118de7019a00a42114023804603447504023854e3a9c1728023246e08146f482e121a23cac6bd81771d4600941f6849f0fb5034617282a7004648dc6bd82e102ee037c27a831280470b946bd82e102ee037c27a80231d360344750831389420bf609e8e6081a303446e580231d360b946bd82e102ee037c27b8ea3054e3a9c2e5802523223aa42d284351a16202417e8eaa81a3008c74d82e51af60b847518177054e3a9c069801308323a842e5802501a20134755877505fb37a41438ded206e080c17e83ef27c23aba011c2e51af63a8c0bb82a71d4e008c1898dcb01a6004c026877b101e1622189c1770626108e20c8ea086270b941538d7b00463a9c2e6817701be13dc8c88ea90b4a10d43b4880885cb109c0bb42e182ee109c74f81551af5037e0bb84271af612b40bb84271af6106475082a71d4e0b8427982e501be0c4c11882871bda080c17e832f1cc204dc70e8a1522610c4e1538de91491037e6bd8ea31bce033439b802901be1a048c88ea885cb05dc2138d7b08323a8401282a71d4e172c25783ef0fb61f0c2798ea31d6e240c34a84232322034c6e542e182ee109c6bd84f9094a052470e4177854e3a9c0bb8d7b07b63a8a0bbc1771d3e0a9c753889119863a8c2028ea1215a204c18980371d5a017474d8eaf0d3a08141708401013e13642c6845b11920f8a170c2a71d4e173425784c71cc2003c172880682ef0a9c7538cc3062e3a8c2028ea1215a0c4c01b8ead00ba3abc34e8205045e172462b85ed191a12bc0bb8e610b760b8475486d50d021f1440642a7890e35ec21584cd218e0a9c70e84f1013e00c402e822b02963a7a266c4871af610ac27e889119861b22243c4871d4512b60aa8e9e89530fb43f0877d01ae013224fc7c3008e108a243c4871d4210942034487a14639842438891198615ba243cd7b026e431c70e44859b863dac2038f5e84e739a473b82731bc512066d8843f1aa511f6060906488f325ac496863113050dee4c1896b120225cc1bd892c88e320644a9446f80b6142403b446b83421fe2233c7df07d906a661d81a915911146228897e83330fe437c83f9035206644d143f987f22842228c1a91249113e3c990268553156c15444039d4a330c4488ea307ae0ffc753856f1d410136201804c8883100c2fa4435880617e2216c40308f9108e2018480882f100c27743ef88060fba1f6c40307d906a62f981a8882b11c40d4441388f206a2208c4130351103e27281a8881b103c0d4440b881a06a2204c40b0351101e20481a8880b101c0d443ff880a06a21eec41703510f6e20a81a887af10440d4434186823baa136c00704d90ef61de8ef6875311ac1d443d38182140a137c38f04dd0f1e102888a85870e0416143519e2a134a0bbc6f102ed009e013848686330c64036430b8d1a2262183cb390f790c162cd85fa85ef0d5c2b842a78b6a28f2129c253282d0a4e1538292857b1bc41854283985e1ce4616427d826a052c73f421f9dce3bb43408eea82b713ac0d44127824e240a0a7c7650ec219cc182414785ee12cc2588e7a828b39b417b84b51dfd050e0a1807b0521050e94e92810fca150466582db018204b408987590eb605143ad87590fca1504665928d028505166258b1f184e153c61d41438c9a0b6c3708e7b0da22c4c60e862f1ce901ee0cf9205253a214445488490eda01ec05b4049809206a2067c531088102de4a3810312e501a62a285b2802b0054067800125d2170c2f6817700d2038c39b40698002170c97488870ab61c1c20c857e802b00542e1800125d2033c143806904fa053c8eb91c90bda02dc015410b9c0e05141a840b7816e02c424785050e6d01a600a814f23ae033c00092e9110e10642e185ed02ee464442990950e6d00560a78069232200049748015110e1b0400092e9002a221c067814f23ae042c22d84190afe1cda034c0010b86087c9748015110e086c067814f23ae01a408584190bda05dc0a1845b0afd042e29e844f0215050e22e86951206050c52c40699f9a053c00092e9110e106400a821b0b8617b40bb814700d22a82085c6c10e6d01a62e1800101ce117c0348303057a042c0f0414f80024ba40a7849f002a086c00085c325d217b40bb888708322a820a7c00125d2221c20c80150436170c2f6817709522a820a3c283060e3f320a2ce070cf61a0479140cf80024ba44438419002a086c2e185ed02ee0f1c0a38145029e033a0a2c14700024ba44438419002a086c2e185ed02ee366c77481451cd5053e1f58aa0828f0f1c00092e9110e10642e185ed02ee0f5c0a383db07a60fac0ad814f1ca10f6e0ac80ca87af035c1e9c00125d2221c20c85c30bda05dc1dd43c780024ba42e185ed02ee40c21ddc1591b150ed64428400874b0c9c4a3439982ca059c0d2c98f03490e460278010870f052c09f8e1686ef001c02e4229885208a20a1cc9d02b6050c7384147828e056c663436f88de06a21a0c3411dcd071e21581c6845308a4309436b84720dac33b8d89029238ba1b5cd91029238da1a9d11301c50d164fd81ad17e10cb6910805a833b0c6c0ce943c82eb016c2ad817507220c8c19686431e76) (ReplayFast.packedGroup 6 0x22bc0bf8a0926ea503c19a812f277a13c409041318a82157c3f7412182423ba40ab8d86824305541dd40c780b6454c073854109aa3792053d13522e600c402b407d80b6150443188af23ca05fca1e8d2b0f7645ca039c155027e35b2032c06502aa052c6ad40659b0e0524715405b818e218c13880bf018e03040c280a7026201cc02d81f500ca11ba02dc05b064a1b2c3638b3480e702fc13880c70ba2408c02d80c100e623cc475891b11de23d419580c910c101ce06380bf04e21744060805b2046029c0988073030a01f418d846e80fb030418d806480e701f40ec832500460484039865b109904c62a3872508e901ce0e5898700e6119c4bc41219222251449b894902622182053c5d1030a090c12c80a708de0304122806503b20cd409088eb1236512c4b84121804608f439c863f131611c4a25897c818f06bc13840bf831e030414080c10f4a21ec02d8ccb01ea14ac15083250636297c05f894b127a246431b8a63026102fe1509023010e016c43d87a50182297c5318a0703f60cd419280f5060e02fc09080c713b625ec52586b106f2141c76c86270599031e39c80c711dd04864f8873913d102fe19a80bf0242031c66e89f50d62277a0c7d231071e22bc27980c10a060f1c3c380810a8205fc2cc83bf0abe063c19d8d8702ae012c77484f50dc20c74779450389e6011c3c3838f246203042af818f115e0cec17f8d8689e703042798501836e2ab2279d231124913be060833a831f34ac89a818e89cf22d408244e1835606dc4e644d38d2a042c4814437882610546134423827a39fa0f5c1eb0c710fee2e7904f03221b5c3af436d9ada04d46ad42ad8c56227a151ce8b027a36ca0ddc74b0e1506a6532819713c9050e3758a7a81d306ec21188ad09c232b2028c4f3187a134c0748509055a14043bc85030a82332c0288b0715d2286c58a8ae106f2275a074d08f198213bc266405189a614242a08ccb0a0219cc28182ad0c9a423c2ad8fc10ef24604279816523d6014406c80ab07f6139c27d80eb028606a407488a70dc20a8c0bc836d086e180a1b6ccb7021506a610281d90361050e5c68b7b14622ca41be89d681d3282c55e8a9915962a441ba89d680a3150466585010ce6140c26982ad0c9a1de48c080e3231e03a4835805103b2184c0d4809f0286282c3449286828719cc32681cb0fea3c62074c4d30a82460484780e30a12332c28086730a060ab43269281070a1de47e08165144a139c27d80e9261210ac21081d90216027c66c912b23660db41d683c5218a282c0a18aa28a13423c05185e9013a02c427d86492612133419c44d389a62f92281c4d30fca2f92280cc3b09e615042698be5187a1d6c3cc8385079e29bc1d681431769134e2a884d289e70ba494684d317c913be32484fa837706ec0d081ad132913b66a7843f1b5513ae6b284051abd139655581a1141d134e0d08a6e899b150424b44b397d22dba258cdbd080e3d6a256cb6f15fe076455681f7067a072c75c4409a2c21022254cbf115fe18bc5e944a195fe18c45e9449f935e18c44e64409893e1284204840d1b7912866d583dd1eb5127e6e08f7108163d72243c7a318350b5619782d48903037c56444678e72218222dc8ab135e18bc45c444197ee1fa42208afc830f061c0a481351ae9061e0c38e18888318b438c8c26887b10648c482bb080110d67b28f55283e3a2a216c4811b810a0e1418bd2884729ac0cb81a1139d105e0a5814d026a3a021f6c12707d9100e70083ef86361cda1f6ca2d0c9a3ca2172d47306360b921dec3b31f690c4e62982908603044c3ff42fd91fe044c4f742e78fca021c55c42e5a0fa1cda100c6c70402043472c42e18a7a038c07280390956156c2188169276d0b268b8904101c90a9e04688fa852b0d3c87941b18396008a0bbd45d1dae04220a9ca4f07c5041e2ad907b22f6415a06fcaa70da22b6a03fc57503620e52017cceb2822339a014c2e71df9008e0098ea50046055c6bd402380263a9406f8023085210747538ea10b9600a408382db02a605dc730807f06023a6c757802f07de1f743fb87c5082e5164249869d28563ab20bbc15301be107475084291d4e172c0118ea300263a9467a813b0fba1f7c70e87f7101e320420b8ead0926169c1f384410b761a047544153887a054c08382db0052037c20e8ea108523a9c2e580231d46004c03f8e9b005e0fbc3ed87e10f861e7c8648205226a030c216410780263a948b18029020e054c0198fd920a2030419b415380264684752410780263a948d0802905923ab406f841d1d4210a475385cb0046004c752803300fe092c7ec80e71d3600bc1f787dd0fbe1fdc4078417102a124c1028107043a015a014c013235e3a92011c4af013e008c06f80131d4a107475084b31cc204448b1402382a6398406f80231d3e12bc0098ea5083a3a8425880291d5e04b437090e1030a15741de873682a7037c0098ea50966468a011c0df2346037c0098ea5096212cc7578e61052a08140a9830900463a6c3ce802f0bb2119a0a9c0131d4a05dc0a9429580263a9425991351cc1054e0a98e1c82ef004c75284af0966092c730402980263a9425884b300523aba06fc013080503462ac854280470b6c184802280530c047304023a1923a6a009c2a71d460b841728d7b00460a540098205246e)))) (q (q (q (ReplayFast.packedGroup 6 0x1cdc064808500da06141c082fa80db037439980c9010a01b469a880080db03740368733019202141c087ff018e0814513807727061f8c91f81e51d8901de06e867300da01dc3fe873302a21cdc06480850ffe031c32980a10c761f8c4c687ab106e061466a87e513fd028610280dd0e66032404280a1058a067497d91b10d350286356820500da03743ff802d0ff21ccc0a887370192021408980c7030222247e585ef24a61f8c91f80ff03ca06c4734932301c5021601687f902e201b406480dd0e66054439b83d10ce601dc3f289ff0a6a1fc41bc87ff018e0ce40c4869b0c4e0214071804f144a02843e9408582a21cdc3f28ded010a036402a8ed707c1021604282308313032406e873302a21cdc3f2860902a5031e06e87330ce601b403b86e902a21cdc0168699018e03243fc87ff02c60e8c089818f100206443f88297032e22247e585ef06b60f443f1822b044e038c29380990ffa1dac3c681890cb906463998d34831f01b406e87ff005a1fe408980c902a21cdc39986990d2e08140c783810322213c31d835b0fc647dc0d780e101c609cc97d8033030a04a47ec81cb210106be10287330192213c1ad818f036206bc16381850397054409187370fca330429390b083631ffc0c78733019218ec3f181e5005a1fe40898c5f1cd106be102925325f60676a2e81848323032495280dc831f0814064873323550376064934b01ba06060b6818481bb032444481510e6e1f944ff80dd00da19cc03b8889030249d40a887370fa61e943fe40dd80da19cc03b80c9111206043ff81510e6e1f9443e87f113fe49d406e87fc830301b43ff88890cba01b4064883d030220d43c581510e6e1f943398077121e27fc089818901323f8407087fd00de0df4318927b0fc617a42d482b304424332036c0c91f0a01b20c2c02d146901b601687f900da05c60cb888880db032403688a703b21fc440081b10ff901b6063806d02df3e14064406d8cba054439b80c9075a4e643998ce3005a02743f18a230ff201b40a887370aae065c4448ccb010e1e9428880e504de01743e987f117d21bf44d98835140a4c7a0adc02d02a2048c0d088fe829f00b4a3940cf82a2048c3268a2d1e9903262d1802d08d501b60a88210805b00b406781710dc21fac0a8812302b6053c064806d09fa0e5c7ba406d82a201b40fc873680db056c02d891500b622240d680cf06760c7c02d888902a21cdc03689032046292c0c7816f029e12e40c2416fa0463884827821901b216846e7816f1c51063e06781510e6e408c525831f067647dc174818582a2048c0a780c91db505c60a882e90e6d056e1d081518356222423e8ef681bf104c5584045808a11f2066c1511bbe033471740458a820124572815b0092011c2a0928d008a055c06180c1052204b40b886e1204e13dc12b80df03d21c3473c80c30522037c199828c82e3056c060812d01ae04f40aa8e7e82b7011c1c280c1075a0f24198819f1421055e2a681570186209c421415781821d6483241478a7a209c39984310ab60a9457282a70955010629e82b115ca01020a2c7a7209d04ce49c831916b904c61b7843712fd04be0b480108243043c188860a821f16d440d410380f24d2c4c2407980f2040c4bf837f032e1cdc3ad896b0a6e05b448b894f0762137c9e58075128e03dc1bd817123f21e0c236897680f301e40cb891680f31cdc081897f0eb633b41bf896b0a6e05b42af945309be4b4c1e8810f09b624b44bb831700f2251c492837b01ee15f40b8840f009631743c2410386fe25ac29b862b0e6a380c41a8f89025e4184098812112d614dc1bf87350c56418470188350f52040c4a787350e6e245c2e783b10132427c4b9887d128e3e1c13b892482631cd44bb930d020504be0cb865502050486969891682071d3448b40b381662172067c0cf0e6e14b409040cf8ef2033c1ae8402819f033c481806d0e6e0f4c17280cf120601b42968736819f04c409781030dea4b4c06741319f0a0482097c0c102430c6c140410387de030c14083b70ff618e2080c4250d3503d6044842701c9031e063846b2696168a067c6cb09f20dc410040c785d24d2c14040bf89ee129425193ec814f0e041998f8703a2504c0f3920e80f71cdc902810312e61cdc053896b0baa02fc39b899112fe481407f80c10a822b9414889171306045403d855507561cd44a782510d9e0f3438e40bf8e6e26444bf91e700de481407a80c102b60dbc06788470f1a245c39b899112fe0dbc05f81131f0a253a05fc7370baa029c4c8897f23ce01bc0c4809913061cd40999285088624e432990911259029e39b928d130901f603e80a70342256a053c05b122d01f67f3805b80fa016a041c147028901f603e80a71f02157c2a580c102ca02fc8f288af02fe020c2cc812f06b2031c660826d1bca0cec17790dd089644f427a8491204a504a063c07d017e4794041812f0a9605fc2af81651bca437407584d4817f01f43578190814f1744080817d069e19442cc407d80b601f443a80c702ae029c03e842f071647942a08165017e04c4816809306c604848aa806706be130a0abc07d085e13ba063c21d033901f603e80c6825f15041af83570b3205fa063c0bf00b604c409780c70a8240b40b980a701820cf4032412f817e016c09880a70a82157c06081910466) (ReplayFast.packedGroup 6 0x6062c1800882f715fc00441778af600220b8c541001105be29f800882c714f40044161867a1b4a0a8c1f7067a0d02038c0090bce14f403886210055053e2088f70828f42540044131891e167a093c0090862051c09341218012023c0909094824f002484f853d15ca493c22941238012022407285d106ae05f484a860f0243002429e855b024241e406c81df11920b22090c0090ab600dc26c81b31191039e66f800881b7116c0d58926819f0ccc3af40c9835627ea04ec529093a068a047c009011a1ccc9264087a04e0022041c827001101b69408008806710dc098896a805b1e1c004c02d0192002403680e6805b061401683b9001205840a887370246021c019809d114e4114a2e82eb04de1e9490c836101061b6c662912b20b21dba041c1510246002436584f906e23c4a019c02d001201b4093815102461cdc52a86bd00661b1c36584f906e23dca019c1510e6e1e940b0402d8012058403681510e6e048c016833714561e940a7402d82c20ecc7da818500120ce40b081510e6e021c3f287a501ca01541f04009806600240b7812080130024019816102a21cdc0e88189010e053a004c18302ee058c0b08389010601b40a887370246023c04385ad001207441979293048e325c31382f5009e074c7e688c5010613fc204400981b6023c18b80330306058c0b0806d024e240c0168151024613a40b889ff019e18ac29a86bd1e5200240e088f71212195432041718066048206dc1510e6e00cc0368a54811f053c019c02d146a023c0a88737024600cc03689b106b605841c4808702f60b14293408f83020582019c161005a054439b87f902e2023c01681510e6e3e140c1817702c201b4091818f048e117c7ec803301b5063e0a88161288600b403683b32206023c7c28181025a158c9e583890246075c8dc82b7060a0b8c015859d0cd637ba047c02d02a21cdc0b087f9011e05c60438170811f440c0a88737076600b40b087f902c60e247c28181030a05ec66582c50a1a4e1c18088011cc2020c0474189830605841c4806d02a2048c1348a4705a2325a0c1c06d031205840a88737011605dc481828b03060d4446282f48313054439b87e5030905de0b081510b5e1cda0b1c0c902c2054439b925b031105860bb816302a201b4091875d019218ec0b04189875e048c03689b082ef058c0a88737010601b4091866f0dc619342694163805a28d40bb816300da054409187370fca28b432681271e521d741d990450fc618e440088a7066606220bbc16300da054409187370fca28b4041864d0ffa3c6409387e3120600b431c87f913fe0df41d38e030a3e19ec343416380da240c0a887370246295414583ed02a21cdc041806d024e3c844818123152e3c34372810f8cf63cb2041c0c90106043c111802d02c60ecc8228a3482c70324041810f04460642087c06d010617842da860c818f18a431690348107031c041806d0451039e0ce81608107020c0c2806d02a21cdc091838f010e3e0455c4083818e01b40a881230e6e039c0bb85b504560154305810f0b2a176c2ef886b00da049c48181510246020c0b1875d1e523cb433b8f0c82c701b40a887370b8a262452a4083805a04b427e808282b70e0416b412180da049c0a8873714aa28a419d8ef481cf031c03680e702c601b40a887370b6a08ac02a812081cf031c036802d02a2048c39b815b0eba29541dc81770b6a08ac02a9177021e2624073417780da031c0b1c4290c25056e063815b00da054409183ed00da049c48181510e6e28a41458ef5152e08ac0c7415b80da33b40b0408385ba020c50e40e7861a0a7c19440cf80da054439b8a55024e16b41b888ec818f01b401681510e6e048c06380cf035e056c3f181850fca0e14400822706620ccc1738a2d0c9a06c447f895f13de25e417e8163074e08e4683829706ea39d4073929100de05da0d8c1510e6e1f94199833103131ba40368127005a1fe43fe87f10ffe0ad44ff816304761f4493a415b835e033c18b806d024e240c0168151024606c40c483ed02b6072c44488110a7218b400485a283970544362873682b70544091815a83130544091818902b7056c5fb4189819e06bc18b81e10c4e062444485a30a7201b4093802d001106262d881510e6e0e3c04381cb031107860a88737029e0e3c04382690397473c0bd41b180da054452a8736835f05448668736833b01b40a881230eb906460a8812300da4cba0c4c06d02a2048c39b8c870482149a067c0cf045a031c40040cf82a21cdc067924702a21cdc06792b3156a01b409191b1029e21bc1e840cf8b6e01b40a881230312033c1e8875d07660f241c081e0819f06240368151024e1cdc52a8a29019d0626064818180da054409192eb1f69031e102806d02a21cdc09180c70046060407290f10116063c0c4820903d63b320c4c205031e06246c7418f80da05440919368831301b410289030cee32f46c84181840a06040368127018e4cfc0118613120643c40c782091d9a19dc0c48ece831f08140c0806d0c26240c6c786771b22062620d8a19197d060603681510246037664f919a818f0814036812702a21cdc09185b7018e40f43068c9f23620374106875d077a295206ec06d1206473c1b540c781ca022c8d840a1880a101c6c64085a1121c8203bd22f0bfd01b606e873302a2)) (q (ReplayFast.packedGroup 6 0x10940784073829238b2010c6ad040a030c0868111021203ac0b28171044e022446987f504aa008c00b80730f2a1dec0268021004a39b4659911280e716ac81a80c70c5e121a036c33d03ee01b4088842280db05240aa8e3e80cb074c0eb8065021a014407280e3022201b40d7818f0d8e02746b68d9300e604546c38b7505ca0cda04ec42500ca075c08680e300da079407a817102ca19cc061869508ba1164186809d004633dc0af8d0280cb19cc06180651ab610642128e2d1c66057c011810185460c32032c10103ae06bc0c780e50d8e05246c9806518120cdc0d082e516e90a8e92381788473075c213820b9b1e04f411c90591ce9034622c809c805f02c413c4027804e0344203840b1eca00bc86381491ca9009e068802f004e3d5420884b1218e05247274187854a4ffa09bd4110569034606880271b5636cc1ff84b118ea00bc682840f27fd03468c3802f804e00bc6d58db3080a3702017c02f07b6101c7ae402f9ed210347aa40279a0a061c0178137004e058c0e584310416096406893ff235a5044271420b8862072c0b188c909820e1a013c187004e04de6a385b507a9009e0e5802f030e009c68283e1230e06c47b485290822126c7b840279fca00bc0c3845708aa04dc62b83e1230e3da457884111ee2128c8c48ebf1c163ddc7708f791cb6009c0a7cf9700c104de017818707fa053ca0f81e12312400c72d81371d25053e8c380d1829e3da2017c1871b8216d41f185b518ea3414218837507ca126c06886df005d061e15181871b7a0f5c6d941878416131c1ee9189030d0f7610584bb18ea34141ba420b98ea17c4682841318ae361463a8d051fca46241f08d7d15e2359c0d884a30936072c8898dc70a52355c03084550f1e082c6e242a387b6012c21482a318ae106c7f2918907c206c4251849b1caa04dc1ed83dd07d2341469e8edd1d463dbc21a911300c21794704878f1eda3e54678441b9a0a106a151c3db098e0a8a214c3db07ba3d9220dcd3d08270e1c207c49b06e90e1e1ba83e50b2216344b4849082b319340868e75026a38d209fc13f02b2055470a8d59084e0e1a204c0d512d50e1e0aa813f1ab2102470883871c2510260ac813f1c2a05541018d58870f10146308386880706ac4e343fb89d635821facf1f1e16101477f40938362059462d90f921ba024a1f7c1e505490fb620684051ac10eae1d589c287770cf4285833a86cf05a424490dc86ab12241ba42ad810e06c40b183e083370eec113819b055a2362133c16506aa0d9c6a18267285d0eae08b811313290d2e8c480e501c6018c0ba92ad01290b4e25381d30d8e04349de86f502de49dc382816d1412030c02881a713f105fe0bf80e308ca080e01b88df075505fe05580a5016202bc1a59189230e458408580c306de0aec14980d9012a05b4136831900a205fc0d38203088212b2149c0e500ba08748b0810b07c60f8415d84a30b22163434f88d9030a1b7479381ed05a60cc41498b9482ff07940bb88a1265a05fa01ec03d07fa444c24484fa869702bc8c391610216089c1a543d3829635821dad0b50d9a0ca2125d18f049607be1db811b111d01ae10e806b10b900f601e83b4831b07bc0c643cd89c225aa1a7c34f24e10f1e0f38c92877f12d414843bda2d61b7c07143bb80d20684220407f80fe0c721dcc1e702f60d44100861509a106e626b9420825f079c1d7812f03710ebe0b1816b1f5d010611a8015046d00260208008828b051400441bb837600221d5c43d00110e9e1fd800887472334004405180a200221d0c4cd001102fe05f8008872f1f9c004438f889e0022017c02f001103460688008820f041c004438b8f9e0022154c2a900110b8617080088713185c00442b98572002216fc2df00110dfe42a800886470c8c004437d88ee0022054c0a900110aee15d80088123024400440fd81fa00221bdd05700110dd628280088147028c0044139827200221b8c8cf00110dbe46b800886c749ac0044361885e002204dc09b00110d7e21d800886bb220c004426b84d600221acc85b00110d462878008847f08fc0044335900a0022195c7cb00110c964748008863f27f4004431990ea0022188c87900110c3646d8008860f49e4004430589920022180c57700110bf626d800885f7161400442f5a51a0022177c4df00110bae637800885cf19a400442e58d7e002216ec8af00110b464608008859b1cbc00442c7a5560022162c58100110ade36b8008856b186c00442b3a0f20022158d25d00110a9e5728008854b427400442a18afa002214fc99100110a5e9338008851b1484004428b8b8e0022144c59900110a062c9800884ef515c00441cd839a0022139d24d001109c6916800884df0fd4004426da40a0022134d19700110966673800884af1e640044251a2ae0022123d2af001109165ff80088483442c004423da21a002211dd1e7001108ce8fc8008845b4914004422ba4a20022114d20d0011089e918800884474534004421da2a60022108d0db0011083684f800884031c1c00441fb9bca00220facf3b001107ae223800883cf156400441e58af200220f0c4f10011075e27b800883a713d400441cb8ab600220d8c53b001106be3aa800883471d3c004419d8e9600220c8c55f0011063e3ad800883131d6400441858ea600220c1c2890011) (ReplayFast.packedGroup 6 0x22c27d80890b7e0f640b683eb01c505b6096831908920254a178ff48117059c0c880e300c600e41f586cd22fa0e8404580ef21ba02544f59210811304b414c81d707ce022480f82e101170d5c0b9403f825a0004045801b07de0cbc11a803f03e60c24095829d06de0d9c219408b81ca13ec0bc830d02da022c0ee4179883213ea0b6c04d03a601940b683e704020224225901f02f204b419782f705c105e60c8831b0536038c0c5888d06ae00040b9c58b05ad05b62c681d51bea08c4197803f051e04b20b0c18f0d364644072415f82f2022c8eb415b83ae021a09cc22d0346198c465813882ab07a445e8a6e8293063c34c4143890a050c20684051b6d050e6d683db1ead03560a1840507b60354276896a8287009c0a1842d0812354a0a1c0d7080e25ac21f8dda826f04dc13b413f82e2063c1b1413d827a101c1ed8d30827b31cc2028c68826b281c02c411390b22ecc0898a6c824f052c09f407380e61a143418f1880e701cc7824115a7a60aca088c3b1025903d60cf81ab202612544c940f1806a2612063c171011e0f84063821c80f30fec03c8e4d080e394a063c44b07ca350c2c8892e80ff072c230407987f60fb41ed8e4a809b0f942c8905b07c2038c04780391a860dd2024c01b09f500d64808079130500ce0cf81ab1422016c4d1401b83ae0a94399808d0936012400d805f03c200cc0c781a303ca12941d78093006a069452d833b05fe01fc3708da08093075c00d8035054a00cc0c7801b0732006c24d84a5054a07940eb8733011a012c02680f10092006c25282a503ae017c0199161004e3f940c784a31d46031c6a8833d0676093c224892c81e3006c024896b03ae017c8b08027087e3532024c01b0936129415281e503ae1ccc046804b0066063c02484150799012e0d8816521f2316c9ab85288093075c00d805f00660a948b080271fca06bc0c784a50946031c19e833b19821124025403383ae0a94399808d03ca129424d84a30036017c0f081b10c2603c47f2803322c23a8c02480c71b6236dc6b08c6b08a2067c0d581b7055e04d429483f91ae2016c1d3803908b20bcc33a89d502b62e52024c6130092114401740f18036075c07880f50092114207ac0f1054a126c25281d70e66023430983750292328a078c2a50936006c0eb8733011a184c02f80f118e20dd2078c2a503ca126c252801b03ae1ccc04683af012611440cc816706e9035620280d51a9d013624d81b10a521f1c8bd404b836e06ac24f89d8806b012c02489248037006c1f7803520f6006c0eb808f007b15b40b48354806b075c04781b1279e15b40b4803c80370fbc0f081d7054a458400d83bd18ae4f3c22e80af02161a540bf82fb240605d40b084e4803700d40eb82a522c2023c1f781e10362124c251849b094a3f94751918707c6217c133852900ce02fc026818f047a0cf40fb81db1e7e38fc126944d07ea1a7400d81ce809b075c152916110be128c2528fe5011e06c41f7849b07c6099c2948067017e00d402680e308ca44e4051833d03ee09f471f404d854a075c078403583ae0a948b0808f07de06c407a84a3093612947f283e304ce14a40338101017e013401a80f181b211641a5817e809b063c02640bf9982484404a404d867a07dc078403583ae0a948b080e322720ddc1af805d006a0f8c2c881e101ea3f9413381010b1e1194891809f0b1a461c05181110e4e0eec05f90c5009a1392088c75f0ce20a5419140a38b1e16340c280a30ce1040624d81d7011e06c4101835281eb075c42f40f19fca461c07884051d6611fc71e91b71e6503c67208149026a36748558e8281d7068c983409d82e20602039c67f1e0501b609384fa809b19cc309804c80d313ec032c427002d013619e81f7043d00960a1805b0689005e032823903a6075c07280e3002e0094026810d02e6044402882270112016c0ec8073004601b43448069041204547348e6f1bd219dc73b406d848a234c036833d03ee4b3c3408ffb1dd501ce0eb810d00b60b4c15b825500d2045473c404d804a005c032823903a6075c02680210596030c20c8425228a01cc719815f0045013604e8024805f05247294025802e019411c81d303ae009402680eb04da3624071868306d603c46cb8185005d03ae19e81f71b0d013601082cb01d61b1c12a8d68804b005c07180e500ca08e40e981d7021a05cc088816502e20144113808900b6013416982b704aa01a408a8d76802f038c07280650472074c0eb801701ea04340b9811102ca05c41138089009a009416982b704a901366c486830cee318c6cb804d1b2103d611c8065002e03d46c48681084a363207ac1d303ae00841658d5a81e3356c6c48d8d0d020b2a063c3d31b31005e21280170832040200bc0650472074c0eb8017018e027401082cb1c721b1c075c245068902760a4809c81a304f40a48e0c818f005c07180e500ca074c0888025027a075c086817102ca074c0888239196639e473786c70cee49dc73b804d83ca0342012c1d7021a022411381d300a205b40b982390186069c16982b70882497c14082f510b207b43708e968043030c0b6805104da4ab4113817d034e110200bc20501c60394032823903a6075c010806503ae008c00b8255048a4ab41a24017802e038c061836b08ba01cc012804d0eee1e44030809d9c5e))) (q (q (ReplayFast.packedGroup 6 0x3f94156808b2312028405f81e1018608c411b807918ae484413883370636012a061c2ad017e078401e80a10126080c0c282e9009501e615680bf03c200f404581bb1fca46240508231046e009c62b845b00f203dc3fa8333065e089402540bf87c200f6047803c80db0ab40f39164807b0ab403681e1024200f4071406d80da0ab2050c0a1030e1a44156918727fe07841de82b48143069c8c340938306109c03b81e7046607341f0408b89460f7a030c2cd01820784030808990e21d7a030c1e103ce090c861831f018e0474084405983ce074c134404b9276012c27d83ef099e129424d816502fa4ab4176819b1e323c142028efa809713ec26784a5093606940e5802fa1f2059486e804a800b00bc030808b011201641f483e127a60dec292800522ba06c40e58087094a024a045c02f00c23184044916103961a6c0c78b7f03490186017808907d20452017c3e9005e04dc8c3802f81120fa408284fb093612940d8802f027a10142038c7106ea072c294916100961a5406a8459020d00be1f4810509f6129401783e9020a13ec24d840d0b9631b4635806106ea3f92030c10509f6128c0a185a7094a01e402482050ce63a8c96f8060805f00bc6d84089801602240508d89081a3c0a044c5b507c6022c156801b0b6a180437883ef07d202fc3e3844b0112000a05fc0e50017022c156801b07de013c24d81b3001616d43008c610de23fa2005c08b055a006c02781b309360fbc005808f05d9002e090808b03620ab41f7801b009e06cc24d869b0e66023429481a3031e033406184a509460fa41f18fe5018a032c0ed809f076a03841fa800b017e034411082ce81a31a6c0c78205045e0cdc16d80d11c5e018478440d18ce61e3c3c88f951016432407940cd9e06030e1f48405019a034404582ad003612941108673018638cc0a582d881a3022c15684a50946006c10283ef07d241ec1bd91611fca054c21c822f013e063c07080bf066e0b6c2028f1d1d9638cc0a790c8819b02bc04582a5031e023c15683ef03be006c02780d900d624ea065d16118c2116434a40c58116458463083e31fca1a542c6845901c2019c3e68391017e453c0c940858272068c1884077854a022a039c0d106d901a602482ac80c739cc33d8e7680bb07b40898e7a8087081419e8076806f1d7c412870e80630be4088833a802708140e5803121aa058c009841902f5004e13b8733011a00c400984310396058c0bd8205006e006c27d91df18b2130201bc03700b900c610282b3028e018c13b804302da0ad434780690062004c10c9237228a44f412e82c10a92417a021c20504ee0ad40a380690566018c009804306b244f491b40698d222862021c2050566051c00d806907ca010c13b8031028e058c89d82b3040a018c0099237228a44f412d88e706320b041e281a505ca0cea034c2050566051c031801b00260f648ef923680c7006c0b18d2b064244ea018c2b302d205ac0b18011006200e4043904b18a9010e0098163040a44ec69584250431004e10280690086004c001c169000612ac35940158de20f64046401382c6072c0bd820500d2010c02e90d5002a40ac21881630832004c26081ae8027085c009405d883a017200ac01500d1008e0318023042608546c6406380c6008a034c2b31bd20ad2031c27b1b0d015e041817100c6015c1c1809480af020c0b88063012a020c0d88183079e0d6c0b68820808f015c61381d50e66011c0c183d1038e077403982710c99011e0238733054a0f82023c057184e0754399804712d6060c15281dd03a609c4114864d070201a2023c057184e02140238d890cfa1a0c6c8830b1b1d011e0ea8047010a031456081eb06160ecc145804501ae3c1406581ab13cd032e02b8c2703aa1ccc31686f716163c241c183cb112d031602b81dd184d021602b8c270e664ddc04286830d0a034c78c828d2322374a042c057184e1ccc0878f030cfe3c142dd905480af0754399805701960214094896b019a0312094c2a502c103360a482051bd21a6c91b92fb2061031602b81d5234e038c532819f12d502160ea80cb0292194c399869b00ae08040f28c2f158204a40f180cd046e0c5c1988ded175a469c071808512d603141484129846208d42de833320c60984177823b0351033618685bd04364fec7e490628197080439984250305031606280c3027e074c11986c312a24ebc06580cd1ab604ec0e28d6d19da04a202bc1d500ae080439982c7084209ac1bd4057840207940ea873300ae0b1c15280d903a610ac11d81490ca630646178c1d03520e340c893c703de2eb202bc2010e660a3401881d50e6606fc02b83d106660a7c08641bf83aa09b40df42018e660804119849884031ccc0f984fb030507ce39982a483cb4d2c0eac28303aa079409c918683cb0a0c0ea8733260d07766178735185907566138a5d17a5033606680ca821f07540ee810f1e41077633e86851e3507567818f070cf23c320e7d18b04ed06be62b82b3050e0ad20d3d0d3026d06664da89e514020d0c501418b87060d3c1e4405180a20a420bfd03327a645a20b9c4bf025501f603e81a481570f840f083c6811713ec156408981560dea026c04d02da022c044812d218e109427d801b09460b520b6d19103ae1e5a026c1d303c20132044c08b025a02247b1801a8113) (ReplayFast.packedGroup 6 0x10c40b1800f0982051a007cdb918da31ac1ba848b039610c40b188fb1ae2004c98e84631b4a0fc43f0879f001e360c01d834d22e201c2010c155025a1b8473d401d80061404132401ba2c2009a00bc003003a006c00b805b0249007600b805b1f52006e001801d0e66005c02d82ef05ce095c1b883b1012e06c40c193cb00361b1c0788075037a375a00ec01700b6007417782e70006025c0c780751bb1007600e801700b63ea200ec01700b6000c092401b831e0f4409c82290516012436d91468033000c48b4017802e000c14f92da802f000c03e401180a60042005c1d300c1000e00b80030016072c0fa864923ae50ac1f385b51a8616ec34a801902f6109c03280e301ca0e84052845900220254823912d2421006600b80030016072c0fa83e7149e04e4288817700320fcc1c782a908f60ee200cc0170006002c0e581f507ce293c0bb85b50b761a5400c8055261211744b140198016005c00181cb03ea0f9c0148a4f02ee05c42da85bb220e063c8eb8649003203a200bc0030036005c123804b003a00a404980e301ca015c49d401d8036005c0148185048e012c49d401b8016074c1ae83f306020e3c1c58351047e447415480b108f642e200bc0030396005c049809d01c6039405280570656006c00e80950016072c0fa80030126027407280e3014a008405880830a2a09cc13581830c9200a401180fd00ca0ea4131825f060604b2011cd2903a20cbc65b8fcd00fd0086118803102bd007600b80210305006e0058649002e024c0c1808304d60cb407180b1000600a407280570036072c04e88ac8037002c1028019006e09e420f807e803340ac8959052802f000c0e5800b00361d7c19a8175002e0064102801d00ca0cf40ec82bf0045006600b80e301620294072801b0ebe05d40e583350006002c32480190742025200ec003001603940ba86490742038c052809480331d7c0ba86ed0396002c03286270fb21c24130901504be007400c80250b62107c38b4025846e08c4178833680330afc0a88ad4802f006c3af81750016015400b8ad5000600a4546803f1559005e00581cb00360cd400c90d9002e019200cc1cb00360cd43af800b0032094c03240198016072c00d8335085610843af81750dda000c3ec8709226e192c0ed8019002f002c32483a1002d006600c800b00aa072c0fa864903ee0cf40128043068207fc86b828504fe37a486f80b906060dec8ae806722e9006e001800b0c9200a40c4801b025a04ac07683ad02d200f43268c9f23da0e0c17185bb005500f60c4801b005204b47c2800b00ca072c0fa86c70c9241fc025818d1c720534789401b8312012c39980030016072c0fa8029009e015400d803d021a01941a8804d0672453c23985af0d3e0562026c6c7021a105c0c681271c8900f602580291f0a1b8402e86e10016072c0fa8029007a000c00581cb03ea00a4056804d0dc23c9c31581e914e2065c1d5403d809a39ea00dc00b009e01540c480030c9a327c8f680dd015207fc36e81c1003603640368f85005201740058649005200f40aa806280db0e0c005805524e2062c9178339148e0c52027c18900961ccc00581cb03ea03948c8800b039607d4014804f1f0a1b840268512809f002c0e581f5021a01940a0404d872a065c5358a6f15064d64522404b8006002c32481cb02e2089c04d84970c9a0192001c00b03960ac420c8002802f00a449d40038396002c158864902c607d416484ab0862000c03f83d9002e197c32c81c9057a1ed200bc00b0c92000c0e582b102c607d416484ab086201fc02580e301620f64027816d00ca109401480170026048c1bf882f009a144c0398481116222b2027c163026211a2026c1cb00160ac40b181f505920734324804b01c610c403f816d00ca109401480170246000c02686ed06ea5034039404d8ebe033c7c28cb88097109c00540298ef200a2018d125012900a6027851100960644005943d0f360c6c057877f072e0ba42318055049600c437080290842013413a814d1e85013e00581fb084e50f2026c6e104ea391a025c00b03f2016a01fc6570492012c7de8171007e05b4043403f82e2021c01f800a8097002c0b8867307821934115803f80ca19241d0403d8dc23c2c1d08275072a4f1c0cb8a6f03d239ba014c2ff234e04b2010c4250015005e00581d72322005c0e9804d0b8600fa00dc0e3001622ec111400b855a00f400d800b00520084156803d231202841f082bb07c616340ed83f504060404a0f8c548017002c01082ad007a462405083e122c20aec1f182a5021616342c780a30ce2408c67c8401009500a601e8fe5014200a411b800b00420ab48c483e106960aec152875f066207b2014c00b00420ab401e9189014201b404982bb07c2080c027873302ee0f8c0f6849b0366023418d85290096028c17d826d19c650c4149400b804200f47f282ad01164624050806d00f2024c15d83e104061ccc0bb83e30092002c249849b011a076c102804f07ea06cc29480cb013e00a47164079807a3f94050806d055a01e4399817722c202341f080e501c61a541f1849b08b2099c2944079807a054a010c0a101d600f415680210037006c1f040218dde0314156803d2312028403680bf018601e40d881e10936009c0b280210a52038c22c810a818b00f48b04079807a)) (q (ReplayFast.packedGroup 6 0xba010c1cb002e0bec0e58003003e0a840e98030803f072c00b82fb000a000c00b80190e2a00044b5897f003e00944bb8553006a124c0788983018209b41c287250c56245c01080b7274a0de48b0883513ae009c7c4893906521adc034403580060094018c977000a000c000801700321c544bf80f1130625cc03d89ad128d00be1758034804b000c002800122c225ac4bf80250c56260a012c003000202ac0134019800626140028003002e061417a8fc7076600044b5897f130618ac96d90c3060a0c444bb828d12e6314c9e58946802f000c4ad8003004a25cc00b89471982047a00bc005000600bc4c283c1041e00944b98017129e22a41068290802f000c00b8019076e06d408f402f800622fc001801910ae047a012c003003200944c281ad1202215c45f4025800a000c4bf80250e7a00140018019000225ac496897f035a24041c9862f0782005c7de902305ba04cc03781190a3100960018715004a22fc0018493003202444bb8005000600641e08393130a083c16e9359129d006600b8003003225cc0d6802f198200c2017c003128e0014001897f000225ac01b81fd0e8618ac1938039035a000c4c2890100060014420877307820514017904f048624b41cd8349026601bc0594039800a000c193897f000225ac0fe88410ee61d0c1b9839f078500660d680190063000c4804019803205c41e0801c80330014001897f006e1d0c0188347073a006418f8947074a490201bc003130500c60028003000225ac4bf874303fa21043b98017005f000c0a2831f125a0e9435c4017800622fa005c0050015003e00184fb0862058c00b84c1258a122c15c856727a6003c8044029839600140b18089030100060148003117e0002014c0030012047c000c0030002256c1be80290e6609da014c003002624940a38985005225dc96981d3011a0b7c01640298006338c4968331075a154c014904525b500a6002800312fe469c811809902ba24e2000c0010052000c1be898480470dfc04781630862130c0a3401f800a000c00f897e80030014001897f004600a41b88001003f1cd44c140018396000c9e391a7007203041d8871502c6004c2188147005e0d94000808d054e07d4370831d1fe22404655801f01f20b0c48f402f8396059c261888c804700c4017871500420dfc046800303960dfc2188147041a008c9e982d1089a402422e800e8047072c218846309760fdc0114031805e1c540a3802900420dfc046802d039610c40b188fb02ca237405e92c4805f001400181cb0e2a25fc39a820f05f6260a016c00325b50086001831d0041008e0b1812e803b0014183401782c611a2002c003039600740028297002e00bc148802304a2063c17e8333030201dc9c981ab02e206c431389c9136e314c4e040238396000c0178297052200b4002803702e206043998bf7004600c401d81f522c205fc0138ba10712128201dcba106c212cc5ee4023805a00dc011801c806f3ea400e402f802e00bc17e92d30063007401688c2805f00b4002802f027e2e82017c01d000a100a016c1b7003900ae0e5800309361294017401d8006001400e894e8053000c4ad401d8006005c17e895b000622fc001801705fa256c00e80258006047a00ec003004a0a5c00b82fd25a602141878291003a08441b084dd12e61fb44a340258396000c14b83b72036406408d932902ce09bc0fa808f035a24041c4817f00d6220423c801a803b000c14b8982800b072c002818f0302005c128829703621c34139851502e20ccc13580fd003a06f40d589ed210e26f200ec1cb000600140c7818102c605c414b898302062402002c00303960b6c14b801d0232256c0128291010a0c7408b830f130a26a40d68973120200141374025800600744ad820d004a24040b882a70342245c00483e0804b000c0d6895a803b3ea40e581b7003a2fe414b8bf705b605c40c08733004a2dbc0e58cc102e20604399817b052e2fdc00b819f14a6008c5e990231682207457f8c5b005a0204144835b06d2231c07f8c1507ee0aac98a869309cd009600188a910fa0a441068bdc8047067c0048a52800b000c04286e1002e075c6608005066e3cd474290a32066010200ec003047a068c09c817103060c4464281a4802b06540d589ed000600540d5801d008e4b6c4fd92d30c560c4a00ec003002a2fa414892d32105005600a84030a6603ec1bc80f50a0d0056001853301f60de41d881ab138e141c43e80db0e664e62006c00325b60dc47d44007800e003400a801d18ce10149ff8c70803b00541ba93ff0279005621881cb08c6058c0e98059275217dc88e87330bba00e400a812e801b00340a3800f8862072c231803b017602f415a801303a6477c9ff83e504ee003c118801c801f063c0c29076801b1234245800d03a610c40e58463069a0b42006c2b50862072c2318163020a176c2da834d005644dc2294007828e31b46358375000e10c40b184c309f6106407784310396118c01c81c302e5001e0018d71001a001c6dc800f1b4a12dc148400f9ae200340038db902f2000c1df8dae800f051c6368c6b06ea0034007928f000e1312007c1cf056900366368c6b06ea10c40098163039612bc47d800f099612f498e84631b4a041412c86910b6a06e465e800d05b6039c976834d03e2360a007cc6d18d6) (q (ReplayFast.packedGroup 4 0x1c10380010356001400081cb0006002400389fb001a28048419023234e003e4da8099067e06643298185202d003600680008013001c00540038396000c000800906fe0a440fa8013000e420c0058033001a06ac1d889ed14022fa47c389bc8013051c003800909f600b40b38023278e002e7d4800080130004003800925ea0c92004c003000a00041068291000e189c01690231f5206ac12089fb1406037c4da4007800e056c003808f0056021a003c1cb02f6004400582a7000e002411d800e8013002c004800f9fce0002004c0050002055c13680090036067c3d040098006001402f8135014e4f02003c001054e023c0b284310012051c26092c5001e00a4022823b2376001a008c0110002005c53580c1036e2f72008c1cb002213ec0bd40118002014404384dd002e004400480191f59004600080870106005c26e805100320074008819d036e2fe2008c00500021d7c7d68003000a000482790c30486051418f805b016a19341d1811b0022082c0db84a8803b014404384dd002e00642418715088a00741c9801f05ba2e840db8000803f3eb400040198002120c0ab80c105ea2a045418be9088a28dc7c28a44802f067c000c1cb0006000400c8715002e007c010818901e205c415381f5006100860e580030002005c00c8021058a) (ReplayFast.packedGroup 2 0x280030e6609dc041816f02e2002c0168007076200049e589bc800b07cc0014001800a0054000400783560002001c001000605c400390232105001e000800302c605c41038001039600240018163000e05c40b790830356469c0078a0080130004002800302e20322003c00302e2002a001c0010006)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok30306 : (runProg 6 (evenMask 217) (s30306,get4 s30306 0) p30306).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R1_H4_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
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
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z325 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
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
  have Z355 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z358 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z362 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z368 := (m.upC 7 0 [5, 15, 39] (by decide))
  have Z371 := (m.upC 7 0 [3, 15, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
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
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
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
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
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
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1120 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1171 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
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
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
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
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1386 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1392 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1393 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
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
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1427 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1441 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1465 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1469 := (m.upC 28 0 [29, 24] (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
  have Z1471 := (m.upC 28 0 [29, 12] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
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
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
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
  have Z1606 := (m.sepC 31 (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1835 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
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
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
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
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2305 := (m.upC 44 0 [46, 12] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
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
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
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
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2454 := (m.upC 47 0 [43, 63, 15] (by decide))
  have Z2455 := (m.upC 47 0 [39, 63, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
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
  have Z2526 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2527 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2529 := (m.upC 49 0 [48, 53, 17] (by decide))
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
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2745 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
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
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2845 := (m.upC 55 0 [54, 51, 63] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2848 := (m.upC 55 0 [54, 63, 39] (by decide))
  have Z2851 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2854 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2857 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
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
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3020 := (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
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
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3216 := (m.upC 62 0 [63, 58, 54] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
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
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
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
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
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
  have Z3935 := (m.poolC true [35] [16, 32] 1 0 (by decide))
  have Z3986 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4038 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4046 := (m.poolC true [7, 62] [16] 1 0 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4150 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4174 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4178 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4214 := (m.poolC true [14, 35] [16] 1 0 (by decide))
  have Z4218 := (m.poolC true [14, 37] [16] 1 0 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4242 := (m.poolC true [14, 59] [16] 1 0 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4278 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4298 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4302 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4310 := (m.poolC true [19, 62] [16] 1 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4330 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4358 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4410 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4458 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4502 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4538 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4542 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4550 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4575 := (m.poolC true [35, 55] [32] 0 0 (by decide))
  have Z4578 := (m.poolC true [35, 59] [16] 1 0 (by decide))
  have Z4606 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4610 := (m.poolC true [37, 59] [16] 1 0 (by decide))
  have Z4614 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4618 := (m.poolC true [37, 62] [16] 1 0 (by decide))
  have Z4662 := (m.poolC true [41, 59] [16] 1 0 (by decide))
  have Z4682 := (m.poolC true [42, 59] [16] 1 0 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4698 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4710 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4722 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4726 := (m.poolC true [59, 62] [16] 1 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5907 := (m.poolC false [23] [12, 60] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 10] [12] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 23] [12] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [12] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 39] [12] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 51] [12] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 53] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 23] [12] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 58] [60] 0 1 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 23] [60] 0 1 (by decide))
  have Z6170 := (m.poolC false [9, 10] [12] 1 0 (by decide))
  have Z6172 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6186 := (m.poolC false [9, 23] [12] 1 0 (by decide))
  have Z6188 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6204 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6222 := (m.poolC false [9, 57] [12] 1 0 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 58] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6246 := (m.poolC false [10, 23] [12] 1 0 (by decide))
  have Z6248 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 43] [12] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 58] [60] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 34] [12] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 39] [12] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 43] [12] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6450 := (m.poolC false [23, 27] [12] 1 0 (by decide))
  have Z6452 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 34] [12] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6462 := (m.poolC false [23, 39] [12] 1 0 (by decide))
  have Z6464 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6466 := (m.poolC false [23, 43] [12] 1 0 (by decide))
  have Z6468 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6470 := (m.poolC false [23, 51] [12] 1 0 (by decide))
  have Z6472 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6474 := (m.poolC false [23, 53] [12] 1 0 (by decide))
  have Z6475 := (m.poolC false [23, 53] [60] 0 0 (by decide))
  have Z6476 := (m.poolC false [23, 53] [60] 0 1 (by decide))
  have Z6478 := (m.poolC false [23, 54] [12] 1 0 (by decide))
  have Z6480 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6482 := (m.poolC false [23, 57] [12] 1 0 (by decide))
  have Z6484 := (m.poolC false [23, 57] [60] 0 1 (by decide))
  have Z6486 := (m.poolC false [23, 58] [12] 1 0 (by decide))
  have Z6488 := (m.poolC false [23, 58] [60] 0 1 (by decide))
  have Z6490 := (m.poolC false [23, 63] [12] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6525 := (m.poolC false [27, 58] [12] 0 0 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 39] [12] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6604 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6628 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 63] [60] 0 1 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 10, 53] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 10, 57] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 63] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 58] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 27, 58] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 58] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 43] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 57] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 58] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 10, 53] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 27, 58] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [9, 54, 57] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [10, 17, 53] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [10, 17, 57] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [10, 23, 53] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [10, 23, 54] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [10, 23, 57] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 23, 58] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 27, 58] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [10, 39, 53] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [10, 43, 57] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [10, 43, 58] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [10, 51, 53] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [10, 54, 57] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [10, 57, 58] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [10, 57, 63] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 58] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 58] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 39, 57] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 57, 63] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 58] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 34, 57] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 34, 58] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 58] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 43, 57] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 43, 58] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 51, 58] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 53, 58] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 54, 58] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 57, 58] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 34, 58] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [27, 43, 58] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [27, 53, 54] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [39, 43, 58] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [43, 57, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [43, 58, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  intro h12 h16 h24 h60 h66 h76 h80 h88 h98 h103 h104 h124
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u66 := negOk (f:=f) (i:=66) (fun eq => h66 ((cell (p:=z) (x:=1) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := posOk (f:=f) (i:=98) ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mpr h98)
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u29 := Z1466
  have u93 := Z1467
  have u34 := (R u98 Z1712 98)
  have u39 := (R u103 Z1977 103)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u97 := (R u113 (R u98 (R u65 Z1695 65) 98) 113)
  have good : Claims4 f s30306 := ⟨⟨⟨⟨⟨⟨(R u1 Z7 1),Z3761,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z986,(R (R Z5190 u60 60) u124 124),Z986,Z986⟩,⟨(R Z1815 u97 97),(R (R Z5771 u60 60) u124 124),(R Z1815 u97 97),(R Z1815 u97 97)⟩,⟨Z2661,(R (R Z7115 u24 24) u88 88),Z2661,Z2661⟩⟩,⟨⟨Z281,(R (R Z4242 u60 60) u124 124),Z281,Z281⟩,⟨Z1190,(R (R Z5310 u60 60) u124 124),Z1190,Z1190⟩,⟨(R Z2055 u39 39),(R (R Z6054 u24 24) u88 88),(R Z2055 u39 39),(R Z2055 u39 39)⟩,⟨Z2852,Z7346,Z2852,Z2852⟩⟩,⟨⟨Z492,(R (R Z4765 u60 60) u124 124),Z492,Z492⟩,⟨Z1396,Z5463,Z1396,Z1396⟩,⟨(R u45 Z2299 45),(R (R Z6470 u24 24) u88 88),(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨Z3183,(R (R (R Z7660 u24 24) u88 88) u104 104),Z3183,Z3183⟩⟩,⟨⟨(R Z721 u80 80),Z4899,(R Z721 u80 80),(R Z721 u80 80)⟩,⟨(R u93 Z1527 93),(R (R Z5622 u60 60) u124 124),(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R Z2484 u80 80),(R (R Z6806 u24 24) u88 88),(R Z2484 u80 80),(R Z2484 u80 80)⟩,Z3434⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3843,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z1023,(R (R Z5219 u60 60) u124 124),Z1023,Z1023⟩,⟨Z1853,(R (R Z5808 u60 60) u124 124),Z1853,Z1853⟩,⟨(R u113 Z2719 113),Z7208,(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨Z328,(R (R Z4358 u60 60) u124 124),Z328,Z328⟩,⟨(R u93 Z1293 93),Z5352,(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨Z2175,(R Z6204 u104 104),Z2175,Z2175⟩,⟨(R u113 Z2927 113),(R (R Z7503 u24 24) u88 88),(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨Z555,Z4793,Z555,Z555⟩,⟨(R u12 Z1419 12),Z5505,(R u12 Z1419 12),(R u12 Z1419 12)⟩,⟨(R u109 Z2323 109),Z6516,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3237,(R (R Z7677 u24 24) u88 88),Z3237,Z3237⟩⟩,⟨⟨(R u16 (R u12 Z783 12) 16),Z5083,(R u16 (R u12 Z783 12) 16),(R u16 (R u12 Z783 12) 16)⟩,⟨(R u29 Z1564 29),(R (R Z5660 u60 60) u124 124),(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u113 (R Z2521 u97 97) 113),Z6837,(R u113 (R Z2521 u97 97) 113),(R u113 (R Z2521 u97 97) 113)⟩,Z3527⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3879,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R u93 Z1077 93),Z5253,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨(R Z1946 u34 34),Z5864,(R Z1946 u34 34),(R Z1946 u34 34)⟩,⟨Z2776,Z7242,Z2776,Z2776⟩⟩,⟨⟨Z347,(R (R Z4502 u60 60) u124 124),Z347,Z347⟩,⟨Z1344,(R (R Z5387 u60 60) u124 124),Z1344,Z1344⟩,⟨Z2220,Z6350,Z2220,Z2220⟩,⟨Z2991,Z7560,Z2991,Z2991⟩⟩,⟨⟨(R u16 (R u12 Z572 12) 16),Z4831,(R u16 (R u12 Z572 12) 16),(R u16 (R u12 Z572 12) 16)⟩,⟨(R u29 Z1469 29),(R (R Z5539 u60 60) u124 124),(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨(R u109 Z2359 109),(R Z6628 u104 104),(R u109 Z2359 109),(R u109 Z2359 109)⟩,⟨Z3278,(R Z7711 u104 104),Z3278,Z3278⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z5131,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1606,(R (R Z5702 u60 60) u124 124),Z1606,Z1606⟩,⟨(R u113 Z2557 113),Z6869,(R u113 Z2557 113),(R u113 Z2557 113)⟩,Z3591⟩⟩,⟨⟨⟨(R u1 Z195 1),Z4134,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1140,Z5280,Z1140,Z1140⟩,⟨(R (R u103 Z2024 103) u104 104),(R (R Z5982 u24 24) u88 88),(R (R u103 Z2024 103) u104 104),(R (R u103 Z2024 103) u104 104)⟩,⟨Z2820,(R (R Z7308 u24 24) u88 88),Z2820,Z2820⟩⟩,⟨⟨(R (R (R Z403 u80 80) u88 88) u104 104),(R (R Z4698 u60 60) u124 124),(R (R (R Z403 u80 80) u88 88) u104 104),(R (R (R Z403 u80 80) u88 88) u104 104)⟩,⟨Z1370,Z5425,Z1370,Z1370⟩,⟨(R u12 Z2246 12),(R Z6420 u104 104),(R u12 Z2246 12),(R u12 Z2246 12)⟩,⟨(R Z3048 u124 124),Z7618,(R Z3048 u124 124),(R Z3048 u124 124)⟩⟩,⟨⟨(R u45 (R u29 Z628 29) 45),(R (R Z4865 u60 60) u124 124),(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨(R u93 Z1493 93),Z5588,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u109 (R u103 Z2419 103) 109),(R Z6756 u104 104),(R u109 (R u103 Z2419 103) 109),(R u109 (R u103 Z2419 103) 109)⟩,⟨(R Z3313 u124 124),Z7795,(R Z3313 u124 124),(R Z3313 u124 124)⟩⟩,⟨⟨(R Z934 u66 66),Z5160,(R Z934 u66 66),(R Z934 u66 66)⟩,⟨(R u98 (R (R Z1760 u66 66) u97 97) 98),Z5738,(R u98 (R (R Z1760 u66 66) u97 97) 98),(R u98 (R (R Z1760 u66 66) u97 97) 98)⟩,⟨(R u113 Z2605 113),Z7054,(R u113 Z2605 113),(R u113 Z2605 113)⟩,Z3651⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3793,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z992,Z5198,Z992,Z992⟩,⟨Z1825,Z5781,Z1825,Z1825⟩,⟨Z2673,(R Z7147 u104 104),Z2673,Z2673⟩⟩,⟨⟨Z288,Z4258,Z288,Z288⟩,⟨Z1194,Z5322,Z1194,Z1194⟩,⟨(R u109 Z2116 109),Z6092,(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨(R Z2864 u24 24),(R Z7370 u104 104),(R Z2864 u24 24),(R Z2864 u24 24)⟩⟩,⟨⟨(R (R Z509 u66 66) u76 76),Z4770,(R (R Z509 u66 66) u76 76),(R (R Z509 u66 66) u76 76)⟩,⟨Z1406,Z5476,Z1406,Z1406⟩,⟨(R u45 Z2308 45),(R (R Z6476 u24 24) u88 88),(R u45 Z2308 45),(R u45 Z2308 45)⟩,⟨Z3199,(R (R (R Z7664 u24 24) u88 88) u104 104),Z3199,Z3199⟩⟩,⟨⟨Z750,Z5058,Z750,Z750⟩,⟨(R u93 Z1531 93),Z5638,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u49 Z2490 49),(R (R (R Z6821 u24 24) u88 88) u104 104),(R u49 Z2490 49),(R u49 Z2490 49)⟩,Z3458⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3854,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z1031,Z5230,Z1031,Z1031⟩,⟨(R u98 Z1860 98),Z5812,(R u98 Z1860 98),(R u98 Z1860 98)⟩,⟨Z2745,Z7216,Z2745,Z2745⟩⟩,⟨⟨Z332,Z4386,Z332,Z332⟩,⟨Z1321,Z5368,Z1321,Z1321⟩,⟨(R u98 Z2180 98),Z6224,(R u98 Z2180 98),(R u98 Z2180 98)⟩,⟨(R u113 Z2939 113),(R (R Z7507 u24 24) u88 88),(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩,⟨⟨(R Z559 u76 76),Z4808,(R Z559 u76 76),(R Z559 u76 76)⟩,⟨(R u12 Z1427 12),Z5515,(R u12 Z1427 12),(R u12 Z1427 12)⟩,⟨(R u109 Z2328 109),(R Z6570 u104 104),(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨Z3255,(R (R Z7681 u24 24) u88 88),Z3255,Z3255⟩⟩,⟨⟨(R u16 Z787 16),Z5093,(R u16 Z787 16),(R u16 Z787 16)⟩,⟨(R u29 Z1568 29),Z5674,(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R u49 Z2526 49),Z6850,(R u49 Z2526 49),(R u49 Z2526 49)⟩,Z3536⟩⟩,⟨⟨⟨(R u12 Z159 12),Z3883,(R u12 Z159 12),(R u12 Z159 12)⟩,⟨Z1095,Z5259,Z1095,Z1095⟩,⟨(R u98 Z1956 98),Z5868,(R u98 Z1956 98),(R u98 Z1956 98)⟩,⟨Z2782,Z7247,Z2782,Z2782⟩⟩,⟨⟨Z357,(R (R Z4542 u60 60) u124 124),Z357,Z357⟩,⟨Z1349,(R (R Z5405 u60 60) u124 124),Z1349,Z1349⟩,⟨Z2225,Z6366,Z2225,Z2225⟩,⟨(R Z2996 u124 124),(R (R Z7571 u24 24) u88 88),(R Z2996 u124 124),(R Z2996 u124 124)⟩⟩,⟨⟨(R u16 (R u12 Z576 12) 16),Z4838,(R u16 (R u12 Z576 12) 16),(R u16 (R u12 Z576 12) 16)⟩,⟨(R u29 Z1474 29),Z5554,(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R u109 Z2363 109),Z6680,(R u109 Z2363 109),(R u109 Z2363 109)⟩,⟨Z3292,Z7722,Z3292,Z3292⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z5136,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R (R Z1653 u80 80) u88 88),(R (R Z5714 u60 60) u124 124),(R (R Z1653 u80 80) u88 88),(R (R Z1653 u80 80) u88 88)⟩,⟨(R u49 Z2577 49),(R (R Z6889 u24 24) u88 88),(R u49 Z2577 49),(R u49 Z2577 49)⟩,Z3613⟩⟩,⟨⟨⟨(R u65 Z232 65),Z4154,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R Z1144 u88 88),Z5294,(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨(R (R u103 Z2028 103) u104 104),Z5996,(R (R u103 Z2028 103) u104 104),(R (R u103 Z2028 103) u104 104)⟩,⟨(R u103 Z2827 103),(R (R Z7320 u24 24) u88 88),(R u103 Z2827 103),(R u103 Z2827 103)⟩⟩,⟨⟨(R u65 Z440 65),Z4714,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1383,Z5437,Z1383,Z1383⟩,⟨(R u12 Z2255 12),Z6432,(R u12 Z2255 12),(R u12 Z2255 12)⟩,⟨(R u45 (R u29 Z3115 29) 45),(R (R Z7636 u24 24) u88 88),(R u45 (R u29 Z3115 29) 45),(R u45 (R u29 Z3115 29) 45)⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z4872,(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u93 Z1497 93),Z5599,(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u109 (R u103 Z2423 103) 109),Z6761,(R u109 (R u103 Z2423 103) 109),(R u109 (R u103 Z2423 103) 109)⟩,⟨Z3318,(R Z7803 u104 104),Z3318,Z3318⟩⟩,⟨⟨Z960,Z5173,Z960,Z960⟩,⟨Z1765,Z5743,Z1765,Z1765⟩,⟨(R u113 Z2615 113),Z7084,(R u113 Z2615 113),(R u113 Z2615 113)⟩,Z3691⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u97 97),Z3800,(R (R (R u65 Z34 65) u66 66) u97 97),(R (R (R u65 Z34 65) u66 66) u97 97)⟩,⟨Z999,(R (R Z5205 u60 60) u124 124),Z999,Z999⟩,⟨Z1835,(R (R Z5786 u60 60) u124 124),Z1835,Z1835⟩,⟨(R Z2678 u124 124),Z7179,(R Z2678 u124 124),(R Z2678 u124 124)⟩⟩,⟨⟨(R Z295 u66 66),Z4298,(R Z295 u66 66),(R Z295 u66 66)⟩,⟨(R Z1198 u88 88),Z5334,(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨(R Z2133 u97 97),Z6170,(R Z2133 u97 97),(R Z2133 u97 97)⟩,⟨Z2871,Z7382,Z2871,Z2871⟩⟩,⟨⟨(R u12 Z513 12),Z4775,(R u12 Z513 12),(R u12 Z513 12)⟩,⟨Z1410,Z5494,Z1410,Z1410⟩,⟨(R u109 Z2315 109),(R (R Z6484 u24 24) u88 88),(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z3208,(R (R Z7669 u24 24) u88 88),Z3208,Z3208⟩⟩,⟨⟨(R Z773 u80 80),Z5063,(R Z773 u80 80),(R Z773 u80 80)⟩,⟨(R u93 Z1535 93),Z5645,(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u113 Z2508 113),(R (R Z6825 u24 24) u88 88),(R u113 Z2508 113),(R u113 Z2508 113)⟩,Z3489⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3866,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R Z1038 u88 88),Z5241,(R Z1038 u88 88),(R Z1038 u88 88)⟩,⟨(R u109 (R u103 Z1899 103) 109),Z5816,(R u109 (R u103 Z1899 103) 109),(R u109 (R u103 Z1899 103) 109)⟩,⟨Z2754,(R (R Z7231 u24 24) u88 88),Z2754,Z2754⟩⟩,⟨⟨(R u103 Z336 103),Z4418,(R u103 Z336 103),(R u103 Z336 103)⟩,⟨Z1328,Z5372,Z1328,Z1328⟩,⟨Z2197,(R (R Z6246 u24 24) u88 88),Z2197,Z2197⟩,⟨Z2965,(R (R Z7511 u24 24) u88 88),Z2965,Z2965⟩⟩,⟨⟨(R Z563 u76 76),Z4813,(R Z563 u76 76),(R Z563 u76 76)⟩,⟨Z1444,Z5525,Z1444,Z1444⟩,⟨(R u45 Z2334 45),Z6580,(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨Z3263,(R (R Z7686 u24 24) u88 88),Z3263,Z3263⟩⟩,⟨⟨(R u16 Z791 16),Z5108,(R u16 Z791 16),(R u16 Z791 16)⟩,⟨(R u93 Z1582 93),Z5693,(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u113 Z2549 113),(R Z6857 u104 104),(R u113 Z2549 113),(R u113 Z2549 113)⟩,Z3564⟩⟩,⟨⟨⟨Z174,Z3935,Z174,Z174⟩,⟨(R Z1117 u24 24),Z5264,(R Z1117 u24 24),(R Z1117 u24 24)⟩,⟨(R u98 Z1969 98),(R (R Z5872 u60 60) u124 124),(R u98 Z1969 98),(R u98 Z1969 98)⟩,⟨Z2786,(R Z7265 u104 104),Z2786,Z2786⟩⟩,⟨⟨(R u16 Z364 16),(R (R Z4578 u60 60) u124 124),(R u16 Z364 16),(R u16 Z364 16)⟩,⟨Z1355,Z5410,Z1355,Z1355⟩,⟨Z2236,Z6392,Z2236,Z2236⟩,⟨Z3018,(R (R Z7575 u24 24) u88 88),Z3018,Z3018⟩⟩,⟨⟨(R u12 Z580 12),Z4849,(R u12 Z580 12),(R u12 Z580 12)⟩,⟨(R u93 Z1485 93),Z5571,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u45 Z2385 45),(R Z6723 u104 104),(R u45 Z2385 45),(R u45 Z2385 45)⟩,⟨Z3299,(R Z7769 u104 104),Z3299,Z3299⟩⟩,⟨⟨Z920,Z5142,Z920,Z920⟩,⟨(R (R Z1657 u80 80) u88 88),Z5721,(R (R Z1657 u80 80) u88 88),(R (R Z1657 u80 80) u88 88)⟩,⟨(R u49 Z2587 49),(R (R (R Z6974 u24 24) u88 88) u104 104),(R u49 Z2587 49),(R u49 Z2587 49)⟩,Z3617⟩⟩,⟨⟨⟨Z255,Z4182,Z255,Z255⟩,⟨Z1148,Z5301,Z1148,Z1148⟩,⟨Z2043,Z6006,Z2043,Z2043⟩,⟨Z2835,(R (R Z7336 u24 24) u88 88),Z2835,Z2835⟩⟩,⟨⟨(R u65 Z452 65),Z4752,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1388,Z5441,Z1388,Z1388⟩,⟨Z2269,(R (R Z6450 u24 24) u88 88),Z2269,Z2269⟩,⟨(R u109 (R u93 Z3150 93) 109),(R (R Z7640 u24 24) u88 88),(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨Z696,Z4885,Z696,Z696⟩,⟨(R u29 Z1502 29),Z5607,(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u16 Z2453 16),(R Z6771 u104 104),(R u16 Z2453 16),(R u16 Z2453 16)⟩,⟨Z3337,Z7818,Z3337,Z3337⟩⟩,⟨⟨Z970,(R (R Z5180 u60 60) u124 124),Z970,Z970⟩,⟨(R Z1791 u39 39),(R (R Z5747 u60 60) u124 124),(R Z1791 u39 39),(R Z1791 u39 39)⟩,⟨Z2628,Z7091,Z2628,Z2628⟩,Z3716⟩⟩⟩,⟨⟨⟨⟨(R u1 Z41 1),Z3827,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1009,Z5213,Z1009,Z1009⟩,⟨(R u98 Z1846 98),(R (R Z5799 u60 60) u124 124),(R u98 Z1846 98),(R u98 Z1846 98)⟩,⟨(R u49 Z2682 49),Z7183,(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨Z300,Z4314,Z300,Z300⟩,⟨(R u93 Z1281 93),Z5346,(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z2159,(R (R Z6186 u24 24) u88 88),Z2159,Z2159⟩,⟨(R (R Z2891 u88 88) u104 104),Z7396,(R (R Z2891 u88 88) u104 104),(R (R Z2891 u88 88) u104 104)⟩⟩,⟨⟨Z531,Z4782,Z531,Z531⟩,⟨Z1414,(R (R Z5500 u60 60) u124 124),Z1414,Z1414⟩,⟨(R u109 Z2319 109),(R (R Z6492 u24 24) u88 88),(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z3232,(R (R Z7673 u24 24) u88 88),Z3232,Z3232⟩⟩,⟨⟨(R u16 Z779 16),Z5069,(R u16 Z779 16),(R u16 Z779 16)⟩,⟨(R u29 Z1554 29),(R (R Z5650 u60 60) u124 124),(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u113 Z2514 113),(R Z6831 u104 104),(R u113 Z2514 113),(R u113 Z2514 113)⟩,Z3501⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3875,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1042,Z5246,Z1042,Z1042⟩,⟨(R u109 (R u103 Z1912 103) 109),(R (R Z5854 u60 60) u124 124),(R u109 (R u103 Z1912 103) 109),(R u109 (R u103 Z1912 103) 109)⟩,⟨Z2771,(R (R Z7235 u24 24) u88 88),Z2771,Z2771⟩⟩,⟨⟨Z343,Z4454,Z343,Z343⟩,⟨Z1336,(R (R Z5379 u60 60) u124 124),Z1336,Z1336⟩,⟨Z2212,(R Z6264 u104 104),Z2212,Z2212⟩,⟨Z2979,Z7517,Z2979,Z2979⟩⟩,⟨⟨(R u12 Z568 12),(R (R Z4823 u60 60) u124 124),(R u12 Z568 12),(R u12 Z568 12)⟩,⟨(R (R Z1463 u76 76) u124 124),Z5531,(R (R Z1463 u76 76) u124 124),(R (R Z1463 u76 76) u124 124)⟩,⟨(R u45 Z2339 45),(R Z6606 u104 104),(R u45 Z2339 45),(R u45 Z2339 45)⟩,⟨Z3268,(R Z7706 u104 104),Z3268,Z3268⟩⟩,⟨⟨(R u16 (R u12 Z795 12) 16),Z5118,(R u16 (R u12 Z795 12) 16),(R u16 (R u12 Z795 12) 16)⟩,⟨(R u93 Z1592 93),Z5698,(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R u113 Z2553 113),(R Z6861 u104 104),(R u113 Z2553 113),(R u113 Z2553 113)⟩,Z3572⟩⟩,⟨⟨⟨(R (R Z189 u66 66) u76 76),Z4046,(R (R Z189 u66 66) u76 76),(R (R Z189 u66 66) u76 76)⟩,⟨(R Z1121 u24 24),Z5273,(R Z1121 u24 24),(R Z1121 u24 24)⟩,⟨(R u103 Z2019 103),Z5974,(R u103 Z2019 103),(R u103 Z2019 103)⟩,⟨(R u103 Z2816 103),Z7275,(R u103 Z2816 103),(R u103 Z2816 103)⟩⟩,⟨⟨Z380,Z4618,Z380,Z380⟩,⟨Z1359,(R (R Z5415 u60 60) u124 124),Z1359,Z1359⟩,⟨Z2240,Z6408,Z2240,Z2240⟩,⟨Z3042,Z7585,Z3042,Z3042⟩⟩,⟨⟨(R u16 (R u12 Z584 12) 16),Z4855,(R u16 (R u12 Z584 12) 16),(R u16 (R u12 Z584 12) 16)⟩,⟨(R u93 Z1489 93),Z5579,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u109 Z2409 109),Z6748,(R u109 Z2409 109),(R u109 Z2409 109)⟩,⟨Z3306,Z7776,Z3306,Z3306⟩⟩,⟨⟨(R Z930 u66 66),Z5146,(R Z930 u66 66),(R Z930 u66 66)⟩,⟨(R u98 Z1750 98),Z5733,(R u98 Z1750 98),(R u98 Z1750 98)⟩,⟨(R u49 Z2591 49),(R (R Z6981 u24 24) u88 88),(R u49 Z2591 49),(R u49 Z2591 49)⟩,Z3644⟩⟩,⟨⟨⟨Z267,Z4210,Z267,Z267⟩,⟨(R Z1172 u24 24),Z5306,(R Z1172 u24 24),(R Z1172 u24 24)⟩,⟨Z2049,Z6024,Z2049,Z2049⟩,⟨Z2845,(R (R Z7340 u24 24) u88 88),Z2845,Z2845⟩⟩,⟨⟨(R u12 Z472 12),Z4759,(R u12 Z472 12),(R u12 Z472 12)⟩,⟨Z1392,Z5458,Z1392,Z1392⟩,⟨(R (R Z2291 u76 76) u124 124),(R (R (R Z6462 u24 24) u88 88) u104 104),(R (R Z2291 u76 76) u124 124),(R (R Z2291 u76 76) u124 124)⟩,⟨Z3179,(R (R Z7653 u24 24) u88 88),Z3179,Z3179⟩⟩,⟨⟨Z717,Z4894,Z717,Z717⟩,⟨(R u29 Z1507 29),Z5618,(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨Z2467,Z6778,Z2467,Z2467⟩,⟨Z3353,Z7834,Z3353,Z3353⟩⟩,⟨⟨Z980,Z5186,Z980,Z980⟩,⟨Z1799,(R (R Z5751 u60 60) u124 124),Z1799,Z1799⟩,⟨Z2651,(R (R (R Z7110 u24 24) u88 88) u104 104),Z2651,Z2651⟩,Z3735⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z3762,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z988,(R (R Z5191 u60 60) u124 124),Z988,Z988⟩,⟨Z1818,Z5774,Z1818,Z1818⟩,⟨Z2664,(R (R Z7116 u24 24) u88 88),Z2664,Z2664⟩⟩,⟨⟨Z282,Z4246,Z282,Z282⟩,⟨Z1191,(R (R Z5311 u60 60) u124 124),Z1191,Z1191⟩,⟨(R u45 Z2084 45),(R (R Z6056 u24 24) u88 88),(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨Z2854,Z7347,Z2854,Z2854⟩⟩,⟨⟨Z504,Z4766,Z504,Z504⟩,⟨Z1400,Z5464,Z1400,Z1400⟩,⟨(R u45 Z2303 45),(R (R Z6472 u24 24) u88 88),(R u45 Z2303 45),(R u45 Z2303 45)⟩,⟨Z3195,(R (R (R Z7661 u24 24) u88 88) u104 104),Z3195,Z3195⟩⟩,⟨⟨Z722,(R (R Z4901 u60 60) u124 124),Z722,Z722⟩,⟨(R u93 Z1528 93),Z5623,(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R (R Z2485 u80 80) u104 104),(R Z6810 u104 104),(R (R Z2485 u80 80) u104 104),(R (R Z2485 u80 80) u104 104)⟩,Z3451⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3847,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1024,Z5220,Z1024,Z1024⟩,⟨Z1854,Z5809,Z1854,Z1854⟩,⟨(R u113 Z2720 113),Z7209,(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨Z329,Z4362,Z329,Z329⟩,⟨(R u93 Z1299 93),Z5357,(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨(R u98 Z2176 98),Z6210,(R u98 Z2176 98),(R u98 Z2176 98)⟩,⟨(R u113 Z2928 113),(R (R (R Z7504 u24 24) u88 88) u104 104),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨Z556,Z4794,Z556,Z556⟩,⟨(R u12 Z1421 12),(R (R Z5506 u60 60) u124 124),(R u12 Z1421 12),(R u12 Z1421 12)⟩,⟨(R u109 Z2324 109),Z6524,(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z3242,(R (R Z7678 u24 24) u88 88),Z3242,Z3242⟩⟩,⟨⟨(R u16 (R u12 Z784 12) 16),(R (R Z5085 u60 60) u124 124),(R u16 (R u12 Z784 12) 16),(R u16 (R u12 Z784 12) 16)⟩,⟨(R u29 Z1565 29),Z5662,(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨Z2522,Z6838,Z2522,Z2522⟩,Z3528⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3880,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u93 Z1082 93),Z5254,(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨(R Z1947 u34 34),Z5865,(R Z1947 u34 34),(R Z1947 u34 34)⟩,⟨Z2778,Z7243,Z2778,Z2778⟩⟩,⟨⟨Z353,Z4518,Z353,Z353⟩,⟨Z1345,Z5388,Z1345,Z1345⟩,⟨Z2222,(R (R Z6354 u24 24) u88 88),Z2222,Z2222⟩,⟨(R Z2993 u124 124),Z7565,(R Z2993 u124 124),(R Z2993 u124 124)⟩⟩,⟨⟨(R u12 Z573 12),Z4833,(R u12 Z573 12),(R u12 Z573 12)⟩,⟨(R u29 Z1470 29),Z5541,(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R u109 Z2360 109),Z6630,(R u109 Z2360 109),(R u109 Z2360 109)⟩,⟨Z3279,Z7716,Z3279,Z3279⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z5132,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R Z1628 u24 24),Z5704,(R Z1628 u24 24),(R Z1628 u24 24)⟩,⟨(R u113 (R u98 Z2558 98) 113),Z6871,(R u113 (R u98 Z2558 98) 113),(R u113 (R u98 Z2558 98) 113)⟩,Z3593⟩⟩,⟨⟨⟨(R u65 Z221 65),Z4138,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1141,Z5281,Z1141,Z1141⟩,⟨(R (R u103 Z2025 103) u104 104),(R (R Z5984 u24 24) u88 88),(R (R u103 Z2025 103) u104 104),(R (R u103 Z2025 103) u104 104)⟩,⟨(R u103 Z2821 103),Z7314,(R u103 Z2821 103),(R u103 Z2821 103)⟩⟩,⟨⟨(R (R (R Z404 u80 80) u88 88) u104 104),Z4702,(R (R (R Z404 u80 80) u88 88) u104 104),(R (R (R Z404 u80 80) u88 88) u104 104)⟩,⟨Z1375,Z5426,Z1375,Z1375⟩,⟨(R u12 Z2249 12),Z6422,(R u12 Z2249 12),(R u12 Z2249 12)⟩,⟨(R Z3049 u124 124),Z7631,(R Z3049 u124 124),(R Z3049 u124 124)⟩⟩,⟨⟨(R u45 (R u29 Z634 29) 45),Z4866,(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨(R u93 Z1494 93),Z5592,(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u109 Z2420 109),Z6757,(R u109 Z2420 109),(R u109 Z2420 109)⟩,⟨Z3314,(R Z7797 u104 104),Z3314,Z3314⟩⟩,⟨⟨Z936,Z5161,Z936,Z936⟩,⟨(R u98 (R (R Z1761 u66 66) u97 97) 98),Z5739,(R u98 (R (R Z1761 u66 66) u97 97) 98),(R u98 (R (R Z1761 u66 66) u97 97) 98)⟩,⟨(R u113 Z2612 113),(R (R Z7056 u24 24) u88 88),(R u113 Z2612 113),(R u113 Z2612 113)⟩,Z3672⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3794,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z993,Z5202,Z993,Z993⟩,⟨Z1826,Z5782,Z1826,Z1826⟩,⟨(R Z2675 u124 124),Z7158,(R Z2675 u124 124),(R Z2675 u124 124)⟩⟩,⟨⟨Z289,Z4270,Z289,Z289⟩,⟨(R Z1195 u88 88),Z5323,(R Z1195 u88 88),(R Z1195 u88 88)⟩,⟨(R u109 Z2121 109),Z6096,(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨(R Z2866 u24 24),(R Z7372 u104 104),(R Z2866 u24 24),(R Z2866 u24 24)⟩⟩,⟨⟨(R Z510 u66 66),Z4771,(R Z510 u66 66),(R Z510 u66 66)⟩,⟨Z1407,(R (R Z5478 u60 60) u124 124),Z1407,Z1407⟩,⟨(R u45 Z2312 45),(R (R Z6478 u24 24) u88 88),(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨Z3205,(R (R (R Z7665 u24 24) u88 88) u104 104),Z3205,Z3205⟩⟩,⟨⟨Z767,Z5059,Z767,Z767⟩,⟨(R u93 Z1532 93),(R (R Z5640 u60 60) u124 124),(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u49 Z2505 49),(R (R Z6822 u24 24) u88 88),(R u49 Z2505 49),(R u49 Z2505 49)⟩,Z3460⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3855,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨Z1035,(R (R Z5232 u60 60) u124 124),Z1035,Z1035⟩,⟨Z1864,Z5813,Z1864,Z1864⟩,⟨Z2748,(R (R Z7227 u24 24) u88 88),Z2748,Z2748⟩⟩,⟨⟨(R u103 Z333 103),Z4402,(R u103 Z333 103),(R u103 Z333 103)⟩,⟨Z1322,Z5369,Z1322,Z1322⟩,⟨(R u98 Z2182 98),Z6228,(R u98 Z2182 98),(R u98 Z2182 98)⟩,⟨Z2942,(R (R Z7508 u24 24) u88 88),Z2942,Z2942⟩⟩,⟨⟨(R Z560 u76 76),Z4809,(R Z560 u76 76),(R Z560 u76 76)⟩,⟨(R u12 Z1430 12),Z5516,(R u12 Z1430 12),(R u12 Z1430 12)⟩,⟨Z2329,(R Z6572 u104 104),Z2329,Z2329⟩,⟨Z3258,(R (R Z7683 u24 24) u88 88),Z3258,Z3258⟩⟩,⟨⟨(R u16 (R u12 Z788 12) 16),Z5097,(R u16 (R u12 Z788 12) 16),(R u16 (R u12 Z788 12) 16)⟩,⟨(R u29 Z1569 29),Z5675,(R u29 Z1569 29),(R u29 Z1569 29)⟩,⟨(R u49 Z2527 49),Z6851,(R u49 Z2527 49),(R u49 Z2527 49)⟩,Z3538⟩⟩,⟨⟨⟨(R u12 Z161 12),Z3884,(R u12 Z161 12),(R u12 Z161 12)⟩,⟨Z1101,Z5261,Z1101,Z1101⟩,⟨(R u98 Z1957 98),(R (R Z5869 u60 60) u124 124),(R u98 Z1957 98),(R u98 Z1957 98)⟩,⟨Z2783,(R Z7257 u104 104),Z2783,Z2783⟩⟩,⟨⟨(R u16 Z358 16),Z4546,(R u16 Z358 16),(R u16 Z358 16)⟩,⟨Z1350,Z5406,Z1350,Z1350⟩,⟨Z2229,Z6368,Z2229,Z2229⟩,⟨Z2997,(R (R Z7572 u24 24) u88 88),Z2997,Z2997⟩⟩,⟨⟨(R u16 (R u12 Z577 12) 16),Z4840,(R u16 (R u12 Z577 12) 16),(R u16 (R u12 Z577 12) 16)⟩,⟨(R u29 Z1477 29),Z5566,(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u109 Z2364 109),Z6708,(R u109 Z2364 109),(R u109 Z2364 109)⟩,⟨Z3293,Z7723,Z3293,Z3293⟩⟩,⟨⟨Z894,Z5138,Z894,Z894⟩,⟨(R Z1654 u88 88),Z5718,(R Z1654 u88 88),(R Z1654 u88 88)⟩,⟨(R u49 Z2578 49),(R (R Z6947 u24 24) u88 88),(R u49 Z2578 49),(R u49 Z2578 49)⟩,Z3614⟩⟩,⟨⟨⟨(R u65 Z233 65),Z4170,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R Z1145 u88 88),(R (R Z5295 u60 60) u124 124),(R Z1145 u88 88),(R Z1145 u88 88)⟩,⟨(R u103 Z2029 103),(R Z5998 u104 104),(R u103 Z2029 103),(R u103 Z2029 103)⟩,⟨(R u103 Z2830 103),(R (R Z7332 u24 24) u88 88),(R u103 Z2830 103),(R u103 Z2830 103)⟩⟩,⟨⟨(R u65 Z441 65),(R (R Z4722 u60 60) u124 124),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1384,Z5438,Z1384,Z1384⟩,⟨(R u12 Z2257 12),Z6434,(R u12 Z2257 12),(R u12 Z2257 12)⟩,⟨(R u45 (R u29 Z3121 29) 45),(R (R Z7637 u24 24) u88 88),(R u45 (R u29 Z3121 29) 45),(R u45 (R u29 Z3121 29) 45)⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),(R (R Z4873 u60 60) u124 124),(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u93 Z1498 93),Z5603,(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u109 Z2424 109),Z6763,(R u109 Z2424 109),(R u109 Z2424 109)⟩,⟨Z3325,(R Z7805 u104 104),Z3325,Z3325⟩⟩,⟨⟨Z967,Z5174,Z967,Z967⟩,⟨(R Z1786 u39 39),(R (R Z5744 u60 60) u124 124),(R Z1786 u39 39),(R Z1786 u39 39)⟩,⟨(R u113 Z2616 113),Z7086,(R u113 Z2616 113),(R u113 Z2616 113)⟩,Z3708⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z3811,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1003,Z5207,Z1003,Z1003⟩,⟨Z1836,(R (R Z5787 u60 60) u124 124),Z1836,Z1836⟩,⟨(R Z2679 u124 124),(R Z7180 u104 104),(R Z2679 u124 124),(R Z2679 u124 124)⟩⟩,⟨⟨(R Z296 u66 66),(R (R Z4302 u60 60) u124 124),(R Z296 u66 66),(R Z296 u66 66)⟩,⟨(R Z1199 u88 88),Z5335,(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨Z2136,Z6172,Z2136,Z2136⟩,⟨Z2877,Z7383,Z2877,Z2877⟩⟩,⟨⟨(R u12 Z518 12),Z4779,(R u12 Z518 12),(R u12 Z518 12)⟩,⟨Z1411,(R (R Z5496 u60 60) u124 124),Z1411,Z1411⟩,⟨(R u109 Z2316 109),(R (R Z6486 u24 24) u88 88),(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z3209,(R (R Z7670 u24 24) u88 88),Z3209,Z3209⟩⟩,⟨⟨(R Z774 u80 80),Z5064,(R Z774 u80 80),(R Z774 u80 80)⟩,⟨(R u93 Z1536 93),Z5646,(R u93 Z1536 93),(R u93 Z1536 93)⟩,⟨(R u113 Z2510 113),(R (R Z6826 u24 24) u88 88),(R u113 Z2510 113),(R u113 Z2510 113)⟩,Z3493⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3868,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1039,Z5242,Z1039,Z1039⟩,⟨(R u109 Z1905 109),(R (R Z5840 u60 60) u124 124),(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨Z2757,(R (R Z7232 u24 24) u88 88),Z2757,Z2757⟩⟩,⟨⟨Z340,Z4422,Z340,Z340⟩,⟨Z1330,Z5376,Z1330,Z1330⟩,⟨Z2198,(R (R Z6248 u24 24) u88 88),Z2198,Z2198⟩,⟨(R Z2967 u60 60),Z7513,(R Z2967 u60 60),(R Z2967 u60 60)⟩⟩,⟨⟨Z564,Z4814,Z564,Z564⟩,⟨Z1450,Z5527,Z1450,Z1450⟩,⟨(R u45 Z2335 45),Z6592,(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨Z3264,Z7702,Z3264,Z3264⟩⟩,⟨⟨(R u16 Z792 16),Z5110,(R u16 Z792 16),(R u16 Z792 16)⟩,⟨(R u93 Z1583 93),Z5694,(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨(R u113 Z2550 113),(R Z6858 u104 104),(R u113 Z2550 113),(R u113 Z2550 113)⟩,Z3566⟩⟩,⟨⟨⟨Z177,Z3986,Z177,Z177⟩,⟨(R Z1118 u24 24),(R (R Z5265 u60 60) u124 124),(R Z1118 u24 24),(R Z1118 u24 24)⟩,⟨(R Z1974 u104 104),(R (R Z5907 u24 24) u88 88),(R Z1974 u104 104),(R Z1974 u104 104)⟩,⟨Z2787,(R Z7266 u104 104),Z2787,Z2787⟩⟩,⟨⟨Z366,Z4606,Z366,Z366⟩,⟨Z1356,Z5411,Z1356,Z1356⟩,⟨Z2237,Z6396,Z2237,Z2237⟩,⟨(R Z3020 u60 60),(R (R Z7576 u24 24) u88 88),(R Z3020 u60 60),(R Z3020 u60 60)⟩⟩,⟨⟨(R u12 Z581 12),Z4850,(R u12 Z581 12),(R u12 Z581 12)⟩,⟨(R u93 Z1486 93),(R (R Z5574 u60 60) u124 124),(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u45 Z2394 45),Z6725,(R u45 Z2394 45),(R u45 Z2394 45)⟩,⟨Z3300,(R Z7770 u104 104),Z3300,Z3300⟩⟩,⟨⟨Z922,Z5143,Z922,Z922⟩,⟨(R (R Z1658 u80 80) u88 88),(R (R Z5722 u60 60) u124 124),(R (R Z1658 u80 80) u88 88),(R (R Z1658 u80 80) u88 88)⟩,⟨(R u49 Z2588 49),(R (R Z6976 u24 24) u88 88),(R u49 Z2588 49),(R u49 Z2588 49)⟩,Z3619⟩⟩,⟨⟨⟨Z261,Z4186,Z261,Z261⟩,⟨Z1167,Z5303,Z1167,Z1167⟩,⟨Z2044,Z6008,Z2044,Z2044⟩,⟨Z2840,(R (R Z7337 u24 24) u88 88),Z2840,Z2840⟩⟩,⟨⟨Z455,Z4753,Z455,Z455⟩,⟨Z1389,Z5449,Z1389,Z1389⟩,⟨Z2270,(R (R Z6452 u24 24) u88 88),Z2270,Z2270⟩,⟨(R u109 (R u93 Z3151 93) 109),(R (R Z7641 u24 24) u88 88),(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨Z714,(R (R Z4886 u60 60) u124 124),Z714,Z714⟩,⟨(R u29 Z1504 29),Z5611,(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R u16 Z2454 16),Z6772,(R u16 Z2454 16),(R u16 Z2454 16)⟩,⟨Z3339,Z7831,Z3339,Z3339⟩⟩,⟨⟨Z971,Z5183,Z971,Z971⟩,⟨(R u103 Z1796 103),Z5748,(R u103 Z1796 103),(R u103 Z1796 103)⟩,⟨Z2647,Z7092,Z2647,Z2647⟩,Z3719⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),Z3829,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1017,Z5216,Z1017,Z1017⟩,⟨(R u98 Z1847 98),Z5800,(R u98 Z1847 98),(R u98 Z1847 98)⟩,⟨(R u113 Z2708 113),Z7187,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨Z308,Z4326,Z308,Z308⟩,⟨(R u93 Z1286 93),Z5347,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R u98 Z2164 98),(R (R Z6188 u24 24) u88 88),(R u98 Z2164 98),(R u98 Z2164 98)⟩,⟨(R (R Z2892 u88 88) u104 104),(R (R Z7489 u24 24) u88 88),(R (R Z2892 u88 88) u104 104),(R (R Z2892 u88 88) u104 104)⟩⟩,⟨⟨Z550,Z4787,Z550,Z550⟩,⟨Z1415,Z5501,Z1415,Z1415⟩,⟨(R u109 Z2320 109),Z6500,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z3233,(R (R Z7674 u24 24) u88 88),Z3233,Z3233⟩⟩,⟨⟨(R u16 Z780 16),(R (R Z5070 u60 60) u124 124),(R u16 Z780 16),(R u16 Z780 16)⟩,⟨(R u29 Z1555 29),(R (R Z5651 u60 60) u124 124),(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u113 Z2515 113),Z6832,(R u113 Z2515 113),(R u113 Z2515 113)⟩,Z3503⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3876,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u29 Z1044 29),Z5247,(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨(R u109 Z1917 109),(R (R Z5857 u60 60) u124 124),(R u109 Z1917 109),(R u109 Z1917 109)⟩,⟨Z2773,(R (R Z7237 u24 24) u88 88),Z2773,Z2773⟩⟩,⟨⟨(R u103 Z344 103),(R (R Z4458 u60 60) u124 124),(R u103 Z344 103),(R u103 Z344 103)⟩,⟨Z1337,Z5383,Z1337,Z1337⟩,⟨Z2217,Z6268,Z2217,Z2217⟩,⟨Z2982,Z7518,Z2982,Z2982⟩⟩,⟨⟨(R u12 Z569 12),Z4824,(R u12 Z569 12),(R u12 Z569 12)⟩,⟨(R (R Z1464 u76 76) u124 124),Z5535,(R (R Z1464 u76 76) u124 124),(R (R Z1464 u76 76) u124 124)⟩,⟨(R u109 Z2356 109),(R Z6608 u104 104),(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨Z3272,(R Z7707 u104 104),Z3272,Z3272⟩⟩,⟨⟨(R u16 (R u12 Z796 12) 16),Z5122,(R u16 (R u12 Z796 12) 16),(R u16 (R u12 Z796 12) 16)⟩,⟨(R u93 Z1593 93),(R (R Z5699 u60 60) u124 124),(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u113 (R u98 Z2554 98) 113),Z6863,(R u113 (R u98 Z2554 98) 113),(R u113 (R u98 Z2554 98) 113)⟩,Z3574⟩⟩,⟨⟨⟨(R Z190 u66 66),Z4122,(R Z190 u66 66),(R Z190 u66 66)⟩,⟨Z1127,(R (R Z5274 u60 60) u124 124),Z1127,Z1127⟩,⟨(R u103 Z2021 103),Z5976,(R u103 Z2021 103),(R u103 Z2021 103)⟩,⟨Z2817,Z7278,Z2817,Z2817⟩⟩,⟨⟨(R (R Z400 u80 80) u88 88),(R (R Z4662 u60 60) u124 124),(R (R Z400 u80 80) u88 88),(R (R Z400 u80 80) u88 88)⟩,⟨Z1360,(R (R Z5416 u60 60) u124 124),Z1360,Z1360⟩,⟨Z2241,Z6414,Z2241,Z2241⟩,⟨Z3044,Z7587,Z3044,Z3044⟩⟩,⟨⟨(R u12 Z585 12),(R (R Z4856 u60 60) u124 124),(R u12 Z585 12),(R u12 Z585 12)⟩,⟨(R u93 Z1490 93),Z5580,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u109 (R u103 Z2410 103) 109),(R (R Z6752 u24 24) u88 88),(R u109 (R u103 Z2410 103) 109),(R u109 (R u103 Z2410 103) 109)⟩,⟨Z3310,Z7777,Z3310,Z3310⟩⟩,⟨⟨Z931,Z5147,Z931,Z931⟩,⟨(R u98 Z1752 98),Z5734,(R u98 Z1752 98),(R u98 Z1752 98)⟩,⟨(R u113 Z2602 113),Z7003,(R u113 Z2602 113),(R u113 Z2602 113)⟩,Z3645⟩⟩,⟨⟨⟨Z275,Z4214,Z275,Z275⟩,⟨(R Z1173 u24 24),(R (R Z5307 u60 60) u124 124),(R Z1173 u24 24),(R Z1173 u24 24)⟩,⟨Z2050,Z6036,Z2050,Z2050⟩,⟨Z2846,(R (R Z7341 u24 24) u88 88),Z2846,Z2846⟩⟩,⟨⟨(R u12 Z475 12),Z4761,(R u12 Z475 12),(R u12 Z475 12)⟩,⟨Z1393,Z5459,Z1393,Z1393⟩,⟨(R (R Z2292 u76 76) u124 124),(R (R (R Z6464 u24 24) u88 88) u104 104),(R (R Z2292 u76 76) u124 124),(R (R Z2292 u76 76) u124 124)⟩,⟨Z3180,(R (R Z7655 u24 24) u88 88),Z3180,Z3180⟩⟩,⟨⟨(R Z718 u80 80),(R (R Z4895 u60 60) u124 124),(R Z718 u80 80),(R Z718 u80 80)⟩,⟨(R u29 Z1508 29),Z5619,(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨Z2473,(R (R Z6794 u24 24) u88 88),Z2473,Z2473⟩,⟨Z3357,Z7841,Z3357,Z3357⟩⟩,⟨⟨Z983,(R (R Z5187 u60 60) u124 124),Z983,Z983⟩,⟨Z1800,Z5752,Z1800,Z1800⟩,⟨(R Z2652 u60 60),(R (R Z7111 u24 24) u88 88),(R Z2652 u60 60),(R Z2652 u60 60)⟩,Z3756⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),Z3763,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z989,Z5196,Z989,Z989⟩,⟨Z1823,(R (R Z5776 u60 60) u124 124),Z1823,Z1823⟩,⟨Z2667,(R (R Z7117 u24 24) u88 88),Z2667,Z2667⟩⟩,⟨⟨Z283,Z4250,Z283,Z283⟩,⟨Z1192,Z5312,Z1192,Z1192⟩,⟨(R u109 Z2110 109),Z6060,(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨Z2857,Z7351,Z2857,Z2857⟩⟩,⟨⟨(R (R Z506 u66 66) u76 76),Z4767,(R (R Z506 u66 66) u76 76),(R (R Z506 u66 66) u76 76)⟩,⟨Z1402,(R (R Z5470 u60 60) u124 124),Z1402,Z1402⟩,⟨(R u45 Z2305 45),(R (R Z6474 u24 24) u88 88),(R u45 Z2305 45),(R u45 Z2305 45)⟩,⟨Z3197,(R (R (R Z7662 u24 24) u88 88) u104 104),Z3197,Z3197⟩⟩,⟨⟨Z724,(R (R Z4902 u60 60) u124 124),Z724,Z724⟩,⟨(R u93 Z1529 93),Z5633,(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨(R (R Z2486 u80 80) u104 104),Z6813,(R (R Z2486 u80 80) u104 104),(R (R Z2486 u80 80) u104 104)⟩,Z3454⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3849,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1029,Z5221,Z1029,Z1029⟩,⟨(R u98 Z1858 98),Z5810,(R u98 Z1858 98),(R u98 Z1858 98)⟩,⟨Z2731,Z7210,Z2731,Z2731⟩⟩,⟨⟨(R u103 Z330 103),Z4370,(R u103 Z330 103),(R u103 Z330 103)⟩,⟨Z1304,Z5358,Z1304,Z1304⟩,⟨(R u98 Z2177 98),Z6216,(R u98 Z2177 98),(R u98 Z2177 98)⟩,⟨(R u113 Z2933 113),(R (R Z7505 u24 24) u88 88),(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨Z557,(R (R Z4796 u60 60) u124 124),Z557,Z557⟩,⟨Z1424,(R (R Z5507 u60 60) u124 124),Z1424,Z1424⟩,⟨(R u109 Z2325 109),Z6525,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3245,(R (R Z7679 u24 24) u88 88),Z3245,Z3245⟩⟩,⟨⟨(R u16 Z785 16),Z5087,(R u16 Z785 16),(R u16 Z785 16)⟩,⟨(R u29 Z1566 29),Z5667,(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R u49 Z2523 49),(R Z6848 u104 104),(R u49 Z2523 49),(R u49 Z2523 49)⟩,Z3530⟩⟩,⟨⟨⟨Z141,Z3881,Z141,Z141⟩,⟨(R u93 Z1083 93),(R (R Z5255 u60 60) u124 124),(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z1948,(R (R Z5866 u60 60) u124 124),Z1948,Z1948⟩,⟨Z2780,Z7245,Z2780,Z2780⟩⟩,⟨⟨Z354,Z4534,Z354,Z354⟩,⟨Z1347,Z5398,Z1347,Z1347⟩,⟨Z2223,(R (R Z6356 u24 24) u88 88),Z2223,Z2223⟩,⟨(R Z2994 u124 124),(R (R Z7567 u24 24) u88 88),(R Z2994 u124 124),(R Z2994 u124 124)⟩⟩,⟨⟨(R u12 Z574 12),Z4834,(R u12 Z574 12),(R u12 Z574 12)⟩,⟨(R u29 Z1471 29),(R (R Z5548 u60 60) u124 124),(R u29 Z1471 29),(R u29 Z1471 29)⟩,⟨(R u109 Z2361 109),Z6632,(R u109 Z2361 109),(R u109 Z2361 109)⟩,⟨Z3280,Z7718,Z3280,Z3280⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z5133,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1639,(R (R Z5705 u60 60) u124 124),Z1639,Z1639⟩,⟨Z2575,Z6874,Z2575,Z2575⟩,Z3594⟩⟩,⟨⟨⟨(R u65 Z226 65),Z4146,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R Z1142 u88 88),(R (R Z5282 u60 60) u124 124),(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨(R (R u103 Z2026 103) u104 104),Z5988,(R (R u103 Z2026 103) u104 104),(R (R u103 Z2026 103) u104 104)⟩,⟨Z2822,Z7315,Z2822,Z2822⟩⟩,⟨⟨(R (R (R Z405 u80 80) u88 88) u104 104),Z4706,(R (R (R Z405 u80 80) u88 88) u104 104),(R (R (R Z405 u80 80) u88 88) u104 104)⟩,⟨Z1380,Z5434,Z1380,Z1380⟩,⟨(R u12 Z2251 12),Z6424,(R u12 Z2251 12),(R u12 Z2251 12)⟩,⟨(R Z3050 u124 124),(R (R Z7634 u24 24) u88 88),(R Z3050 u124 124),(R Z3050 u124 124)⟩⟩,⟨⟨(R u109 (R u93 Z654 93) 109),Z4869,(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨(R u93 Z1495 93),Z5593,(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u109 Z2421 109),Z6758,(R u109 Z2421 109),(R u109 Z2421 109)⟩,⟨(R Z3315 u124 124),(R Z7798 u104 104),(R Z3315 u124 124),(R Z3315 u124 124)⟩⟩,⟨⟨Z941,(R (R Z5162 u60 60) u124 124),Z941,Z941⟩,⟨(R u98 (R (R Z1762 u66 66) u97 97) 98),(R (R Z5740 u60 60) u124 124),(R u98 (R (R Z1762 u66 66) u97 97) 98),(R u98 (R (R Z1762 u66 66) u97 97) 98)⟩,⟨(R u113 Z2613 113),(R Z7060 u104 104),(R u113 Z2613 113),(R u113 Z2613 113)⟩,Z3677⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3797,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z997,Z5203,Z997,Z997⟩,⟨Z1827,(R (R Z5783 u60 60) u124 124),Z1827,Z1827⟩,⟨(R Z2676 u124 124),(R (R Z7176 u24 24) u88 88),(R Z2676 u124 124),(R Z2676 u124 124)⟩⟩,⟨⟨Z293,Z4278,Z293,Z293⟩,⟨(R Z1196 u88 88),(R (R Z5324 u60 60) u124 124),(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨(R u109 Z2122 109),(R (R Z6122 u24 24) u88 88),(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨Z2867,Z7380,Z2867,Z2867⟩⟩,⟨⟨(R (R Z511 u66 66) u76 76),Z4772,(R (R Z511 u66 66) u76 76),(R (R Z511 u66 66) u76 76)⟩,⟨Z1408,Z5480,Z1408,Z1408⟩,⟨(R u109 Z2313 109),(R (R Z6480 u24 24) u88 88),(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z3206,(R (R (R Z7666 u24 24) u88 88) u104 104),Z3206,Z3206⟩⟩,⟨⟨(R Z771 u80 80),Z5060,(R Z771 u80 80),(R Z771 u80 80)⟩,⟨(R u93 Z1533 93),Z5641,(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u113 Z2506 113),(R (R Z6823 u24 24) u88 88),(R u113 Z2506 113),(R u113 Z2506 113)⟩,Z3462⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3857,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨(R Z1036 u88 88),Z5236,(R Z1036 u88 88),(R Z1036 u88 88)⟩,⟨(R Z1869 u104 104),(R (R Z5814 u60 60) u124 124),(R Z1869 u104 104),(R Z1869 u104 104)⟩,⟨Z2749,(R (R Z7229 u24 24) u88 88),Z2749,Z2749⟩⟩,⟨⟨Z334,Z4406,Z334,Z334⟩,⟨Z1323,(R (R Z5370 u60 60) u124 124),Z1323,Z1323⟩,⟨Z2185,Z6240,Z2185,Z2185⟩,⟨Z2946,(R (R Z7509 u24 24) u88 88),Z2946,Z2946⟩⟩,⟨⟨(R Z561 u76 76),(R (R Z4810 u60 60) u124 124),(R Z561 u76 76),(R Z561 u76 76)⟩,⟨Z1440,(R (R Z5518 u60 60) u124 124),Z1440,Z1440⟩,⟨(R u45 Z2331 45),Z6576,(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨Z3260,(R (R Z7684 u24 24) u88 88),Z3260,Z3260⟩⟩,⟨⟨(R u16 (R u12 Z789 12) 16),Z5098,(R u16 (R u12 Z789 12) 16),(R u16 (R u12 Z789 12) 16)⟩,⟨(R u93 Z1580 93),(R (R Z5677 u60 60) u124 124),(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u49 Z2529 49),Z6853,(R u49 Z2529 49),(R u49 Z2529 49)⟩,Z3540⟩⟩,⟨⟨⟨Z164,Z3885,Z164,Z164⟩,⟨Z1112,Z5262,Z1112,Z1112⟩,⟨(R u98 Z1967 98),(R (R Z5870 u60 60) u124 124),(R u98 Z1967 98),(R u98 Z1967 98)⟩,⟨Z2784,Z7259,Z2784,Z2784⟩⟩,⟨⟨Z360,Z4550,Z360,Z360⟩,⟨Z1353,Z5408,Z1353,Z1353⟩,⟨Z2230,Z6374,Z2230,Z2230⟩,⟨(R Z2998 u124 124),(R (R Z7573 u24 24) u88 88),(R Z2998 u124 124),(R Z2998 u124 124)⟩⟩,⟨⟨(R u16 (R u12 Z578 12) 16),Z4844,(R u16 (R u12 Z578 12) 16),(R u16 (R u12 Z578 12) 16)⟩,⟨(R u29 Z1483 29),Z5567,(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨(R u109 Z2365 109),(R (R Z6719 u24 24) u88 88),(R u109 Z2365 109),(R u109 Z2365 109)⟩,⟨Z3294,Z7726,Z3294,Z3294⟩⟩,⟨⟨Z906,Z5139,Z906,Z906⟩,⟨(R Z1655 u80 80),Z5719,(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨(R u49 Z2579 49),(R (R Z6959 u24 24) u88 88),(R u49 Z2579 49),(R u49 Z2579 49)⟩,Z3615⟩⟩,⟨⟨⟨Z244,Z4174,Z244,Z244⟩,⟨Z1146,Z5299,Z1146,Z1146⟩,⟨Z2041,(R Z6000 u104 104),Z2041,Z2041⟩,⟨(R u103 Z2832 103),(R (R Z7334 u24 24) u88 88),(R u103 Z2832 103),(R u103 Z2832 103)⟩⟩,⟨⟨(R u65 Z446 65),(R (R Z4726 u60 60) u124 124),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1385,Z5439,Z1385,Z1385⟩,⟨(R u12 Z2260 12),Z6436,(R u12 Z2260 12),(R u12 Z2260 12)⟩,⟨(R u109 (R u93 Z3141 93) 109),(R (R Z7638 u24 24) u88 88),(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩,⟨⟨Z671,Z4874,Z671,Z671⟩,⟨(R u93 Z1499 93),Z5604,(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨Z2435,(R (R Z6767 u24 24) u88 88),Z2435,Z2435⟩,⟨Z3333,(R Z7808 u104 104),Z3333,Z3333⟩⟩,⟨⟨Z968,(R (R Z5175 u60 60) u124 124),Z968,Z968⟩,⟨(R Z1788 u39 39),Z5745,(R Z1788 u39 39),(R Z1788 u39 39)⟩,⟨(R u113 Z2617 113),Z7088,(R u113 Z2617 113),(R u113 Z2617 113)⟩,Z3710⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z3823,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1004,Z5209,Z1004,Z1004⟩,⟨Z1837,Z5788,Z1837,Z1837⟩,⟨(R Z2680 u124 124),Z7181,(R Z2680 u124 124),(R Z2680 u124 124)⟩⟩,⟨⟨(R Z298 u66 66),Z4306,(R Z298 u66 66),(R Z298 u66 66)⟩,⟨Z1254,Z5340,Z1254,Z1254⟩,⟨Z2152,Z6180,Z2152,Z2152⟩,⟨(R (R Z2889 u88 88) u104 104),Z7392,(R (R Z2889 u88 88) u104 104),(R (R Z2889 u88 88) u104 104)⟩⟩,⟨⟨(R u12 Z519 12),Z4780,(R u12 Z519 12),(R u12 Z519 12)⟩,⟨Z1412,Z5497,Z1412,Z1412⟩,⟨(R u109 Z2317 109),(R (R Z6488 u24 24) u88 88),(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨Z3211,(R (R Z7671 u24 24) u88 88),Z3211,Z3211⟩⟩,⟨⟨Z776,Z5067,Z776,Z776⟩,⟨Z1552,(R (R Z5647 u60 60) u124 124),Z1552,Z1552⟩,⟨(R u113 Z2511 113),(R (R Z6827 u24 24) u88 88),(R u113 Z2511 113),(R u113 Z2511 113)⟩,Z3495⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3873,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R Z1040 u88 88),Z5243,(R Z1040 u88 88),(R Z1040 u88 88)⟩,⟨(R u109 Z1906 109),(R (R Z5844 u60 60) u124 124),(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨Z2762,(R (R Z7233 u24 24) u88 88),Z2762,Z2762⟩⟩,⟨⟨(R u103 Z341 103),Z4426,(R u103 Z341 103),(R u103 Z341 103)⟩,⟨Z1333,Z5377,Z1333,Z1333⟩,⟨Z2199,Z6252,Z2199,Z2199⟩,⟨(R Z2970 u60 60),Z7515,(R Z2970 u60 60),(R Z2970 u60 60)⟩⟩,⟨⟨(R u16 (R u12 Z566 12) 16),Z4821,(R u16 (R u12 Z566 12) 16),(R u16 (R u12 Z566 12) 16)⟩,⟨(R Z1460 u76 76),Z5528,(R Z1460 u76 76),(R Z1460 u76 76)⟩,⟨(R u45 Z2337 45),Z6596,(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨Z3266,Z7703,Z3266,Z3266⟩⟩,⟨⟨(R u16 Z793 16),(R (R Z5112 u60 60) u124 124),(R u16 Z793 16),(R u16 Z793 16)⟩,⟨(R u93 Z1590 93),(R (R Z5695 u60 60) u124 124),(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u113 (R u98 Z2551 98) 113),(R Z6859 u104 104),(R u113 (R u98 Z2551 98) 113),(R u113 (R u98 Z2551 98) 113)⟩,Z3568⟩⟩,⟨⟨⟨Z186,Z4006,Z186,Z186⟩,⟨(R Z1119 u24 24),Z5266,(R Z1119 u24 24),(R Z1119 u24 24)⟩,⟨(R u103 Z2015 103),Z5962,(R u103 Z2015 103),(R u103 Z2015 103)⟩,⟨Z2796,(R Z7267 u104 104),Z2796,Z2796⟩⟩,⟨⟨(R u16 Z368 16),(R (R Z4610 u60 60) u124 124),(R u16 Z368 16),(R u16 Z368 16)⟩,⟨Z1357,(R (R Z5412 u60 60) u124 124),Z1357,Z1357⟩,⟨Z2238,(R (R Z6402 u24 24) u88 88),Z2238,Z2238⟩,⟨(R Z3023 u60 60),(R (R Z7577 u24 24) u88 88),(R Z3023 u60 60),(R Z3023 u60 60)⟩⟩,⟨⟨(R u16 (R u12 Z582 12) 16),Z4852,(R u16 (R u12 Z582 12) 16),(R u16 (R u12 Z582 12) 16)⟩,⟨(R u93 Z1487 93),Z5577,(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u45 Z2395 45),(R (R Z6736 u24 24) u88 88),(R u45 Z2395 45),(R u45 Z2395 45)⟩,⟨Z3304,(R Z7771 u104 104),Z3304,Z3304⟩⟩,⟨⟨Z924,Z5144,Z924,Z924⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5723,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u49 Z2589 49),(R (R Z6977 u24 24) u88 88),(R u49 Z2589 49),(R u49 Z2589 49)⟩,Z3620⟩⟩,⟨⟨⟨Z262,Z4190,Z262,Z262⟩,⟨(R Z1170 u24 24),(R (R Z5304 u60 60) u124 124),(R Z1170 u24 24),(R Z1170 u24 24)⟩,⟨Z2045,Z6012,Z2045,Z2045⟩,⟨Z2841,(R (R Z7338 u24 24) u88 88),Z2841,Z2841⟩⟩,⟨⟨Z459,Z4755,Z459,Z459⟩,⟨Z1390,Z5452,Z1390,Z1390⟩,⟨Z2273,(R (R Z6458 u24 24) u88 88),Z2273,Z2273⟩,⟨Z3158,(R (R Z7642 u24 24) u88 88),Z3158,Z3158⟩⟩,⟨⟨Z715,Z4889,Z715,Z715⟩,⟨(R u29 Z1505 29),(R (R Z5614 u60 60) u124 124),(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u16 Z2455 16),Z6774,(R u16 Z2455 16),(R u16 Z2455 16)⟩,⟨Z3351,Z7832,Z3351,Z3351⟩⟩,⟨⟨Z972,(R (R Z5184 u60 60) u124 124),Z972,Z972⟩,⟨(R u103 Z1797 103),Z5749,(R u103 Z1797 103),(R u103 Z1797 103)⟩,⟨(R Z2649 u60 60),Z7093,(R Z2649 u60 60),(R Z2649 u60 60)⟩,Z3722⟩⟩⟩,⟨⟨⟨⟨Z88,Z3830,Z88,Z88⟩,⟨Z1018,Z5217,Z1018,Z1018⟩,⟨(R u98 Z1848 98),(R (R Z5804 u60 60) u124 124),(R u98 Z1848 98),(R u98 Z1848 98)⟩,⟨(R u113 Z2713 113),(R (R Z7203 u24 24) u88 88),(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨(R Z323 u39 39),Z4330,(R Z323 u39 39),(R Z323 u39 39)⟩,⟨(R u93 Z1287 93),(R (R Z5349 u60 60) u124 124),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z2166,Z6192,Z2166,Z2166⟩,⟨(R u49 Z2895 49),Z7496,(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨Z551,Z4788,Z551,Z551⟩,⟨(R u12 Z1416 12),Z5502,(R u12 Z1416 12),(R u12 Z1416 12)⟩,⟨(R u109 Z2321 109),(R Z6504 u104 104),(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨Z3234,(R (R Z7675 u24 24) u88 88),Z3234,Z3234⟩⟩,⟨⟨(R u16 Z781 16),Z5071,(R u16 Z781 16),(R u16 Z781 16)⟩,⟨(R u29 Z1556 29),Z5654,(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u113 Z2517 113),Z6833,(R u113 Z2517 113),(R u113 Z2517 113)⟩,Z3505⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3877,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u93 Z1070 93),Z5249,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1924,(R (R Z5861 u60 60) u124 124),Z1924,Z1924⟩,⟨Z2774,Z7239,Z2774,Z2774⟩⟩,⟨⟨(R u103 Z345 103),Z4462,(R u103 Z345 103),(R u103 Z345 103)⟩,⟨Z1341,Z5384,Z1341,Z1341⟩,⟨Z2218,Z6284,Z2218,Z2218⟩,⟨Z2989,Z7549,Z2989,Z2989⟩⟩,⟨⟨(R u16 (R u12 Z570 12) 16),Z4827,(R u16 (R u12 Z570 12) 16),(R u16 (R u12 Z570 12) 16)⟩,⟨(R (R Z1465 u76 76) u124 124),Z5536,(R (R Z1465 u76 76) u124 124),(R (R Z1465 u76 76) u124 124)⟩,⟨(R u109 Z2357 109),(R Z6612 u104 104),(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨Z3273,(R Z7708 u104 104),Z3273,Z3273⟩⟩,⟨⟨(R u16 Z797 16),(R (R Z5124 u60 60) u124 124),(R u16 Z797 16),(R u16 Z797 16)⟩,⟨(R u93 Z1594 93),Z5700,(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R u113 Z2555 113),Z6864,(R u113 Z2555 113),(R u113 Z2555 113)⟩,Z3575⟩⟩,⟨⟨⟨(R (R Z191 u66 66) u76 76),Z4126,(R (R Z191 u66 66) u76 76),(R (R Z191 u66 66) u76 76)⟩,⟨Z1128,Z5278,Z1128,Z1128⟩,⟨(R u103 Z2022 103),Z5978,(R u103 Z2022 103),(R u103 Z2022 103)⟩,⟨Z2818,Z7284,Z2818,Z2818⟩⟩,⟨⟨(R (R Z401 u80 80) u104 104),(R (R Z4682 u60 60) u124 124),(R (R Z401 u80 80) u104 104),(R (R Z401 u80 80) u104 104)⟩,⟨Z1368,Z5417,Z1368,Z1368⟩,⟨Z2242,Z6416,Z2242,Z2242⟩,⟨(R Z3046 u124 124),(R Z7607 u104 104),(R Z3046 u124 124),(R Z3046 u124 124)⟩⟩,⟨⟨(R u12 Z589 12),Z4857,(R u12 Z589 12),(R u12 Z589 12)⟩,⟨(R u93 Z1491 93),(R (R Z5581 u60 60) u124 124),(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u109 Z2411 109),Z6753,(R u109 Z2411 109),(R u109 Z2411 109)⟩,⟨(R Z3311 u124 124),Z7782,(R Z3311 u124 124),(R Z3311 u124 124)⟩⟩,⟨⟨(R Z932 u66 66),(R (R Z5154 u60 60) u124 124),(R Z932 u66 66),(R Z932 u66 66)⟩,⟨(R u98 Z1755 98),(R (R Z5735 u60 60) u124 124),(R u98 Z1755 98),(R u98 Z1755 98)⟩,⟨(R u113 Z2603 113),Z7039,(R u113 Z2603 113),(R u113 Z2603 113)⟩,Z3647⟩⟩,⟨⟨⟨Z276,Z4218,Z276,Z276⟩,⟨Z1186,Z5308,Z1186,Z1186⟩,⟨(R Z2052 u39 39),Z6050,(R Z2052 u39 39),(R Z2052 u39 39)⟩,⟨Z2848,(R (R Z7342 u24 24) u88 88),Z2848,Z2848⟩⟩,⟨⟨Z478,Z4763,Z478,Z478⟩,⟨Z1394,Z5460,Z1394,Z1394⟩,⟨(R (R Z2293 u76 76) u124 124),(R (R Z6466 u24 24) u88 88),(R (R Z2293 u76 76) u124 124),(R (R Z2293 u76 76) u124 124)⟩,⟨Z3181,(R (R Z7657 u24 24) u88 88),Z3181,Z3181⟩⟩,⟨⟨(R Z719 u80 80),Z4896,(R Z719 u80 80),(R Z719 u80 80)⟩,⟨(R u29 Z1509 29),Z5620,(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R Z2482 u104 104),Z6801,(R Z2482 u104 104),(R Z2482 u104 104)⟩,Z3359⟩,⟨⟨Z984,Z5188,Z984,Z984⟩,⟨(R u103 Z1808 103),(R (R Z5758 u60 60) u124 124),(R u103 Z1808 103),(R u103 Z1808 103)⟩,⟨(R Z2653 u60 60),(R (R Z7112 u24 24) u88 88),(R Z2653 u60 60),(R Z2653 u60 60)⟩,Z3758⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z25 65),Z3767,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z991,Z5197,Z991,Z991⟩,⟨Z1824,(R (R Z5780 u60 60) u124 124),Z1824,Z1824⟩,⟨Z2670,(R Z7145 u104 104),Z2670,Z2670⟩⟩,⟨⟨Z287,Z4254,Z287,Z287⟩,⟨Z1193,Z5318,Z1193,Z1193⟩,⟨(R u109 Z2115 109),Z6080,(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨(R Z2862 u24 24),Z7352,(R Z2862 u24 24),(R Z2862 u24 24)⟩⟩,⟨⟨(R (R Z507 u66 66) u76 76),Z4768,(R (R Z507 u66 66) u76 76),(R (R Z507 u66 66) u76 76)⟩,⟨Z1403,Z5475,Z1403,Z1403⟩,⟨(R u45 Z2306 45),(R (R Z6475 u24 24) u88 88),(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨Z3198,(R (R (R Z7663 u24 24) u88 88) u104 104),Z3198,Z3198⟩⟩,⟨⟨(R u16 Z729 16),Z5057,(R u16 Z729 16),(R u16 Z729 16)⟩,⟨(R u93 Z1530 93),(R (R Z5635 u60 60) u124 124),(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨(R (R Z2487 u80 80) u104 104),(R (R Z6818 u24 24) u88 88),(R (R Z2487 u80 80) u104 104),(R (R Z2487 u80 80) u104 104)⟩,Z3456⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3852,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1030,Z5226,Z1030,Z1030⟩,⟨(R u98 Z1859 98),(R (R Z5811 u60 60) u124 124),(R u98 Z1859 98),(R u98 Z1859 98)⟩,⟨Z2734,Z7212,Z2734,Z2734⟩⟩,⟨⟨Z331,Z4378,Z331,Z331⟩,⟨Z1307,(R (R Z5360 u60 60) u124 124),Z1307,Z1307⟩,⟨Z2178,Z6222,Z2178,Z2178⟩,⟨(R u113 Z2934 113),(R (R Z7506 u24 24) u88 88),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨Z558,Z4804,Z558,Z558⟩,⟨(R u12 Z1425 12),Z5508,(R u12 Z1425 12),(R u12 Z1425 12)⟩,⟨(R u109 Z2326 109),Z6528,(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3246,(R (R Z7680 u24 24) u88 88),Z3246,Z3246⟩⟩,⟨⟨(R u16 Z786 16),Z5091,(R u16 Z786 16),(R u16 Z786 16)⟩,⟨(R u29 Z1567 29),(R (R Z5669 u60 60) u124 124),(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u49 Z2524 49),Z6849,(R u49 Z2524 49),(R u49 Z2524 49)⟩,Z3531⟩⟩,⟨⟨⟨(R u12 Z158 12),Z3882,(R u12 Z158 12),(R u12 Z158 12)⟩,⟨Z1091,Z5258,Z1091,Z1091⟩,⟨(R Z1950 u34 34),(R (R Z5867 u60 60) u124 124),(R Z1950 u34 34),(R Z1950 u34 34)⟩,⟨Z2781,Z7246,Z2781,Z2781⟩⟩,⟨⟨(R u16 Z355 16),Z4538,(R u16 Z355 16),(R u16 Z355 16)⟩,⟨Z1348,Z5403,Z1348,Z1348⟩,⟨Z2224,Z6360,Z2224,Z2224⟩,⟨(R Z2995 u124 124),(R (R (R Z7570 u24 24) u88 88) u104 104),(R Z2995 u124 124),(R Z2995 u124 124)⟩⟩,⟨⟨(R u12 Z575 12),(R (R Z4835 u60 60) u124 124),(R u12 Z575 12),(R u12 Z575 12)⟩,⟨(R u29 Z1473 29),Z5552,(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u109 Z2362 109),Z6656,(R u109 Z2362 109),(R u109 Z2362 109)⟩,⟨Z3284,Z7719,Z3284,Z3284⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R (R Z5135 u60 60) u124 124),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1645,(R (R Z5706 u60 60) u124 124),Z1645,Z1645⟩,⟨(R u49 Z2576 49),Z6875,(R u49 Z2576 49),(R u49 Z2576 49)⟩,Z3596⟩⟩,⟨⟨⟨(R u65 Z227 65),Z4150,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R Z1143 u88 88),Z5283,(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨(R (R u103 Z2027 103) u104 104),Z5994,(R (R u103 Z2027 103) u104 104),(R (R u103 Z2027 103) u104 104)⟩,⟨(R u103 Z2823 103),Z7317,(R u103 Z2823 103),(R u103 Z2823 103)⟩⟩,⟨⟨(R u65 Z434 65),(R (R Z4710 u60 60) u124 124),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1381,Z5436,Z1381,Z1381⟩,⟨Z2253,Z6426,Z2253,Z2253⟩,⟨Z3051,(R (R (R Z7635 u24 24) u88 88) u104 104),Z3051,Z3051⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),Z4871,(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u93 Z1496 93),(R (R Z5595 u60 60) u124 124),(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u109 (R u103 Z2422 103) 109),Z6759,(R u109 (R u103 Z2422 103) 109),(R u109 (R u103 Z2422 103) 109)⟩,⟨(R Z3316 u124 124),(R Z7801 u104 104),(R Z3316 u124 124),(R Z3316 u124 124)⟩⟩,⟨⟨Z959,Z5163,Z959,Z959⟩,⟨(R u98 (R (R Z1763 u66 66) u97 97) 98),Z5742,(R u98 (R (R Z1763 u66 66) u97 97) 98),(R u98 (R (R Z1763 u66 66) u97 97) 98)⟩,⟨(R u113 Z2614 113),(R (R Z7083 u24 24) u88 88),(R u113 Z2614 113),(R u113 Z2614 113)⟩,Z3689⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3799,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z998,Z5204,Z998,Z998⟩,⟨Z1828,Z5784,Z1828,Z1828⟩,⟨Z2677,Z7177,Z2677,Z2677⟩⟩,⟨⟨(R Z294 u66 66),Z4294,(R Z294 u66 66),(R Z294 u66 66)⟩,⟨(R Z1197 u88 88),Z5325,(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨(R u109 Z2128 109),(R (R Z6124 u24 24) u88 88),(R u109 Z2128 109),(R u109 Z2128 109)⟩,⟨Z2868,Z7381,Z2868,Z2868⟩⟩,⟨⟨Z512,Z4773,Z512,Z512⟩,⟨Z1409,Z5489,Z1409,Z1409⟩,⟨(R u109 Z2314 109),(R (R Z6482 u24 24) u88 88),(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z3207,(R (R Z7667 u24 24) u88 88),Z3207,Z3207⟩⟩,⟨⟨(R Z772 u80 80),Z5062,(R Z772 u80 80),(R Z772 u80 80)⟩,⟨(R u93 Z1534 93),(R (R Z5644 u60 60) u124 124),(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R u113 Z2507 113),(R (R Z6824 u24 24) u88 88),(R u113 Z2507 113),(R u113 Z2507 113)⟩,Z3488⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3861,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R Z1037 u88 88),Z5238,(R Z1037 u88 88),(R Z1037 u88 88)⟩,⟨Z1871,(R (R Z5815 u60 60) u124 124),Z1871,Z1871⟩,⟨Z2750,(R (R (R Z7230 u24 24) u88 88) u104 104),Z2750,Z2750⟩⟩,⟨⟨(R u103 Z335 103),(R (R Z4410 u60 60) u124 124),(R u103 Z335 103),(R u103 Z335 103)⟩,⟨Z1327,Z5371,Z1327,Z1327⟩,⟨Z2189,Z6244,Z2189,Z2189⟩,⟨Z2953,(R (R Z7510 u24 24) u88 88),Z2953,Z2953⟩⟩,⟨⟨(R Z562 u76 76),Z4811,(R Z562 u76 76),(R Z562 u76 76)⟩,⟨Z1441,Z5521,Z1441,Z1441⟩,⟨(R u45 Z2332 45),Z6578,(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨Z3261,(R (R Z7685 u24 24) u88 88),Z3261,Z3261⟩⟩,⟨⟨(R u16 (R u12 Z790 12) 16),(R (R Z5099 u60 60) u124 124),(R u16 (R u12 Z790 12) 16),(R u16 (R u12 Z790 12) 16)⟩,⟨(R u93 Z1581 93),Z5688,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u49 Z2531 49),(R Z6856 u104 104),(R u49 Z2531 49),(R u49 Z2531 49)⟩,Z3563⟩⟩,⟨⟨⟨Z173,Z3886,Z173,Z173⟩,⟨Z1114,Z5263,Z1114,Z1114⟩,⟨(R u98 Z1968 98),Z5871,(R u98 Z1968 98),(R u98 Z1968 98)⟩,⟨Z2785,Z7260,Z2785,Z2785⟩⟩,⟨⟨(R u16 Z362 16),Z4575,(R u16 Z362 16),(R u16 Z362 16)⟩,⟨Z1354,(R (R Z5409 u60 60) u124 124),Z1354,Z1354⟩,⟨Z2235,Z6378,Z2235,Z2235⟩,⟨Z2999,(R (R Z7574 u24 24) u88 88),Z2999,Z2999⟩⟩,⟨⟨(R u12 Z579 12),(R (R Z4846 u60 60) u124 124),(R u12 Z579 12),(R u12 Z579 12)⟩,⟨(R u93 Z1484 93),(R (R Z5569 u60 60) u124 124),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u45 Z2383 45),Z6722,(R u45 Z2383 45),(R u45 Z2383 45)⟩,⟨Z3298,Z7731,Z3298,Z3298⟩⟩,⟨⟨Z907,Z5141,Z907,Z907⟩,⟨(R (R Z1656 u80 80) u88 88),Z5720,(R (R Z1656 u80 80) u88 88),(R (R Z1656 u80 80) u88 88)⟩,⟨(R u49 Z2586 49),Z6960,(R u49 Z2586 49),(R u49 Z2586 49)⟩,Z3616⟩⟩,⟨⟨⟨Z247,(R (R Z4178 u60 60) u124 124),Z247,Z247⟩,⟨(R Z1147 u88 88),(R (R Z5300 u60 60) u124 124),(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨Z2042,Z6004,Z2042,Z2042⟩,⟨(R u103 Z2833 103),(R (R (R Z7335 u24 24) u88 88) u104 104),(R u103 Z2833 103),(R u103 Z2833 103)⟩⟩,⟨⟨(R u65 Z447 65),Z4751,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1386,(R (R Z5440 u60 60) u124 124),Z1386,Z1386⟩,⟨(R Z2263 u60 60),Z6440,(R Z2263 u60 60),(R Z2263 u60 60)⟩,⟨(R u109 (R u93 Z3147 93) 109),(R (R Z7639 u24 24) u88 88),(R u109 (R u93 Z3147 93) 109),(R u109 (R u93 Z3147 93) 109)⟩⟩,⟨⟨(R u16 Z682 16),Z4884,(R u16 Z682 16),(R u16 Z682 16)⟩,⟨Z1500,(R (R Z5605 u60 60) u124 124),Z1500,Z1500⟩,⟨Z2452,Z6768,Z2452,Z2452⟩,⟨Z3335,(R Z7809 u104 104),Z3335,Z3335⟩⟩,⟨⟨Z969,Z5178,Z969,Z969⟩,⟨Z1789,Z5746,Z1789,Z1789⟩,⟨Z2626,Z7089,Z2626,Z2626⟩,Z3713⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z3826,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1005,Z5211,Z1005,Z1005⟩,⟨Z1838,Z5797,Z1838,Z1838⟩,⟨Z2681,Z7182,Z2681,Z2681⟩⟩,⟨⟨(R Z299 u66 66),Z4310,(R Z299 u66 66),(R Z299 u66 66)⟩,⟨(R u29 Z1255 29),Z5342,(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨(R Z2158 u34 34),Z6184,(R Z2158 u34 34),(R Z2158 u34 34)⟩,⟨(R (R Z2890 u88 88) u104 104),Z7395,(R (R Z2890 u88 88) u104 104),(R (R Z2890 u88 88) u104 104)⟩⟩,⟨⟨(R u12 Z522 12),(R (R Z4781 u60 60) u124 124),(R u12 Z522 12),(R u12 Z522 12)⟩,⟨Z1413,Z5499,Z1413,Z1413⟩,⟨(R u109 Z2318 109),(R (R Z6490 u24 24) u88 88),(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨Z3216,(R (R Z7672 u24 24) u88 88),Z3216,Z3216⟩⟩,⟨⟨(R u16 (R u12 Z778 12) 16),Z5068,(R u16 (R u12 Z778 12) 16),(R u16 (R u12 Z778 12) 16)⟩,⟨Z1553,Z5648,Z1553,Z1553⟩,⟨(R u113 Z2512 113),(R (R Z6828 u24 24) u88 88),(R u113 Z2512 113),(R u113 Z2512 113)⟩,Z3498⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3874,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R Z1041 u88 88),(R (R Z5244 u60 60) u124 124),(R Z1041 u88 88),(R Z1041 u88 88)⟩,⟨(R u109 (R u103 Z1911 103) 109),(R (R Z5847 u60 60) u124 124),(R u109 (R u103 Z1911 103) 109),(R u109 (R u103 Z1911 103) 109)⟩,⟨Z2764,(R (R Z7234 u24 24) u88 88),Z2764,Z2764⟩⟩,⟨⟨(R u103 Z342 103),Z4450,(R u103 Z342 103),(R u103 Z342 103)⟩,⟨Z1335,Z5378,Z1335,Z1335⟩,⟨Z2209,Z6260,Z2209,Z2209⟩,⟨Z2978,Z7516,Z2978,Z2978⟩⟩,⟨⟨(R u12 Z567 12),Z4822,(R u12 Z567 12),(R u12 Z567 12)⟩,⟨(R (R Z1462 u76 76) u124 124),(R (R Z5529 u60 60) u124 124),(R (R Z1462 u76 76) u124 124),(R (R Z1462 u76 76) u124 124)⟩,⟨(R u45 Z2338 45),(R Z6604 u104 104),(R u45 Z2338 45),(R u45 Z2338 45)⟩,⟨Z3267,Z7704,Z3267,Z3267⟩⟩,⟨⟨(R u16 (R u12 Z794 12) 16),Z5115,(R u16 (R u12 Z794 12) 16),(R u16 (R u12 Z794 12) 16)⟩,⟨(R u93 Z1591 93),Z5696,(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u113 Z2552 113),(R Z6860 u104 104),(R u113 Z2552 113),(R u113 Z2552 113)⟩,Z3569⟩⟩,⟨⟨⟨(R (R Z188 u66 66) u76 76),(R (R Z4038 u60 60) u124 124),(R (R Z188 u66 66) u76 76),(R (R Z188 u66 66) u76 76)⟩,⟨Z1120,Z5267,Z1120,Z1120⟩,⟨(R u103 Z2016 103),Z5966,(R u103 Z2016 103),(R u103 Z2016 103)⟩,⟨Z2815,Z7273,Z2815,Z2815⟩⟩,⟨⟨(R u16 Z371 16),Z4614,(R u16 Z371 16),(R u16 Z371 16)⟩,⟨Z1358,Z5413,Z1358,Z1358⟩,⟨Z2239,(R (R Z6404 u24 24) u88 88),Z2239,Z2239⟩,⟨Z3037,Z7583,Z3037,Z3037⟩⟩,⟨⟨(R u16 (R u12 Z583 12) 16),Z4854,(R u16 (R u12 Z583 12) 16),(R u16 (R u12 Z583 12) 16)⟩,⟨(R u93 Z1488 93),(R (R Z5578 u60 60) u124 124),(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u45 Z2398 45),Z6743,(R u45 Z2398 45),(R u45 Z2398 45)⟩,⟨Z3305,(R Z7773 u104 104),Z3305,Z3305⟩⟩,⟨⟨Z927,(R (R Z5145 u60 60) u124 124),Z927,Z927⟩,⟨(R u98 Z1749 98),Z5724,(R u98 Z1749 98),(R u98 Z1749 98)⟩,⟨(R u49 Z2590 49),(R (R Z6979 u24 24) u88 88),(R u49 Z2590 49),(R u49 Z2590 49)⟩,Z3642⟩⟩,⟨⟨⟨Z263,Z4202,Z263,Z263⟩,⟨(R Z1171 u24 24),Z5305,(R Z1171 u24 24),(R Z1171 u24 24)⟩,⟨Z2046,Z6020,Z2046,Z2046⟩,⟨Z2843,(R (R Z7339 u24 24) u88 88),Z2843,Z2843⟩⟩,⟨⟨(R u12 Z471 12),Z4758,(R u12 Z471 12),(R u12 Z471 12)⟩,⟨Z1391,Z5455,Z1391,Z1391⟩,⟨Z2279,(R (R Z6460 u24 24) u88 88),Z2279,Z2279⟩,⟨Z3169,(R (R (R Z7652 u24 24) u88 88) u104 104),Z3169,Z3169⟩⟩,⟨⟨Z716,(R (R Z4891 u60 60) u124 124),Z716,Z716⟩,⟨(R u29 Z1506 29),Z5616,(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨Z2456,Z6776,Z2456,Z2456⟩,⟨Z3352,Z7833,Z3352,Z3352⟩⟩,⟨⟨Z979,Z5185,Z979,Z979⟩,⟨(R u103 Z1798 103),(R (R Z5750 u60 60) u124 124),(R u103 Z1798 103),(R u103 Z1798 103)⟩,⟨(R Z2650 u60 60),(R (R Z7107 u24 24) u88 88),(R Z2650 u60 60),(R Z2650 u60 60)⟩,Z3729⟩⟩⟩,⟨⟨⟨⟨(R u1 Z89 1),Z3831,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1019,Z5218,Z1019,Z1019⟩,⟨Z1852,Z5807,Z1852,Z1852⟩,⟨(R u113 Z2714 113),Z7204,(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨(R Z325 u39 39),Z4334,(R Z325 u39 39),(R Z325 u39 39)⟩,⟨(R u93 Z1292 93),Z5351,(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨(R u98 Z2171 98),Z6200,(R u98 Z2171 98),(R u98 Z2171 98)⟩,⟨(R u113 Z2921 113),(R (R Z7501 u24 24) u88 88),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨Z554,Z4792,Z554,Z554⟩,⟨Z1418,(R (R Z5503 u60 60) u124 124),Z1418,Z1418⟩,⟨(R u109 Z2322 109),Z6508,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3235,(R (R Z7676 u24 24) u88 88),Z3235,Z3235⟩⟩,⟨⟨(R u16 (R u12 Z782 12) 16),Z5077,(R u16 (R u12 Z782 12) 16),(R u16 (R u12 Z782 12) 16)⟩,⟨(R u29 Z1557 29),Z5658,(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R u113 Z2519 113),Z6834,(R u113 Z2519 113),(R u113 Z2519 113)⟩,Z3506⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3878,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R u93 Z1076 93),Z5251,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1940,(R (R Z5863 u60 60) u124 124),Z1940,Z1940⟩,⟨Z2775,(R Z7240 u104 104),Z2775,Z2775⟩⟩,⟨⟨(R u103 Z346 103),Z4470,(R u103 Z346 103),(R u103 Z346 103)⟩,⟨Z1343,Z5385,Z1343,Z1343⟩,⟨Z2219,Z6288,Z2219,Z2219⟩,⟨Z2990,Z7552,Z2990,Z2990⟩⟩,⟨⟨(R u16 (R u12 Z571 12) 16),Z4829,(R u16 (R u12 Z571 12) 16),(R u16 (R u12 Z571 12) 16)⟩,⟨(R u29 Z1468 29),Z5537,(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u109 Z2358 109),(R Z6624 u104 104),(R u109 Z2358 109),(R u109 Z2358 109)⟩,⟨Z3274,(R Z7709 u104 104),Z3274,Z3274⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z5127,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u93 Z1595 93),Z5701,(R u93 Z1595 93),(R u93 Z1595 93)⟩,⟨(R u113 (R u98 Z2556 98) 113),Z6866,(R u113 (R u98 Z2556 98) 113),(R u113 (R u98 Z2556 98) 113)⟩,Z3589⟩⟩,⟨⟨⟨(R (R Z193 u66 66) u76 76),Z4130,(R (R Z193 u66 66) u76 76),(R (R Z193 u66 66) u76 76)⟩,⟨Z1131,Z5279,Z1131,Z1131⟩,⟨(R u103 Z2023 103),Z5980,(R u103 Z2023 103),(R u103 Z2023 103)⟩,⟨(R u103 Z2819 103),Z7287,(R u103 Z2819 103),(R u103 Z2819 103)⟩⟩,⟨⟨(R (R Z402 u88 88) u104 104),Z4694,(R (R Z402 u88 88) u104 104),(R (R Z402 u88 88) u104 104)⟩,⟨Z1369,Z5424,Z1369,Z1369⟩,⟨Z2243,(R Z6418 u104 104),Z2243,Z2243⟩,⟨(R Z3047 u124 124),(R Z7609 u104 104),(R Z3047 u124 124),(R Z3047 u124 124)⟩⟩,⟨⟨Z618,Z4863,Z618,Z618⟩,⟨(R u93 Z1492 93),(R (R Z5585 u60 60) u124 124),(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u109 Z2412 109),Z6755,(R u109 Z2412 109),(R u109 Z2412 109)⟩,⟨(R Z3312 u124 124),Z7784,(R Z3312 u124 124),(R Z3312 u124 124)⟩⟩,⟨⟨(R Z933 u66 66),Z5158,(R Z933 u66 66),(R Z933 u66 66)⟩,⟨(R u98 (R Z1759 u97 97) 98),Z5737,(R u98 (R Z1759 u97 97) 98),(R u98 (R Z1759 u97 97) 98)⟩,⟨(R u113 Z2604 113),(R (R Z7041 u24 24) u88 88),(R u113 Z2604 113),(R u113 Z2604 113)⟩,Z3649⟩⟩,⟨⟨⟨Z277,Z4234,Z277,Z277⟩,⟨Z1187,Z5309,Z1187,Z1187⟩,⟨(R Z2053 u39 39),Z6052,(R Z2053 u39 39),(R Z2053 u39 39)⟩,⟨Z2851,(R Z7345 u104 104),Z2851,Z2851⟩⟩,⟨⟨Z491,Z4764,Z491,Z491⟩,⟨Z1395,(R (R Z5461 u60 60) u124 124),Z1395,Z1395⟩,⟨(R (R Z2294 u76 76) u124 124),(R (R Z6468 u24 24) u88 88),(R (R Z2294 u76 76) u124 124),(R (R Z2294 u76 76) u124 124)⟩,⟨Z3182,(R (R Z7658 u24 24) u88 88),Z3182,Z3182⟩⟩,⟨⟨(R Z720 u80 80),(R (R Z4898 u60 60) u124 124),(R Z720 u80 80),(R Z720 u80 80)⟩,⟨(R u29 Z1510 29),Z5621,(R u29 Z1510 29),(R u29 Z1510 29)⟩,⟨(R (R Z2483 u80 80) u104 104),Z6803,(R (R Z2483 u80 80) u104 104),(R (R Z2483 u80 80) u104 104)⟩,Z3385⟩,⟨⟨Z985,Z5189,Z985,Z985⟩,⟨(R u103 Z1809 103),Z5759,(R u103 Z1809 103),(R u103 Z1809 103)⟩,⟨(R Z2654 u60 60),(R (R Z7114 u24 24) u88 88),(R Z2654 u60 60),(R Z2654 u60 60)⟩,Z3759⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p30306 ok30306)
