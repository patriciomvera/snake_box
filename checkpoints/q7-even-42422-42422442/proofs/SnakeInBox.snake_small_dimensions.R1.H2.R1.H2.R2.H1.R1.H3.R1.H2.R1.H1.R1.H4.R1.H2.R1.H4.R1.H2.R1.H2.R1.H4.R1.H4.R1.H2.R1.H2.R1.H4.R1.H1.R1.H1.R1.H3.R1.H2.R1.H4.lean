import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H1_R1_H3_R1_H2_R1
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
private def s22231 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 13087522846) (lf 57349) (lf 57349)) (node (lf 11068532865973856010252) (lf 123157382692916) (lf 11068532865973856010252) (lf 11068532865973856010252)) (node (lf 118211661586583) (lf 1153022669206519822) (lf 118211661586583) (lf 118211661586583)) (lf 16443662549)) (node (node (lf 40133315338247) (lf 963877533915988008) (lf 40133315338247) (lf 40133315338247)) (node (lf 12416622761) (lf 7822194198753371848744) (lf 12416622761) (lf 12416622761)) (node (lf 17114603743) (lf 127556503011396) (lf 17114603743) (lf 17114603743)) (lf 14020088513050675216444)) (node (node (lf 1543675923) (lf 1135019269370642508) (lf 1543675923) (lf 1543675923)) (node (lf 14430036103) (lf 9298122879135705120814) (lf 14430036103) (lf 14430036103)) (lf 7047274535) (lf 3260709)) (node (node (lf 24741763391493) (lf 7896107262643771342864) (lf 24741763391493) (lf 24741763391493)) (node (lf 1958111) (lf 76974940848136) (lf 1958111) (lf 1958111)) (lf 139104396091597) (lf 3473761))) (node (node (node (lf 1204363) (lf 12885450816) (lf 1204363) (lf 1204363)) (node (lf 11745419407) (lf 117660629778496) (lf 11745419407) (lf 11745419407)) (node (lf 123709622509781) (lf 1153040261929697302) (lf 123709622509781) (lf 123709622509781)) (lf 69826975260727)) (node (node (lf 13624254603) (lf 878300895061114926) (lf 13624254603) (lf 13624254603)) (node (lf 1581231) (lf 8265042157312772997160) (lf 1581231) (lf 1581231)) (node (lf 2105569) (lf 130857453863016) (lf 2105569) (lf 2105569)) (lf 17249067261)) (node (node (lf 14295408773) (lf 1080981571400237142) (lf 14295408773) (lf 14295408773)) (node (lf 119310502125765) (lf 9371909858729212428340) (lf 119310502125765) (lf 119310502125765)) (lf 9076870068535266164902) (lf 3359031)) (node (node (lf 30239724216359) (lf 109961766567966) (lf 30239724216359) (lf 30239724216359)) (node (lf 13758963857) (lf 135249057988616) (lf 13758963857) (lf 13758963857)) (lf 69826572574823) (lf 3285391))) (node (node (node (lf 10000343173) (lf 15033720928) (lf 10000343173) (lf 10000343173)) (node (lf 101167217803412) (lf 138552156323916) (lf 101167217803412) (lf 101167217803412)) (node (lf 1827037) (lf 1153051257985663012) (lf 1827037) (lf 1827037)) (lf 16577896681)) (node (node (lf 112711552835717) (lf 1144013272338382900) (lf 112711552835717) (lf 112711552835717)) (node (lf 2105537) (lf 9297969755648862617644) (lf 2105537) (lf 2105537)) (node (lf 1990891) (lf 1153055657374416952) (lf 1990891) (lf 1990891)) (lf 3227907)) (node (node (lf 253979) (lf 94567664025616) (lf 253979) (lf 253979)) (node (lf 12175328511995280900106) (lf 9298113886230101524552) (lf 12175328511995280900106) (lf 12175328511995280900106)) (lf 15638012073) (lf 3195205)) (node (node (lf 31338833174565) (lf 131952670539816) (lf 31338833174565) (lf 31338833174565)) (node (lf 48933972254741) (lf 9002983960264349253640) (lf 48933972254741) (lf 48933972254741)) (lf 9372026984762366017710) (lf 3391869))) (node (node (node (lf 4764852231) (lf 918821190502998046) (lf 4764852231) (lf 4764852231)) (node (lf 101717107859607) (lf 139654889193596) (lf 101717107859607) (lf 101717107859607)) (node (lf 1843421) (lf 1153030367398641702) (lf 1843421) (lf 1843421)) (lf 17248886969)) (node (node (lf 11745222795) (lf 918844288233209928) (lf 11745222795) (lf 11745222795)) (node (lf 97926681115941660810297348) (lf 9372026947921477763116) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 6778560549) (lf 1153055658313941062) (lf 6778560549) (lf 6778560549)) (lf 3408145)) (node (node (lf 1581215) (lf 7822131135164449013776) (lf 1581215) (lf 1581215)) (node (lf 130305886871749) (lf 9298239993616737894484) (lf 130305886871749) (lf 130305886871749)) (lf 62129722662989) (lf 3391829)) (node (node (lf 828755251310133384) (lf 100067235512366) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 9003002018649834291348) (lf 1153022669072302092) (lf 9003002018649834291348) (lf 9003002018649834291348)) (lf 7986913395) (lf 878296495001272336)))) (node (node (node (node (lf 286739) (lf 11543273516) (lf 286739) (lf 286739)) (node (lf 15839109260) (lf 105565330604086) (lf 15839109260) (lf 15839109260)) (node (lf 8191327264458147414166) (lf 1153022669609173012) (lf 8191327264458147414166) (lf 8191327264458147414166)) (lf 16980549861)) (node (node (lf 110512261111943) (lf 1144021519011135528) (lf 110512261111943) (lf 110512261111943)) (node (lf 499755) (lf 7379481348182792060968) (lf 499755) (lf 499755)) (node (lf 2089183) (lf 118760544075846) (lf 2089183) (lf 2089183)) (lf 1153060609204256988)) (node (node (lf 10134659219) (lf 963886874261880899) (lf 10134659219) (lf 10134659219)) (node (lf 1646665) (lf 7379517383576880857140) (lf 1646665) (lf 1646665)) (lf 7986798663) (lf 3162411)) (node (node (lf 88255274414891845003001860) (lf 9298077826646756917264) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 1071978770662473870) (lf 90169080578056) (lf 1071978770662473870) (lf 1071978770662473870)) (lf 139104127590573) (lf 3162467))) (node (node (node (lf 1597587) (lf 13423370312) (lf 1597587) (lf 1597587)) (node (lf 31339638579237) (lf 139650862661696) (lf 31339638579237) (lf 31339638579237)) (node (lf 14564384969) (lf 108862657576996) (lf 14564384969) (lf 14564384969)) (lf 13798732086116386390070)) (node (node (lf 42332338626565) (lf 954870335063883822) (lf 42332338626565) (lf 42332338626565)) (node (lf 1499295) (lf 8265060171711282511912) (lf 1499295) (lf 1499295)) (node (lf 942183) (lf 17181802604) (lf 942183) (lf 942183)) (lf 17249067233)) (node (node (lf 30238650327059) (lf 1080987066810892384) (lf 30238650327059) (lf 30238650327059)) (node (lf 128106595147913) (lf 9298023804341949300790) (lf 128106595147913) (lf 128106595147913)) (lf 108807456308923179341512744) (lf 3359035)) (node (node (lf 96218610196615) (lf 123155906297886) (lf 96218610196615) (lf 96218610196615)) (node (lf 16175079625) (lf 1153022668803866632) (lf 16175079625) (lf 16175079625)) (lf 140203907735787) (lf 3482023))) (node (node (node (lf 11074117765) (lf 16107462768) (lf 11074117765) (lf 11074117765)) (node (lf 1098979476296204436) (lf 131955623329876) (lf 1098979476296204436) (lf 1098979476296204436)) (node (lf 1827019) (lf 107763280150566) (lf 1827019) (lf 1827019)) (lf 17249001689)) (node (node (lf 17043571204107) (lf 1144014371850010678) (lf 17043571204107) (lf 17043571204107)) (node (lf 614467) (lf 8265042159511796252716) (lf 614467) (lf 614467)) (node (lf 1990819) (lf 9002902928456405270596) (lf 1990819) (lf 1990819)) (lf 3326211)) (node (node (lf 1810573) (lf 105562780467216) (lf 1810573) (lf 1810573)) (node (lf 1925323) (lf 8265096220299510841420) (lf 1925323) (lf 1925323)) (lf 7315742795) (lf 3211591)) (node (node (lf 57728185999399) (lf 98967589650476) (lf 57728185999399) (lf 57728185999399)) (node (lf 102762974726248130400632852) (lf 1153051256106614792) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (lf 202317723713644) (lf 3539325))) (node (node (node (lf 9597689991) (lf 963877533244899358) (lf 9597689991) (lf 9597689991)) (node (lf 1107986675685179542) (lf 7084324430306089467934) (lf 1107986675685179542) (lf 1107986675685179542)) (node (lf 16980353229) (lf 1153055656166457382) (lf 16980353229) (lf 16980353229)) (lf 1153056760913526968)) (node (node (lf 6420178585566483398790) (lf 1135017070347386952) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 7822338331541218279556) (lf 7084369475098456277038) (lf 7822338331541218279556) (lf 7822338331541218279556)) (lf 15638241445) (lf 3277077)) (node (node (lf 1843393) (lf 7084306408210998558736) (lf 1843393) (lf 1843393)) (node (lf 15906480325) (lf 9298240000213807661152) (lf 15906480325) (lf 15906480325)) (lf 62129722466349) (lf 3424599)) (node (node (lf 1044936279962452104) (lf 116559910174766) (lf 1044936279962452104) (lf 1044936279962452104)) (node (lf 65426915254295) (lf 90169483231246) (lf 65426915254295) (lf 65426915254295)) (lf 135256306770130) (lf 900827137522073616)))) (node (node (node (node (lf 1138821) (lf 13087653934) (lf 1138821) (lf 1138821)) (node (lf 25841409253391) (lf 117659958689846) (lf 25841409253391) (lf 25841409253391)) (node (lf 9076798001593970114710) (lf 91269531746326) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 16443547829)) (node (node (lf 900812293645844612) (lf 963864889196724268) (lf 900812293645844612) (lf 900812293645844612)) (node (lf 11585104750432842235930) (lf 9297978760649094119464) (lf 11585104750432842235930) (lf 11585104750432842235930)) (node (lf 1585320401457348696) (lf 17181491270) (lf 1585320401457348696) (lf 1585320401457348696)) (lf 139104597410012)) (node (node (lf 1220629) (lf 1080980469741125716) (lf 1220629) (lf 1220629)) (node (lf 57730333745223) (lf 7822320306140008218676) (lf 57730333745223) (lf 57730333745223)) (lf 16577798375) (lf 3391789)) (node (node (lf 125905692598437) (lf 8855446040869469945872) (lf 125905692598437) (lf 125905692598437)) (node (lf 1679505) (lf 101164197019656) (lf 1679505) (lf 1679505)) (lf 9298240007368016167084) (lf 3342691))) (node (node (node (lf 4630585349) (lf 13691805772) (lf 4630585349) (lf 4630585349)) (node (lf 93089501971846011145191444) (lf 123158724870216) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 761931) (lf 17181212708) (lf 761931) (lf 761931)) (lf 17114783975)) (node (node (lf 11610988683) (lf 1144021519413788718) (lf 11610988683) (lf 11610988683)) (node (lf 2089119) (lf 8855446054063609479208) (lf 2089119) (lf 2089119)) (node (lf 1892581) (lf 7305793459875714990136) (lf 1892581) (lf 1892581)) (lf 17249050817)) (node (node (lf 10256632915856606773254) (lf 1144037459110920259) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 128106595131529) (lf 8265042170506912530496) (lf 128106595131529) (lf 128106595131529)) (lf 15638257833) (lf 3375425)) (node (node (lf 127004935774343) (lf 94569274638376) (lf 127004935774343) (lf 127004935774343)) (node (lf 5704933395) (lf 1153029265873731592) (lf 5704933395) (lf 5704933395)) (lf 16175194343) (lf 3211639))) (node (node (node (lf 13221798021) (lf 16912449603) (lf 13221798021) (lf 13221798021)) (node (lf 65424767508519) (lf 131955757547606) (lf 65424767508519) (lf 65424767508519)) (node (lf 6510321749) (lf 129753513033766) (lf 6510321749) (lf 6510321749)) (lf 16577667257)) (node (node (lf 25840603750407) (lf 1008911880586788928) (lf 25840603750407) (lf 25840603750407)) (node (lf 1663171) (lf 9371864818334892130348) (lf 1663171) (lf 1663171)) (node (lf 7852597349) (lf 1153040265016705092) (lf 7852597349) (lf 7852597349)) (lf 3547567)) (node (node (lf 1288046537603203086) (lf 117657408552976) (lf 1288046537603203086) (lf 1288046537603203086)) (node (lf 42336231399437) (lf 9298122895628379537484) (lf 42336231399437) (lf 42336231399437)) (lf 15906726091) (lf 3244363)) (node (node (lf 57727112224777) (lf 112161729380396) (lf 57727112224777) (lf 57727112224777)) (node (lf 134704738771093) (lf 91268860657676) (lf 134704738771093) (lf 134704738771093)) (lf 141303419363565) (lf 3473791))) (node (node (node (lf 10134610055) (lf 1144001175226966046) (lf 10134610055) (lf 10134610055)) (node (lf 35737953542185) (lf 9298113863140357341214) (lf 35737953542185) (lf 35737953542185)) (node (lf 6510338135) (lf 127555697705016) (lf 6510338135) (lf 6510338135)) (lf 1153055660596461752)) (node (node (lf 149534722342924) (lf 954875284275494988) (lf 149534722342924) (lf 149534722342924)) (node (lf 12027736542807803314182) (lf 9298023799943902789678) (lf 12027736542807803314182) (lf 12027736542807803314182)) (lf 16443547845) (lf 3359007)) (node (node (lf 303139) (lf 9297933711458680799248) (lf 303139) (lf 303139)) (node (lf 130305886822541) (lf 972852294557827080) (lf 130305886822541) (lf 130305886822541)) (lf 110016824881924623630630956) (lf 3359067)) (node (node (lf 7181033515) (lf 138550143057966) (lf 7181033515) (lf 7181033515)) (node (lf 103366625961301253300994070) (lf 107761669537806) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (lf 68727329300533) (lf 963849490866397200)))) (node (node (node (node (lf 1138823) (lf 12214362166) (lf 1138823) (lf 1138823)) (node (lf 1360112928808026126) (lf 139650191573046) (lf 1360112928808026126) (lf 1360112928808026126)) (node (lf 53332287348809) (lf 135249997512726) (lf 53332287348809) (lf 53332287348809)) (lf 139104664330421)) (node (node (lf 1006739467) (lf 1080958479508570156) (lf 1006739467) (lf 1006739467)) (node (lf 4094074925) (lf 9298023796645367906344) (lf 4094074925) (lf 4094074925)) (node (lf 193520556802136) (lf 134154915053656) (lf 193520556802136) (lf 193520556802136)) (lf 1720444884832141406)) (node (node (lf 10182981059645083369476) (lf 1144030862041055299) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 48933166948361) (lf 9371846808334429126708) (lf 48933166948361) (lf 48933166948361)) (lf 16040911015) (lf 3359023)) (node (node (lf 8412490009117514285188) (lf 95668115193886) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 1974497) (lf 127552476479496) (lf 1974497) (lf 1974497)) (lf 9298240007367613317292) (lf 3342697))) (node (node (node (lf 2483200005) (lf 14362632278) (lf 2483200005) (lf 2483200005)) (node (lf 101716973625493) (lf 116561923440716) (lf 101716973625493) (lf 101716973625493)) (node (lf 778267) (lf 1153030367264423972) (lf 778267) (lf 778267)) (lf 16577781943)) (node (node (lf 13758505101) (lf 1008913530995081268) (lf 13758505101) (lf 13758505101)) (node (lf 175926223011896) (lf 7379508371979579588652) (lf 175926223011896) (lf 175926223011896)) (node (lf 1925351) (lf 8781623057767711047736) (lf 1925351) (lf 1925351)) (lf 9482770506746634698944)) (node (node (lf 118208171532423) (lf 1144052854756982908) (lf 118208171532423) (lf 118208171532423)) (node (lf 8560262138234951729288) (lf 9371864829330008408128) (lf 8560262138234951729288) (lf 8560262138234951729288)) (lf 15638241449) (lf 3506497)) (node (node (lf 8486285992611741450374) (lf 112161460944936) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 8929188018558074372242) (lf 9002902895471056437256) (lf 8929188018558074372242) (lf 8929188018558074372242)) (lf 17114718443) (lf 3449251))) (node (node (node (lf 2617319431) (lf 17047249022) (lf 2617319431) (lf 2617319431)) (node (lf 65424633159703) (lf 138553498501216) (lf 65424633159703) (lf 65424633159703)) (node (lf 8389369941) (lf 8781478932684030279718) (lf 8389369941) (lf 8389369941)) (lf 16443580633)) (node (node (lf 96216999387271) (lf 1135012667535679552) (lf 96216999387271) (lf 96216999387271)) (node (lf 55531042086981) (lf 8855446056262632734764) (lf 55531042086981) (lf 55531042086981)) (node (lf 7315693637) (lf 8560262136579375169606) (lf 7315693637) (lf 7315693637)) (lf 3326217)) (node (node (lf 10671546511) (lf 139647641436176) (lf 10671546511) (lf 10671546511)) (node (lf 12249124504285601153036) (lf 9372026965513663807564) (lf 12249124504285601153036) (lf 12249124504285601153036)) (lf 62129722712141) (lf 3440973)) (node (node (lf 128104447402149) (lf 131952938975276) (lf 128104447402149) (lf 128104447402149)) (node (lf 8117540287063797563540) (lf 127552744914956) (lf 8117540287063797563540) (lf 8117540287063797563540)) (lf 16175177961) (lf 123156241842243))) (node (node (node (lf 13356032135) (lf 783718705078321192) (lf 13356032135) (lf 13356032135)) (node (lf 12416639157) (lf 9298239963929923944478) (lf 12416639157) (lf 12416639157)) (node (lf 6376054815) (lf 135252279214136) (lf 6376054815) (lf 6376054815)) (lf 68727329366109)) (node (node (lf 9731940489) (lf 1008918479804039244) (lf 9731940489) (lf 9731940489)) (node (lf 15503794375) (lf 9371864819434403758126) (lf 15503794375) (lf 15503794375)) (lf 1892455) (lf 3490079)) (node (node (lf 1351843) (lf 9297942718657935556624) (lf 1351843) (lf 1351843)) (node (lf 1663119) (lf 140750642249755) (lf 1663119) (lf 1663119)) (lf 139104127639725) (lf 3318163)) (node (node (lf 11068316684945203691532) (lf 109963242962996) (lf 11068316684945203691532) (lf 11068316684945203691532)) (node (lf 122610110881991) (lf 129751902421006) (lf 122610110881991) (lf 122610110881991)) (lf 13724936101522781667380) (lf 1144003925214478352))))) (node (node (node (node (node (lf 90119) (lf 11275624488) (lf 90119) (lf 90119)) (node (lf 130303739076749) (lf 131953475846196) (lf 130303739076749) (lf 130303739076749)) (node (lf 135804116164759) (lf 1153029266276384782) (lf 135804116164759) (lf 135804116164759)) (lf 16443662517)) (node (node (lf 40134926016521) (lf 1008898686447255592) (lf 40134926016521) (lf 40134926016521)) (node (lf 12953526441) (lf 7895981175048344272936) (lf 12953526441) (lf 12953526441)) (node (lf 1827031) (lf 129755526299716) (lf 1827031) (lf 1827031)) (lf 14020088513050138345532)) (node (node (lf 3422740499) (lf 1144026466477916236) (lf 3422740499) (lf 3422740499)) (node (lf 15503777927) (lf 8855446057362144362542) (lf 15503777927) (lf 15503777927)) (lf 7986864231) (lf 3309861)) (node (node (lf 29140078338053) (lf 8855337954478412857360) (lf 29140078338053) (lf 29140078338053)) (node (lf 1958031) (lf 78074452492296) (lf 1958031) (lf 1958031)) (lf 139104396091565) (lf 3490145))) (node (node (node (lf 1335435) (lf 13087801408) (lf 1335435) (lf 1335435)) (node (lf 130853629116558) (lf 123158187999296) (lf 130853629116558) (lf 130853629116558)) (node (lf 119311441764553) (lf 91270471270436) (lf 119311441764553) (lf 119311441764553)) (lf 69826975162455)) (node (node (lf 111060205011083) (lf 819750800632234030) (lf 111060205011083) (lf 111060205011083)) (node (lf 1581215) (lf 8855337967672552390696) (lf 1581215) (lf 1581215)) (node (lf 843877) (lf 134155988795496) (lf 843877) (lf 843877)) (lf 141304359002353)) (node (node (lf 14295670933) (lf 1135024766928781398) (lf 14295670933) (lf 14295670933)) (node (lf 14564270279) (lf 8855446060660679245876) (lf 14564270279) (lf 14564270279)) (lf 1908841) (lf 3424567)) (node (node (lf 88859811120682653817520134) (lf 112160789856286) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 16175079629) (lf 17180983304) (lf 16175079629) (lf 16175079629)) (lf 62129856897071) (lf 3375473))) (node (node (node (lf 11074084997) (lf 15033172035) (lf 11074084997) (lf 11074084997)) (node (lf 134152768102564) (lf 139651667968076) (lf 134152768102564) (lf 134152768102564)) (node (lf 1810643) (lf 1153052357497307172) (lf 1810643) (lf 1810643)) (lf 16577896665)) (node (node (lf 13758734477) (lf 1144021519816441908) (lf 13758734477) (lf 13758734477)) (node (lf 1597507) (lf 7084369473998944649260) (lf 1597507) (lf 1597507)) (node (lf 1925315) (lf 7969885260326791331908) (lf 1925315) (lf 1925315)) (lf 3260675)) (node (node (lf 221203) (lf 95667175669776) (lf 221203) (lf 221203)) (node (lf 1679563) (lf 9371909869724328706120) (lf 1679563) (lf 1679563)) (lf 8855486620552901755048) (lf 3260741)) (node (node (lf 22542605918217) (lf 138549740404776) (lf 22542605918217) (lf 22542605918217)) (node (lf 64327403610133) (lf 9076770936559321677832) (lf 64327403610133) (lf 64327403610133)) (lf 1974385) (lf 3416479))) (node (node (node (lf 2617434119) (lf 918841536971112478) (lf 2617434119) (lf 2617434119)) (node (lf 135802102669479) (lf 6420223629252828135454) (lf 135802102669479) (lf 135802102669479)) (node (lf 14832804045) (lf 1153040263003439142) (lf 14832804045) (lf 14832804045)) (lf 17248755897)) (node (node (lf 10671480967) (lf 963880277192015907) (lf 10671480967) (lf 10671480967)) (node (lf 97926681115943859833552900) (lf 9372080991117006307372) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 15906709733) (lf 1153051261475323992) (lf 15906709733) (lf 15906709733)) (lf 3457297)) (node (node (lf 1843359) (lf 8855148803294062952464) (lf 1843359) (lf 1843359)) (node (lf 112713566560397) (lf 9372081013107238862932) (lf 112713566560397) (lf 112713566560397)) (lf 62129722662957) (lf 3424597)) (node (node (lf 1044936279962468516) (lf 105564793733166) (lf 1044936279962468516) (lf 1044936279962468516)) (node (lf 1761367) (lf 81373390077966) (lf 1761367) (lf 1761367)) (lf 16577896691) (lf 878297594512916496)))) (node (node (node (node (lf 548883) (lf 13087637548) (lf 548883) (lf 548883)) (node (lf 129753983254668) (lf 109963377180726) (lf 129753983254668) (lf 129753983254668)) (node (lf 9076798002144061571222) (lf 7969732112650693017622) (lf 9076798002144061571222) (lf 9076798002144061571222)) (lf 16980549845)) (node (node (lf 756683911430455428) (lf 810742501865848876) (lf 756683911430455428) (lf 756683911430455428)) (node (lf 499739) (lf 7084360464600666636328) (lf 499739) (lf 499739)) (node (lf 1826975) (lf 127556637229126) (lf 1826975) (lf 1826975)) (lf 140754468897004)) (node (node (lf 14161191059) (lf 963886881576763476) (lf 14161191059) (lf 14161191059)) (node (lf 48933166964805) (lf 8264961099116549947444) (lf 48933166964805) (lf 48933166964805)) (lf 7986798631) (lf 3309867)) (node (node (lf 88255274414894044026257412) (lf 9371864802941729341456) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 1679561) (lf 1153011673687425032) (lf 1679561) (lf 1679561)) (lf 130307497500845) (lf 3195235))) (node (node (node (lf 7158066364012550996100) (lf 13690830883) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 31339638464533) (lf 112163608428616) (lf 31339638464533) (lf 31339638464533)) (node (lf 14564368585) (lf 127554355527716) (lf 14564368585) (lf 14564368585)) (lf 13798700558169410289718)) (node (node (lf 42334217707533) (lf 1008901984982138926) (lf 42334217707533) (lf 42334217707533)) (node (lf 2089143) (lf 7896161319033439420456) (lf 2089143) (lf 2089143)) (node (lf 843843) (lf 17181818990) (lf 843843) (lf 843843)) (lf 17249067201)) (node (node (lf 47830836371475) (lf 1080987068958376032) (lf 47830836371475) (lf 47830836371475)) (node (lf 15638012101) (lf 8265060179407863906358) (lf 15638012101) (lf 15638012101)) (lf 13282128667113555558440) (lf 3391803)) (node (node (lf 127005338443943) (lf 131951999451166) (lf 127005338443943) (lf 127005338443943)) (node (lf 1080987069563076752) (lf 7305793433487435923464) (lf 1080987069563076752) (lf 1080987069563076752)) (lf 16175194347) (lf 3195253))) (node (node (node (lf 13221601413) (lf 16107044931) (lf 13221601413) (lf 13221601413)) (node (lf 1499191) (lf 138552693194836) (lf 1499191) (lf 1499191)) (node (lf 1728715) (lf 108862791794726) (lf 1728715) (lf 1728715)) (lf 17249001657)) (node (node (lf 17043571204103) (lf 900825483422728227) (lf 17043571204103) (lf 17043571204103)) (node (lf 680003) (lf 8265060173910305767468) (lf 680003) (lf 680003)) (node (lf 8929278100447367282850) (lf 9076689904751377694788) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 3416479)) (node (node (lf 14765162636) (lf 109960827043856) (lf 14765162636) (lf 14765162636)) (node (lf 1663115) (lf 9298113888429124780108) (lf 1663115) (lf 1663115)) (lf 7449960523) (lf 3260743)) (node (node (lf 57727112241161) (lf 100067101294636) (lf 57727112241161) (lf 57727112241161)) (node (lf 102762974726246480931749908) (lf 1153055654153191432) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (lf 202317723713640) (lf 3359103))) (node (node (node (lf 10134560903) (lf 1080950779504255006) (lf 10134560903) (lf 10134560903)) (node (lf 1515577) (lf 7895990176750040891422) (lf 1515577) (lf 1515577)) (node (lf 1810637) (lf 107764488110136) (lf 1810637) (lf 1810637)) (lf 1153056760913395896)) (node (node (lf 1187857) (lf 1144024264971190307) (lf 1187857) (lf 1187857)) (node (lf 8412634141899923931268) (lf 8264961095818015064110) (lf 8412634141899923931268) (lf 8412634141899923931268)) (lf 16443613413) (lf 3277079)) (node (node (lf 15101075601) (lf 8264898028930557345808) (lf 15101075601) (lf 15101075601)) (node (lf 13758931085) (lf 9372026976508780085344) (lf 13758931085) (lf 13758931085)) (lf 68726792429645) (lf 3539287)) (node (node (lf 3154485291) (lf 117659421818926) (lf 3154485291) (lf 3154485291)) (node (lf 65426781003799) (lf 1153011674090078222) (lf 65426781003799) (lf 65426781003799)) (lf 2007157) (lf 918823943845543952)))) (node (node (node (node (lf 1204357) (lf 12080930868) (lf 1204357) (lf 1204357)) (node (lf 61026049810471) (lf 123157516910646) (lf 61026049810471) (lf 61026049810471)) (node (lf 1777753) (lf 101165136543766) (lf 1777753) (lf 1777753)) (lf 16443416757)) (node (node (lf 900812294115631238) (lf 963864884029186092) (lf 900812294115631238) (lf 900812294115631238)) (node (lf 4362575925) (lf 7379562412976084877352) (lf 4362575925) (lf 4362575925)) (node (lf 1585320401457348696) (lf 127557845188696) (lf 1585320401457348696) (lf 1585320401457348696)) (lf 2089087)) (node (node (lf 46732801122323) (lf 1080980471888609364) (lf 46732801122323) (lf 46732801122323)) (node (lf 48933166964745) (lf 7896107282434980642868) (lf 48933166964745) (lf 48933166964745)) (lf 15638257863) (lf 3457325)) (node (node (lf 99517145063557) (lf 9298239956233342550032) (lf 99517145063557) (lf 99517145063557)) (node (lf 1843401) (lf 107761266884616) (lf 1843401) (lf 1843401)) (lf 8855504637150434525356) (lf 3178857))) (node (node (node (lf 1409392645) (lf 14228414548) (lf 1409392645) (lf 1409392645)) (node (lf 93091568025198314593337380) (lf 131954818023496) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 1007709) (lf 1153022670682914852) (lf 1007709) (lf 1007709)) (lf 17114783959)) (node (node (lf 13758472331) (lf 954862087988478004) (lf 13758472331) (lf 13758472331)) (node (lf 1581121) (lf 9298239969427482083368) (lf 1581121) (lf 1581121)) (node (lf 1925349) (lf 1153029269094957112) (lf 1925349) (lf 1925349)) (lf 141304224686273)) (node (node (lf 10256777031044682629126) (lf 1135039060579942512) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 15638143177) (lf 8855337980866691924032) (lf 15638143177) (lf 15638143177)) (lf 16175145189) (lf 3408193)) (node (node (lf 127005338427527) (lf 95668786282536) (lf 127005338427527) (lf 127005338427527)) (node (lf 14430150867) (lf 7969885227341442498568) (lf 14430150867) (lf 14430150867)) (lf 132507192058031) (lf 3252619))) (node (node (node (lf 1105927) (lf 16913031292) (lf 1105927) (lf 1105927)) (node (lf 65424767508503) (lf 138552827412566) (lf 65424767508503) (lf 65424767508503)) (node (lf 6510321741) (lf 134151559610406) (lf 6510321741) (lf 6510321741)) (lf 17248985321)) (node (node (lf 9961448974183116652550) (lf 1008911876090257472) (lf 9961448974183116652550) (lf 9961448974183116652550)) (node (lf 1728707) (lf 8265096202707324796972) (lf 1728707) (lf 1728707)) (node (lf 7047258181) (lf 1153049061109858372) (lf 7047258181) (lf 7047258181)) (lf 3383707)) (node (node (lf 1288081172555055126) (lf 123154966773776) (lf 1288081172555055126) (lf 1288081172555055126)) (node (lf 59928551661581) (lf 9371909871923351961676) (lf 59928551661581) (lf 59928551661581)) (lf 130857723322570) (lf 3293515)) (node (node (lf 57728185999369) (lf 116559775957036) (lf 57728185999369) (lf 57728185999369)) (node (lf 121510330671253) (lf 101164465455116) (lf 121510330671253) (lf 121510330671253)) (lf 16175194349) (lf 3506559))) (node (node (node (lf 11208351879) (lf 1144021518340046878) (lf 11208351879) (lf 11208351879)) (node (lf 1405154423445291048) (lf 8855401012569777553438) (lf 1405154423445291048) (lf 1405154423445291048)) (node (lf 8523620447) (lf 129754720993336) (lf 8523620447) (lf 8523620447)) (lf 1024123)) (node (node (lf 149534722342920) (lf 963882476215304259) (lf 149534722342920) (lf 149534722342920)) (node (lf 98531217821732469624815622) (lf 9371810776238875213870) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (lf 16443547813) (lf 3408159)) (node (node (lf 319523) (lf 9371720687753653223440) (lf 319523) (lf 319523)) (node (lf 8707854107422429315212) (lf 11140382747) (lf 8707854107422429315212) (lf 8707854107422429315212)) (lf 139104396091627) (lf 3391835)) (node (node (lf 90068884478223274941366282) (lf 139649654702126) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 119311441748167) (lf 108861181181966) (lf 119311441748167) (lf 119311441748167)) (lf 68727329169461) (lf 1008895936393117712)))) (node (node (node (node (lf 1204359) (lf 13087719478) (lf 1204359) (lf 1204359)) (node (lf 1360147563759878182) (lf 109964048269376) (lf 1360147563759878182) (lf 1360147563759878182)) (node (lf 53332287332425) (lf 17181098006) (lf 53332287332425) (lf 53332287332425)) (lf 9298262528114529304756)) (node (node (lf 2885804043) (lf 1144008874291871788) (lf 2885804043) (lf 2885804043)) (node (lf 8389107765) (lf 7527172394363048755240) (lf 8389107765) (lf 8389107765)) (node (lf 1843423) (lf 135254426697816) (lf 1843423) (lf 1843423)) (lf 1720444884832075870)) (node (node (lf 12147925139) (lf 1008923975214694486) (lf 12147925139) (lf 12147925139)) (node (lf 57729259970569) (lf 7896125296833490157620) (lf 57729259970569) (lf 57729259970569)) (lf 16577781959) (lf 3457327)) (node (node (lf 8412526037914533249156) (lf 98966650126366) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 1843345) (lf 129751499767816) (lf 1843345) (lf 1843345)) (lf 1957999) (lf 3195245))) (node (node (node (lf 4630683653) (lf 14362001475) (lf 4630683653) (lf 4630683653)) (node (lf 134702591025317) (lf 117661435084876) (lf 134702591025317) (lf 134702591025317)) (node (lf 680011) (lf 9076770951952484466724) (lf 680011) (lf 680011)) (lf 16577650871)) (node (node (lf 112711552868493) (lf 1080962877555081268) (lf 112711552868493) (lf 112711552868493)) (node (lf 21475369020) (lf 7527082324569524437036) (lf 21475369020) (lf 21475369020)) (node (lf 1990887) (lf 1153040264211398712) (lf 1990887) (lf 1990887)) (lf 3162371)) (node (node (lf 819742003734659206) (lf 1144052856904466556) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 1663051) (lf 8855446067257749012544) (lf 1663051) (lf 1663051)) (lf 16175145161) (lf 3522881)) (node (node (lf 8486322021408760414342) (lf 116559507521576) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 1744981) (lf 1153030365385375752) (lf 1744981) (lf 1744981)) (lf 16040943791) (lf 3187075))) (node (node (node (lf 4764803079) (lf 878296495940796446) (lf 4764803079) (lf 4764803079)) (node (lf 11437233557518980268054) (lf 139653010145376) (lf 11437233557518980268054) (lf 11437233557518980268054)) (node (lf 8389369933) (lf 1153022670817132582) (lf 8389369933) (lf 8389369933)) (lf 16443580601)) (node (node (lf 10671497359) (lf 1144019869408149568) (lf 10671497359) (lf 10671497359)) (node (lf 46734412128261) (lf 9298167914032467279916) (lf 46734412128261) (lf 46734412128261)) (node (lf 7315693605) (lf 1153040265150922822) (lf 7315693605) (lf 7315693605)) (lf 3162383)) (node (node (lf 1302679) (lf 6420178585559972954128) (lf 1302679) (lf 1302679)) (node (lf 12249124504285601103884) (lf 9372081008709192351820) (lf 12249124504285601103884) (lf 12249124504285601103884)) (lf 68726792478797) (lf 3457357)) (node (node (lf 101716168335497) (lf 138550008840236) (lf 101716168335497) (lf 101716168335497)) (node (lf 9003002018649834406036) (lf 130851279847436) (lf 9003002018649834406036) (lf 9003002018649834406036)) (lf 17248952557) (lf 10939924496))) (node (node (node (lf 7305658333200028598407) (lf 864783498371137576) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 12416639145) (lf 9372080983420424912926) (lf 12416639145) (lf 12416639145)) (node (lf 8523603999) (lf 17181376568) (lf 8523603999) (lf 8523603999)) (lf 68727329366077)) (node (node (lf 9731940489) (lf 1080976071694614604) (lf 9731940489) (lf 9731940489)) (node (lf 127008023060679) (lf 8265096203806836424750) (lf 127008023060679) (lf 127008023060679)) (lf 7449944167) (lf 3522847)) (node (node (lf 1368227) (lf 7084369458605781860368) (lf 1368227) (lf 1368227)) (node (lf 1827015) (lf 140750642700356) (lf 1827015) (lf 1827015)) (lf 130307900154029) (lf 3375457)) (node (node (lf 11068532865973856059428) (lf 112162266251316) (lf 11068532865973856059428) (lf 11068532865973856059428)) (node (lf 122610110881943) (lf 134149948997646) (lf 122610110881943) (lf 122610110881943)) (lf 13724904574675183108148) (lf 1144021517400522768))))) (node (node (node (node (node (lf 286727) (lf 13087604776) (lf 286727) (lf 286727)) (node (lf 11611177100) (lf 138550545711156) (lf 11611177100) (lf 11611177100)) (node (lf 135804116066455) (lf 1153051256509267982) (lf 135804116066455) (lf 135804116066455)) (lf 139104664576213)) (node (node (lf 79791760605864921497911300) (lf 1135014319756378152) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 864792845495992488) (lf 8264916056523206393896) (lf 864792845495992488) (lf 864792845495992488)) (node (lf 17114587351) (lf 135253084520516) (lf 17114587351) (lf 17114587351)) (lf 114852565098911132447113276)) (node (node (lf 5570224147) (lf 1144026463994478659) (lf 5570224147) (lf 5570224147)) (node (lf 127008023044231) (lf 9298167915131978907694) (lf 127008023044231) (lf 127008023044231)) (lf 7449927751) (lf 3162407)) (node (node (lf 55528894341157) (lf 9371846788543219826704) (lf 55528894341157) (lf 55528894341157)) (node (lf 13624729743) (lf 81372987424776) (lf 13624729743) (lf 13624729743)) (lf 132507057627309) (lf 3514795))) (node (node (node (lf 1597579) (lf 13423108168) (lf 1597579) (lf 1597579)) (node (lf 3691421747) (lf 131954281152576) (lf 3691421747) (lf 3691421747)) (node (lf 14564384981) (lf 1153012775078117412) (lf 14564384981) (lf 14564384981)) (lf 69826975162423)) (node (node (lf 1155085) (lf 900827139535339566) (lf 1155085) (lf 1155085)) (node (lf 2089153) (lf 9298059825442386935848) (lf 2089153) (lf 2089153)) (node (lf 942181) (lf 135255500439656) (lf 942181) (lf 942181)) (lf 141304359002305)) (node (node (lf 954862087049461892) (lf 1144031961552699459) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 15638012103) (lf 9298167918430513791028) (lf 15638012103) (lf 15638012103)) (lf 62129453998121) (lf 3178809)) (node (node (lf 88859811120685952352403462) (lf 116558836432926) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 15101173905) (lf 7231952413996934955016) (lf 15101173905) (lf 15101173905)) (lf 69826572574767) (lf 3408241))) (node (node (node (lf 13221568645) (lf 15033983072) (lf 13221568645) (lf 13221568645)) (node (lf 134152768102548) (lf 117661971955796) (lf 134152768102548) (lf 134152768102548)) (node (lf 1810635) (lf 1153055656032239652) (lf 1810635) (lf 1810635)) (lf 16577896633)) (node (node (lf 7527046280383705464964) (lf 1008906383028650038) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 565315) (lf 8265006130714777223212) (lf 565315) (lf 565315)) (node (lf 1925283) (lf 8560181070686570725444) (lf 1925283) (lf 1925283)) (lf 3293443)) (node (node (lf 1220749) (lf 98965710602256) (lf 1220749) (lf 1220749)) (node (lf 15772262603) (lf 8855446071655795523656) (lf 15772262603) (lf 15772262603)) (lf 1925227) (lf 3293509)) (node (node (lf 57727112241189) (lf 139649252048936) (lf 57727112241189) (lf 57727112241189)) (node (lf 102762974726248130400632900) (lf 1153040260990173192) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (lf 62129856946281) (lf 3473789))) (node (node (node (lf 4764917767) (lf 954870333990141982) (lf 4764917767) (lf 4764917767)) (node (lf 12282290327) (lf 8855193846986918133790) (lf 12282290327) (lf 12282290327)) (node (lf 16980353237) (lf 1153049059096592422) (lf 16980353237) (lf 16980353237)) (lf 15638143161)) (node (node (lf 11745222791) (lf 963880277192015939) (lf 11745222791) (lf 11745222791)) (node (lf 117111747322053) (lf 7084360467899201519662) (lf 117111747322053) (lf 117111747322053)) (node (lf 16443580645) (lf 1153055659521900632) (lf 16443580645) (lf 16443580645)) (lf 3522833)) (node (node (lf 1581201) (lf 9297870661063897497616) (lf 1581201) (lf 1581201)) (node (lf 130305886871693) (lf 8855446079352376918102) (lf 130305886871693) (lf 130305886871693)) (lf 68727060930637) (lf 3539285)) (node (node (lf 1044928033423917192) (lf 109962840309806) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 65426915254343) (lf 6124994650483552600078) (lf 65426915254343) (lf 65426915254343)) (lf 16443662547) (lf 810737552788455440)))) (node (node (node (node (lf 77978150488493595035746308) (lf 11677319203) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 129753983254668) (lf 112162400469046) (lf 129753983254668) (lf 129753983254668)) (node (lf 9076770979996205891734) (lf 9076536757075279380502) (lf 9076770979996205891734) (lf 9076770979996205891734)) (lf 16980549813)) (node (node (lf 900799099506311300) (lf 900827139401121836) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 1007677) (lf 7379508369780556333096) (lf 1007677) (lf 1007677)) (node (lf 1843297) (lf 129755660517446) (lf 1843297) (lf 1843297)) (lf 140754468896988)) (node (node (lf 14161207443) (lf 1008922871206674499) (lf 14161207443) (lf 14161207443)) (node (lf 57729259987013) (lf 9297978767246163886132) (lf 57729259987013) (lf 57729259987013)) (lf 6912794663) (lf 3326251)) (node (node (lf 99517413531813) (lf 7896161305839299887120) (lf 99517413531813) (lf 99517413531813)) (node (lf 1843405) (lf 91268592222216) (lf 1843405) (lf 1843405)) (lf 139104127393965) (lf 3228003))) (node (node (node (lf 1409359877) (lf 13691543628) (lf 1409359877) (lf 1409359877)) (node (lf 64325255864357) (lf 116561655005256) (lf 64325255864357) (lf 64325255864357)) (node (lf 1008925627905638600) (lf 129753378816036) (lf 1008925627905638600) (lf 1008925627905638600)) (lf 16577880279)) (node (node (lf 42334217674757) (lf 1080971124630487086) (lf 42334217674757) (lf 42334217674757)) (node (lf 1433759) (lf 8855392010868080934952) (lf 1433759) (lf 1433759)) (node (lf 942147) (lf 17181868148) (lf 942147) (lf 942147)) (lf 17249050865)) (node (node (lf 30238650327047) (lf 1135030264486920288) (lf 30238650327047) (lf 30238650327047)) (node (lf 13490495625) (lf 8855446061760190873654) (lf 13490495625) (lf 13490495625)) (lf 16175145191) (lf 3506491)) (node (node (lf 100616656707719) (lf 138549069316126) (lf 100616656707719) (lf 100616656707719)) (node (lf 1728595) (lf 7969876220142187741192) (lf 1728595) (lf 1728595)) (lf 132507192090799) (lf 3277173))) (node (node (node (lf 11074183301) (lf 16107724912) (lf 11074183301) (lf 11074183301)) (node (lf 65424767508531) (lf 139652204838996) (lf 65424767508531) (lf 65424767508531)) (node (lf 122060556353738) (lf 118758396592166) (lf 122060556353738) (lf 122060556353738)) (lf 16577798361)) (node (node (lf 25840603766799) (lf 954868685058244672) (lf 25840603766799) (lf 25840603766799)) (node (lf 1614019) (lf 8855355984270085161004) (lf 1614019) (lf 1614019)) (node (lf 1876069) (lf 1153030369411907652) (lf 1876069) (lf 1876069)) (lf 3449251)) (node (node (lf 1302559) (lf 112159850332176) (lf 1302559) (lf 1302559)) (node (lf 15772246155) (lf 9371900864724097204300) (lf 15772246155) (lf 15772246155)) (lf 7449960491) (lf 3293511)) (node (node (lf 31338833158153) (lf 105564659515436) (lf 31338833158153) (lf 31338833158153)) (node (lf 117112149942421) (lf 90169349013516) (lf 117112149942421) (lf 117112149942421)) (lf 202317723697256) (lf 3383707))) (node (node (node (lf 11208302727) (lf 1080971123556745246) (lf 11208302727) (lf 11208302727)) (node (lf 35737953558581) (lf 7527136360068471586846) (lf 35737953558581) (lf 35737953558581)) (node (lf 2072797) (lf 108863999754296) (lf 2072797) (lf 2072797)) (lf 1108019664322756792)) (node (node (lf 9346855575561) (lf 1144024269602144328) (lf 9346855575561) (lf 9346855575561)) (node (lf 8412670170696942895236) (lf 7379562416274619760686) (lf 8412670170696942895236) (lf 8412670170696942895236)) (lf 15906676933) (lf 3293463)) (node (node (lf 123158188507280) (lf 9297915697060171284496) (lf 123158188507280) (lf 123158188507280)) (node (lf 15906480269) (lf 9372081028500401651824) (lf 15906480269) (lf 15906480269)) (lf 68726792429613) (lf 3211609)) (node (node (lf 3020251147) (lf 123156980039726) (lf 3020251147) (lf 3020251147)) (node (lf 65426780905495) (lf 91268994875406) (lf 65426780905495) (lf 65426780905495)) (lf 68727329415253) (lf 918841536031588368)))) (node (node (node (node (lf 1335429) (lf 13087703092) (lf 1335429) (lf 1335429)) (node (lf 61026049810447) (lf 131953610063926) (lf 61026049810447) (lf 61026049810447)) (node (lf 53332287348821) (lf 108861718052886) (lf 53332287348821) (lf 53332287348821)) (lf 139104664461525)) (node (node (lf 900812294115631236) (lf 963877534184423468) (lf 900812294115631236) (lf 900812294115631236)) (node (lf 4362575917) (lf 7822284270745919422504) (lf 4362575917) (lf 4362575917)) (node (lf 193520556818524) (lf 129756868477016) (lf 193520556818524) (lf 193520556818524)) (lf 14093884496544902529118)) (node (node (lf 46732801122309) (lf 1135023667417153620) (lf 46732801122309) (lf 46732801122309)) (node (lf 57729259986953) (lf 8265042163909842763828) (lf 57729259986953) (lf 57729259986953)) (lf 15638257831) (lf 3506477)) (node (node (lf 99517413499013) (lf 9372080975723843518480) (lf 99517413499013) (lf 99517413499013)) (node (lf 1974473) (lf 108860778528776) (lf 1974473) (lf 1974473)) (lf 9298240007368015970476) (lf 3211625))) (node (node (node (lf 2483134469) (lf 14227767363) (lf 2483134469) (lf 2483134469)) (node (lf 93091568025198314593337364) (lf 138551887888456) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 761883) (lf 7305793448880598712356) (lf 761883) (lf 761883)) (lf 17114783927)) (node (node (lf 112711552835723) (lf 963877534721294388) (lf 112711552835723) (lf 112711552835723)) (node (lf 175926223011896) (lf 9297942734051098345516) (lf 175926223011896) (lf 175926223011896)) (node (lf 1876163) (lf 7969885253729721565240) (lf 1876163) (lf 1876163)) (lf 17248952545)) (node (node (lf 10256777044238822162438) (lf 1144046257687216240) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 14564270217) (lf 9298059838636526469184) (lf 14564270217) (lf 14564270217)) (lf 132506789388457) (lf 3440961)) (node (node (lf 6715398561535624495238) (lf 98967321215016) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 16309215443) (lf 8560181037701221892104) (lf 16309215443) (lf 16309215443)) (lf 17114734831) (lf 3309943))) (node (node (node (lf 1006706695) (lf 17046986878) (lf 1006706695) (lf 1006706695)) (node (lf 65424633258023) (lf 139652339056726) (lf 65424633258023) (lf 65424633258023)) (node (lf 8389402717) (lf 135251071254566) (lf 8389402717) (lf 8389402717)) (lf 17248985305)) (node (node (lf 9961448981879698046982) (lf 1080969474624847936) (lf 9961448981879698046982) (lf 9961448981879698046982)) (node (lf 46734412161093) (lf 8265105209906579554348) (lf 46734412161093) (lf 46734412161093)) (node (lf 7047258149) (lf 1153051260133146692) (lf 7047258149) (lf 7047258149)) (lf 3211529)) (node (node (lf 1288081172555055118) (lf 131951059927056) (lf 1288081172555055118) (lf 1288081172555055118)) (node (lf 12249124504285601153092) (lf 8855446073854818779212) (lf 12249124504285601153092) (lf 12249124504285601153092)) (lf 1941613) (lf 3375437)) (node (node (lf 101716168335525) (lf 117659287601196) (lf 101716168335525) (lf 101716168335525)) (node (lf 134704470204565) (lf 107761535320076) (lf 134704470204565) (lf 134704470204565)) (lf 16175194345) (lf 3539327))) (node (node (node (lf 11208417415) (lf 774711505823563816) (lf 11208417415) (lf 11208417415)) (node (lf 1405158271937314856) (lf 9298122870339612098590) (lf 1405158271937314856) (lf 1405158271937314856)) (node (lf 6510338079) (lf 130854232637496) (lf 6510338079) (lf 6510338079)) (lf 1040507)) (node (node (lf 149534722326536) (lf 963882483530252364) (lf 149534722326536) (lf 149534722326536)) (node (lf 12027736550504384708614) (lf 8265060175009817395246) (lf 12027736550504384708614) (lf 12027736550504384708614)) (lf 15369543845) (lf 3440927)) (node (node (lf 352291) (lf 6715398548333900709904) (lf 352291) (lf 352291)) (node (lf 1663175) (lf 891820483057057819) (lf 1663175) (lf 1663175)) (lf 132507057873069) (lf 3490139)) (node (node (lf 1417261) (lf 100067638165556) (lf 1417261) (lf 1417261)) (node (lf 135804250415315) (lf 118756785979406) (lf 135804250415315) (lf 135804250415315)) (lf 64328208916533) (lf 1080971122617221136)))) (node (node (node (node (lf 1335431) (lf 12885426211) (lf 1335431) (lf 1335431)) (node (lf 1360147563759878158) (lf 112163071557696) (lf 1360147563759878158) (lf 1360147563759878158)) (node (lf 1549291054346977364) (lf 1153022669743390742) (lf 1549291054346977364) (lf 1549291054346977364)) (lf 2023543)) (node (node (lf 5033287691) (lf 1144008871808360492) (lf 5033287691) (lf 5033287691)) (node (lf 8389107757) (lf 7822320299542938452008) (lf 8389107757) (lf 8389107757)) (node (lf 1843421) (lf 17181638744) (lf 1843421) (lf 1843421)) (lf 141304358953199)) (node (node (lf 14295408787) (lf 1008923970718318659) (lf 14295408787) (lf 14295408787)) (node (lf 57730333745161) (lf 8265060178308352278580) (lf 57730333745161) (lf 57730333745161)) (lf 16577781927) (lf 3506479)) (node (node (lf 8412526040113556504708) (lf 100066161770526) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 1974417) (lf 130851011411976) (lf 1974417) (lf 1974417)) (lf 69826572574827) (lf 3211631))) (node (node (node (lf 4630814725) (lf 14362894422) (lf 4630814725) (lf 4630814725)) (node (lf 134702591025301) (lf 123158993305676) (lf 134702591025301) (lf 134702591025301)) (node (lf 614427) (lf 1153040262869221412) (lf 614427) (lf 614427)) (lf 140204310323415)) (node (node (lf 11610988677) (lf 1080971125033140276) (lf 11610988677) (lf 11610988677)) (node (lf 21475369016) (lf 7822230229749414133804) (lf 21475369016) (lf 21475369016)) (node (lf 1892547) (lf 1153051259327840312) (lf 1892547) (lf 1892547)) (lf 3187075)) (node (node (lf 963857191810515078) (lf 86871082516496) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 7181279307) (lf 9298167925027583557696) (lf 7181279307) (lf 7181279307)) (lf 16175145129) (lf 3547567)) (node (node (lf 8486322024707295297670) (lf 117659019165736) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 64327135158341) (lf 8560262102494514708488) (lf 64327135158341) (lf 64327135158341)) (lf 17114718439) (lf 3219847))) (node (node (node (lf 1543626759) (lf 864777994370547742) (lf 1543626759) (lf 1543626759)) (node (lf 11437512781245968695334) (lf 138554572243056) (lf 11437512781245968695334) (lf 11437512781245968695334)) (node (lf 15101305045) (lf 7305793449980110340134) (lf 15101305045) (lf 15101305045)) (lf 16443449529)) (node (node (lf 11745239183) (lf 1144019866924638272) (lf 11745239183) (lf 11745239183)) (node (lf 97926090784102505085681668) (lf 9371954890327439704108) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 7852564549) (lf 1153049061244076102) (lf 7852564549) (lf 7852564549)) (lf 3244303)) (node (node (lf 1302671) (lf 6641539514444890226704) (lf 1302671) (lf 1302671)) (node (lf 13758980293) (lf 9371909876321398472788) (lf 13758980293) (lf 13758980293)) (lf 68726792478765) (lf 3490125)) (node (node (lf 128104447402121) (lf 139649520484396) (lf 128104447402121) (lf 128104447402121)) (node (lf 9002984002601856041108) (lf 134149814779916) (lf 9002984002601856041108) (lf 9002984002601856041108)) (lf 17248952553) (lf 13087408144))) (node (node (node (lf 1122313) (lf 918826693899681832) (lf 1122313) (lf 1122313)) (node (lf 106115288703145) (lf 7084324435803647606824) (lf 106115288703145) (lf 106115288703145)) (node (lf 15101321431) (lf 108864805060676) (lf 15101321431) (lf 15101321431)) (lf 14020088513050675347548)) (node (node (lf 1187981) (lf 1080976073842098252) (lf 1187981) (lf 1187981)) (node (lf 118210990497927) (lf 9298113871936450363438) (lf 118210990497927) (lf 118210990497927)) (lf 7986815079) (lf 3178789)) (node (node (lf 1351717) (lf 7527136352371890192400) (lf 1351717) (lf 1351717)) (node (lf 1958087) (lf 140750776483867) (lf 1958087) (lf 1958087)) (lf 139104396091621) (lf 3408225)) (node (node (lf 11068532857727317475340) (lf 116560312827956) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 119311441649815) (lf 135249460641806) (lf 119311441649815) (lf 119311441649815)) (lf 13724936101521842143284) (lf 10940039198))))) (node (node (node (node (node (lf 548871) (lf 11544059948) (lf 548871) (lf 548871)) (node (lf 15839109284) (lf 139650057355316) (lf 15839109284) (lf 15839109284)) (node (lf 9076798002144061571270) (lf 17181081620) (lf 9076798002144061571270) (lf 9076798002144061571270)) (lf 139104664576181)) (node (node (lf 9740205152082650513412) (lf 1144006675268616232) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 499763) (lf 7084333443002902364200) (lf 499763) (lf 499763)) (node (lf 14967038111) (lf 17181474884) (lf 14967038111) (lf 14967038111)) (lf 141304224719085)) (node (node (lf 82814444134824463330082835) (lf 1144026468625399884) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 8486466154191170060422) (lf 9372026949020989390894) (lf 8486466154191170060422) (lf 8486466154191170060422)) (lf 7449927719) (lf 3326247)) (node (node (lf 88255274378863047984037892) (lf 7822338300747308433424) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 14966907023) (lf 82472499068936) (lf 14966907023) (lf 14966907023)) (lf 139104127590605) (lf 3539297))) (node (node (node (lf 1335443) (lf 13422362691) (lf 1335443) (lf 1335443)) (node (lf 1482805) (lf 138551351017536) (lf 1482805) (lf 1482805)) (node (lf 15101272279) (lf 101166076067876) (lf 15101272279) (lf 15101272279)) (lf 69826975031351)) (node (node (lf 42332338626571) (lf 918841538044854318) (lf 42332338626571) (lf 42332338626571)) (node (lf 1499311) (lf 9371846801737359360040) (lf 1499311) (lf 1499311)) (node (lf 827427) (lf 17181769832) (lf 827427) (lf 827427)) (lf 17249067249)) (node (node (lf 1237015) (lf 1144031966183538774) (lf 1237015) (lf 1237015)) (node (lf 13490512009) (lf 7527136373262611120182) (lf 13490512009) (lf 13490512009)) (lf 13282160193960349040712) (lf 3211577)) (node (node (lf 100617059377319) (lf 117658348077086) (lf 100617059377319) (lf 100617059377319)) (node (lf 16174915729) (lf 7305739390291907379208) (lf 16174915729) (lf 16174915729)) (lf 13503521126143666995246) (lf 3457393))) (node (node (node (lf 10000375941) (lf 16107044899) (lf 10000375941) (lf 10000375941)) (node (lf 134152566636692) (lf 123159530176596) (lf 134152566636692) (lf 134152566636692)) (node (lf 1827027) (lf 101166210285606) (lf 1827027) (lf 1827027)) (lf 17249001705)) (node (node (lf 1171471) (lf 1080963977066709046) (lf 1171471) (lf 1171471)) (node (lf 581699) (lf 9371810775139363586092) (lf 581699) (lf 581699)) (node (lf 1990851) (lf 8707755023276515573828) (lf 1990851) (lf 1990851)) (lf 3318163)) (node (node (lf 1810581) (lf 100065222246416) (lf 1810581) (lf 1810581)) (node (lf 13758980235) (lf 9298239987019668127816) (lf 13758980235) (lf 13758980235)) (lf 7449976939) (lf 3162439)) (node (node (lf 31338833174537) (lf 95669054717996) (lf 31338833174537) (lf 31338833174537)) (node (lf 102762089264516544363790356) (lf 1153049057083326472) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (lf 1657386792662171752) (lf 3506557))) (node (node (node (lf 4765048839) (lf 963857187447791646) (lf 4765048839) (lf 4765048839)) (node (lf 135801968320663) (lf 9371702681051725103134) (lf 135801968320663) (lf 135801968320663)) (node (lf 1810645) (lf 1153051258119880742) (lf 1810645) (lf 1810645)) (lf 1153056760913527000)) (node (node (lf 11745353871) (lf 1080973874818842696) (lf 11745353871) (lf 11745353871)) (node (lf 8412670172896167502018) (lf 8264952088618760306734) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 15638241477) (lf 1153055660864077932) (lf 15638241477) (lf 15638241477)) (lf 3424531)) (node (node (lf 1843345) (lf 9371657637358869921808) (lf 1843345) (lf 1843345)) (node (lf 14832738501) (lf 9298239994716249522262) (lf 14832738501) (lf 14832738501)) (lf 68727060930605) (lf 3359063)) (node (node (lf 1044936279962468488) (lf 112161863598126) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 48934106488855) (lf 82472901722126) (lf 48934106488855) (lf 48934106488855)) (lf 16577880275) (lf 864780748316999696)))) (node (node (node (node (lf 1106053) (lf 11678277678) (lf 1106053) (lf 1106053)) (node (lf 1433647) (lf 116560447045686) (lf 1433647) (lf 1433647)) (node (lf 9076798002144061472918) (lf 1153011674626949142) (lf 9076798002144061472918) (lf 9076798002144061472918)) (lf 16443547861)) (node (node (lf 7379454313395251101828) (lf 954857684640227372) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 417835) (lf 7379517376979811090472) (lf 417835) (lf 417835)) (node (lf 1585320401457348696) (lf 134153707094086) (lf 1585320401457348696) (lf 1585320401457348696)) (lf 140754468831452)) (node (node (lf 115458788458643) (lf 1008922877850550356) (lf 115458788458643) (lf 115458788458643)) (node (lf 40136939708425) (lf 7527172400960118521908) (lf 40136939708425) (lf 40136939708425)) (lf 16040927463) (lf 3375405)) (node (node (lf 95119098552453) (lf 9298113855443775946768) (lf 95119098552453) (lf 95119098552453)) (node (lf 1974477) (lf 1153012773199069192) (lf 1974477) (lf 1974477)) (lf 9298240007368016167116) (lf 3309923))) (node (node (node (lf 2483101701) (lf 13690830915) (lf 2483101701) (lf 2483101701)) (node (lf 64324987297813) (lf 117661166649416) (lf 64324987297813) (lf 64324987297813)) (node (lf 778333) (lf 134151425392676) (lf 778333) (lf 778333)) (lf 16577880247)) (node (node (lf 112709673787531) (lf 1135014320159031342) (lf 112709673787531) (lf 112709673787531)) (node (lf 2089135) (lf 8855401018067335692328) (lf 2089135) (lf 2089135)) (node (lf 106994141370981130044981282) (lf 17181884534) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 17249050849)) (node (node (lf 47832447049751) (lf 1144037461594194016) (lf 47832447049751) (lf 47832447049751)) (node (lf 128107668906181) (lf 9298167919530025418806) (lf 128107668906181) (lf 128107668906181)) (lf 15638257865) (lf 3350935)) (node (node (lf 127005875314855) (lf 139648580960286) (lf 127005875314855) (lf 127005875314855)) (node (lf 5839167571) (lf 8560172030501967134728) (lf 5839167571) (lf 5839167571)) (lf 140203907735783) (lf 3309941))) (node (node (node (lf 13221666949) (lf 16912769148) (lf 13221666949) (lf 13221666949)) (node (lf 31339772698647) (lf 123159664394326) (lf 31339772698647) (lf 31339772698647)) (node (lf 1810525) (lf 127554489745446) (lf 1810525) (lf 1810525)) (lf 16577798329)) (node (node (lf 25840603750411) (lf 954868679756505152) (lf 25840603750411) (lf 25840603750411)) (node (lf 1630403) (lf 9298077842039919706156) (lf 1630403) (lf 1630403)) (node (lf 7315726437) (lf 8560262135479863541828) (lf 7315726437) (lf 7315726437)) (lf 3482023)) (node (node (lf 52228882882575) (lf 116557896908816) (lf 52228882882575) (lf 52228882882575)) (node (lf 1679437) (lf 8265105227498765598796) (lf 1679437) (lf 1679437)) (lf 16040960235) (lf 3162443)) (node (node (lf 57728185999397) (lf 109962706092076) (lf 57728185999397) (lf 57728185999397)) (node (lf 119311307415701) (lf 1153011673955860492) (lf 119311307415701) (lf 119311307415701)) (lf 132507192107241) (lf 3408255))) (node (node (node (lf 13355786375) (lf 1135014319085289502) (lf 13355786375) (lf 13355786375)) (node (lf 35737953558569) (lf 9298023791147809767454) (lf 35737953558569) (lf 35737953558569)) (node (lf 1826911) (lf 118759604551736) (lf 1826911) (lf 1826911)) (lf 1153056760108089528)) (node (node (lf 1224988445433233416) (lf 954875276826345539) (lf 1224988445433233416) (lf 1224988445433233416)) (node (lf 8412670172895966150788) (lf 7822284274044454305838) (lf 8412670172895966150788) (lf 8412670172895966150788)) (lf 15906676901) (lf 3326231)) (node (node (lf 1335331) (lf 7084324422609508073488) (lf 1335331) (lf 1335331)) (node (lf 130306960629957) (lf 972852292208517128) (lf 130306960629957) (lf 130306960629957)) (lf 68726792233005) (lf 3277145)) (node (node (lf 3154468875) (lf 131953073193006) (lf 3154468875) (lf 3154468875)) (node (lf 103367511432038939215151174) (lf 101164599672846) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (lf 68727329415221) (lf 954870333050617872)))) (node (node (node (node (lf 1597573) (lf 12215148598) (lf 1597573) (lf 1597573)) (node (lf 61026049777679) (lf 138550679928886) (lf 61026049777679) (lf 61026049777679)) (node (lf 48934106603593) (lf 118757322850326) (lf 48934106603593) (lf 48934106603593)) (lf 139104664461493)) (node (node (lf 1138699) (lf 1008900885470511148) (lf 1138699) (lf 1138699)) (node (lf 8389140541) (lf 8265006128515753967656) (lf 8389140541) (lf 8389140541)) (node (lf 193520556818520) (lf 130856380121176) (lf 193520556818520) (lf 193520556818520)) (lf 1720444884832141422)) (node (node (lf 1243022085866012676) (lf 1144030864524427348) (lf 1243022085866012676) (lf 1243022085866012676)) (node (lf 57730333745221) (lf 9298059832039456702516) (lf 57730333745221) (lf 57730333745221)) (lf 16577847527) (lf 3522861)) (node (node (lf 125906229502117) (lf 94568603549726) (lf 125906229502117) (lf 125906229502117)) (node (lf 1646737) (lf 118756383326216) (lf 1646737) (lf 1646737)) (lf 9298226494919463764140) (lf 3309929))) (node (node (node (lf 4630618117) (lf 14228676692) (lf 4630618117) (lf 4630618117)) (node (lf 93091568025196665124454420) (lf 139651399532616) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 778315) (lf 1153029267752779812) (lf 778315) (lf 778315)) (lf 16577781975)) (node (node (lf 11611021453) (lf 1008905283517022260) (lf 11611021453) (lf 11611021453)) (node (lf 175926223011896) (lf 9371729710346070769708) (lf 175926223011896) (lf 175926223011896)) (node (lf 1876131) (lf 1153030368606601272) (lf 1876131) (lf 1876131)) (lf 17248952513)) (node (node (lf 118208171532435) (lf 1144046259834699888) (lf 118208171532435) (lf 118208171532435)) (node (lf 15638012041) (lf 9298077853035035983936) (lf 15638012041) (lf 15638012041)) (lf 15638241481) (lf 3473729)) (node (node (lf 8486322024707362447522) (lf 109962437656616) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 14430134419) (lf 8707754990291166740488) (lf 14430134419) (lf 14430134419)) (lf 16175194287) (lf 3342711))) (node (node (node (lf 1543577607) (lf 17046683715) (lf 1543577607) (lf 1543577607)) (node (lf 65424633258007) (lf 131956428636256) (lf 65424633258007) (lf 65424633258007)) (node (lf 6241820749) (lf 17181229094) (lf 6241820749) (lf 6241820749)) (lf 17248985273)) (node (node (lf 96216999387275) (lf 1135012670153392192) (lf 96216999387275) (lf 96216999387275)) (node (lf 46734143692805) (lf 9371909854331165917228) (lf 46734143692805) (lf 46734143692805)) (node (lf 7852630117) (lf 1153055658179723332) (lf 7852630117) (lf 7852630117)) (lf 3293449)) (node (node (lf 10551960965571011592206) (lf 138548129792016) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 12249124496039062568972) (lf 9298167931624653324364) (lf 12249124496039062568972) (lf 12249124496039062568972)) (lf 68727060930667) (lf 3391821)) (node (node (lf 92919941079177) (lf 123156845821996) (lf 92919941079177) (lf 92919941079177)) (node (lf 9003002018649834406084) (lf 118756651761676) (lf 9003002018649834406084) (lf 9003002018649834406084)) (lf 17248952559) (lf 117660831105059))) (node (node (node (lf 13355901063) (lf 878296496611885096) (lf 13355901063) (lf 13355901063)) (node (lf 101717107974313) (lf 9371909846634584522782) (lf 101717107974313) (lf 101717107974313)) (node (lf 8523604055) (lf 134152767569976) (lf 8523604055) (lf 8523604055)) (lf 2072701)) (node (node (lf 9731956877) (lf 1008918473160097859) (lf 9731956877) (lf 9731956877)) (node (lf 14430052551) (lf 9298077843139431333934) (lf 14430052551) (lf 14430052551)) (lf 9003074085041038983332) (lf 3473695)) (node (node (lf 417827) (lf 7379481334988652527632) (lf 417827) (lf 417827)) (node (lf 1958091) (lf 972885277557686299) (lf 1958091) (lf 1958091)) (lf 139104127639757) (lf 3539291)) (node (node (lf 59926403915789) (lf 105565196386356) (lf 59926403915789) (lf 59926403915789)) (node (lf 119311441748119) (lf 127552879132686) (lf 119311441748119) (lf 119311441748119)) (lf 13724936101522781798452) (lf 1135014318145765392)))) (node (node (node (node (lf 1597575) (lf 12886237248) (lf 1597575) (lf 1597575)) (node (lf 1360147563759845390) (lf 116561118134336) (lf 1360147563759845390) (lf 1360147563759845390)) (node (lf 1549287205854937160) (lf 1153029266813255702) (lf 1549287205854937160) (lf 1549287205854937160)) (lf 69826975260759)) (node (node (lf 9597722763) (lf 1144021519279570988) (lf 9597722763) (lf 9597722763)) (node (lf 1581239) (lf 7896107275837910876200) (lf 1581239) (lf 1581239)) (node (lf 1843417) (lf 129757942218856) (lf 1843417) (lf 1843417)) (lf 1153061708850118878)) (node (node (lf 12147925125) (lf 1008923977362178134) (lf 12147925125) (lf 12147925125)) (node (lf 13490512069) (lf 9298122882434240004148) (lf 13490512069) (lf 13490512069)) (lf 15503777959) (lf 3391797)) (node (node (lf 1368103) (lf 105563719991326) (lf 1368103) (lf 1368103)) (node (lf 16174915785) (lf 134149546344456) (lf 16174915785) (lf 16174915785)) (lf 62129856929839) (lf 3244399))) (node (node (node (lf 9463472261) (lf 15033172003) (lf 9463472261) (lf 9463472261)) (node (lf 134702322458773) (lf 131955086458956) (lf 134702322458773) (lf 134702322458773)) (node (lf 104576584825608356753915930) (lf 1153049058962374692) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (lf 17249001717)) (node (node (lf 13758472325) (lf 1135006073083625524) (lf 13758472325) (lf 13758472325)) (node (lf 1581241) (lf 8264952087519248678956) (lf 1581241) (lf 1581241)) (node (lf 1892515) (lf 1153052358839484472) (lf 1892515) (lf 1892515)) (lf 3219847)) (node (node (lf 963870386419851398) (lf 92368640737296) (lf 963870386419851398) (lf 963870386419851398)) (node (lf 5167996939) (lf 9372081002112122585152) (lf 5167996939) (lf 5167996939)) (lf 132506789159081) (lf 3178821)) (node (node (lf 1384489) (lf 123156577386536) (lf 1384489) (lf 1384489)) (node (lf 64327403610181) (lf 8707836055084459556872) (lf 64327403610181) (lf 64327403610181)) (lf 16040911023) (lf 3375485))) (node (node (node (lf 2617368583) (lf 900827138461597726) (lf 2617368583) (lf 2617368583)) (node (lf 11437512780695877238806) (lf 139654083887216) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 16980386013) (lf 1153029267886997542) (lf 16980386013) (lf 16980386013)) (lf 17248887001)) (node (node (lf 10671480971) (lf 1144021520621748288) (lf 10671480971) (lf 10671480971)) (node (lf 97926681079912863791333380) (lf 9298239971626505338924) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 7852564517) (lf 1153051260267364422) (lf 7852564517) (lf 7852564517)) (lf 3375377)) (node (node (lf 1302673) (lf 7084261372214724771856) (lf 1302673) (lf 1302673)) (node (lf 13758980237) (lf 8855446078252865290324) (lf 13758980237) (lf 13758980237)) (lf 68727060930661) (lf 3539277)) (node (node (lf 128104447385737) (lf 98967723868206) (lf 128104447385737) (lf 128104447385737)) (node (lf 9003002017000365523092) (lf 17181016076) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 1153054011731837160) (lf 711647910458277904))) (node (node (node (lf 22541129293831) (lf 918841537642201128) (lf 22541129293831) (lf 22541129293831)) (node (lf 12953526453) (lf 7379472340983537303592) (lf 12953526453) (lf 12953526453)) (node (lf 1843423) (lf 118760409858116) (lf 1843423) (lf 1843423)) (lf 14020088513050675347516)) (node (node (lf 1187977) (lf 1135019267223158860) (lf 1187977) (lf 1187977)) (node (lf 15503909063) (lf 8265105211006091182126) (lf 15503909063) (lf 15503909063)) (lf 7047274567) (lf 3195173)) (node (node (lf 29140078370853) (lf 9298023783451228373008) (lf 29140078370853) (lf 29140078370853)) (node (lf 1630351) (lf 140751984590875) (lf 1630351) (lf 1630351)) (lf 132507057823917) (lf 3440993)) (node (node (lf 11068532865973856059404) (lf 117659824472116) (lf 11068532865973856059404) (lf 11068532865973856059404)) (node (lf 135804116164807) (lf 17181032462) (lf 135804116164807) (lf 135804116164807)) (lf 16980549875) (lf 10603749406))))))
set_option maxRecDepth 524288 in
private def p22231 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1ca623183da85db013c17682eb07a61ca2383c1c700b2142c383432388e60c8a004c50300111e6e3de879a8e530d0c22646db8f761b6a377c7b30f3d18ae0208090865f139c19743cf89123422197c3cf065d04d63e68729052100262a3862b0f621edc3de872f0f161bbc25780090269046608083c1007604626a3c041011934960bd8d248e0f351c2f0862b1ad21c1a6bac63b04d10f86020808a87bb0f7422183e09ae70b341764d71889611242034d6f807e03e404544a7807e03e404644a3894e128c12781a29adb112c203474d859a012c6b647458e9a1d143154d4782e6351a6b6c37105d535ae241844c8a0b14141784d698e5e1eda6b3c7bd0f1612ba3a2c7790f6906ee0bd81ba8d8f1b1c3a24d478a16351a69fc54f0b250cbe166832e8e8334fc3a04d658062103a197c04f065e0bb2179c2c70a120f941794d279a4e1d221fdc4c10b810fde1fd83f70899358e29582f11ac31d1c3c9440f858a13741df82e0881b1034223840e9a0b0ecc205474b87820b82375c2cd1a0904ce16382f302661bac3a547978a120fb417946d78f2e021c3bc86d68dbb1ecc36e47a18026003c09d46eb8f421baa6afc1410cea11cc34c8cef02a5357624182f7080d349603c8d249ab712242da869e95830a5c14982951581166623a84308b2b166425985949ab319cc22d80ab17f215bc0ff8d578f8a1c4e3d487128e2f1cf438b4d55879a11326a9c4b1096617023ccc72f0f31061e0b8803503ee061a084c109024935460918244813f027c0744d4f813e03126a6c17b037b14740de47238f721c8a6a5c5f3148d35263a487ab8f7a1eaa6a3c2510345351600e84ca85e30b1c1784d438e021eb63d087ac9a8305ec28c84ca9a7f1ef436a4d3d9a061e4a3b1c7b90ec534de2f3844c8f8305c468e818a8d971f04365877d09250b7e16282de8e8f1eec3a34cfb82e2061a33fc6730cfd3056035808c8cfb19cc33e45e58bca11325fec4d3062e14aa30ac6190d1910c621884928c0b185430284ca97f30a742b7868297e70a5c22a84710f2b1254218c2bb06b71e0c3c2873886af0d5c218835a883f114420d848e88031194305869087fb116c2b28cfa86bf11a434740958d1a1a3c2f184eb0995024e04a800f01250c9602782e8814302841af80c48647125434d82dd99da1dea132c4e705cd088627481d90a85015e16783228003015c02c805b0002312c000805b00aa2fcc02980eb04ca088468c40018002016402a8bf884c30b3c1928513060d069e0278124827f0a5c15d40818dfe1c9a03fc6b702d9000628f82cf0f2a01fc040805500fa014c1bf800117e20c7c183837506f61004226836717ca282c4db826103d2139c23382e6800301541bf851f059e01fc0408053027e34a41338bfd034e000418341a786f60dd41fe840105ee11340a382dc827f0154040807f0a3e0dfc1678053034e0c1c0008bfd04ce014c09f8161083d069e040807f0f2a0bdc50581a7136d1e563ca805780ae016c02a8d368f2b016402d879518961e5412580eb00b6015460a8bf300a6346260ac79500b601541108bf28f2b016402a8bf900a6147c3ca808100aa0dfc16780a517e20c7c183837506f61004226836714562f940558205139d1b1e36387ae97f70dd41bd840108992f9627a805105d51e56125805700b61e545fd8c1500ae016402a80531a522f9269dc7790e892fee3ca824b01d6016c02a80531a322fec5f94d1982b204ec01080e897f7092c3ca805300aa01645fd4be586fe2f9237fc7bd0dfd2fee6948bf986fe2fb23cac24b0542107e04080eb00ae016402d805500a634dc052841f17e605640b68d330edf11840a5441f859e0dfc5f6851f083e2fd4191c3fd06460c1a20fc37f06f60dd4167841f060e1004226814708ce2f8c35fc3c11459107e1c98005855a05b2000c007000a0004191832517ea2fdc26984fd1a3202ac29587950d7e1bfc3a0818705c22fa41dd83c1077e2f8c5fd8109009a08fc09242dd810203ac02c805500a60b3c1ba837f06f62fb45fa8be30a3e0f0418383e30802113424e82dd069e0d4c1d58bf9083e17645fb47698f421dba20fc4d3000e000420f82e08de31da43784d2f9a5e1bc2369c6f10da634e63bd84949a6f30541bf8be69a3313f468c4d3582f606f2699c109027534c60b1899e9a5f1f343bd4d2d824204740154d2b9a461252694c17b0a3e06f2374c7a10dd1349e3de87409a4b147c0dd47678ef61f343b347118f861c42691ccf70ef91da63e687be8d9b1b343b44d21935e347e0b08a289a3b1d143bc87028edb11a41b942dd800e000416e841f883e1d043de876c9a370a0c2a0866e9a33001c00084d305be14ac68bc7410f7a1e5268ac54f0b21344e3e585c89a23155410447cb8f961f343d147a78b921b3e36787a68e0b1c143dd873e9a1f163434847099a0e0ada35ec6bd0e1207ca686c18d0409342e399871f8f861c7a684c2d105a6113267cccf90b99341e67b87329a0b13c41764d038f761c12680cce905791cee15b86d18da21cea3c4c6bd0f1212ba38dc7a90e3533fe10e87a30e331f3438c4cfd87660f6a67dc5c90d0633e63d28cf78f861f0267ac14105760554679c73119e31f343784cef8fa61be63c286f899db1f343e54ceb857633a63e587cd0e6112660a0847502a5125e24c842f092d) (q (ReplayFast.packedGroup 6 0x149c6b24327864e37da1eac04f07a9171626785c485c300f427082e09bf7118c1a18c0c9a8b2e0c5fb81cb17d92fa65f48bed03862e0a16fc4e105bd33ee037808c85bf00f416f469d807a138467d4369803e351216fc2df1a3a33ea195c32b06d117462a7869d0ba217026fccd2b0d05355602484ef040606620a7c14f1aa937de07d803f011d37d623d81549be733cc15c41b980f206e26f8c633080d37be350868c9bdb17fc2f44deb84f209126ecc04d1bb1021602d80849a83153c6a04de9859a0b3c19c436989da0da41754de78f820b7a697c4751a5d379616783888c2b119430a4de389da13ac1eb4de188aa1c243414ddf8d5a1a3a6eec6ad08da1a3434785ff0c2d1cd639187349bb704dc09c802a9bb308fc6e346178afa15cc26546078c0e185c2654dd789e20e1c6b98dd5817e052a224c44b0892102a697c155040334bc24941fd84020a240fe4dd399da33c46db81550b36031c1c447bd89061ef41c44d5f8c3a049c6af4dd186860dca69fc5d31a7d373e6358c6f06322e426e6c4670d5e372e305868c8e1b19cc3864dc988da1a3a6d7c2951b5d371e279819c9b8b120c18083889b871a9c3198d5a8eb7114c365875a8e1b1c34341443f8da210fa6e0cce90d31147628e81b69b7f07ac3b94dbd876e043a0abc47b0c4e055a6ddc073036936e62d28db788f61a6a6dacc730d0e31da6d9c34b01450fee25d83fa8e3b116c3414157825e1a546778156843b087437c871c9b6313cc27786909b5f07ac0ff4dad8ade36ae22d86849b53116c3ad4da78a7a07a26d2c111078d368e357850d8c1a1a32099c50d026515fe282874e8aeb15fc2ba84ca9b430a6c2f986809b03344c2e484371b021e926cfc271056d36762d2869a9b3713b46b9470d8e1a1f1a6cccd070d05365e357845f0d1936566bc83549b2714640db4d9199da1a6a6c7c1c3189d36360c682429b170ecc2044d898b4a344a6c3c5830d1d36162c28d8381760822689cd130d3536063a883589aff0ecc1eb4d7d886e0d626bdc6270d3135e639787c69aef1f143a983589ad70f5c02787849ad302ac066879182aa1d2e07887418dc61bda387c3290f21020669e822d0101021e2ea8542805b00b404387410e9514a609a870f03fd13d6024819887e713d41f944ff809a13cc11f819a89ab012c17443f989ea0144177408589fe0c5401784d501090fce0288d72810b14a4042436b87f20fcc226431f863e0daa375c4e706560daa1c3c04f0dd50dae025836a870b0e141c34d638472066a69ec22d1a79356627082de9a7b137c0c442f1861e0bc2698c3450aa5020604082728373147c0dc4d2981fe024a133c063049e099a68cc0ff0119345e279819a987703fc6a34c0d876635aa13ac08104e9302e021808c8eef13d40cd411989ea066201dc03b058a04043bb811897f3120c203479f8086022a02cc0590396021a3cbc5191a690f9e3cb83e70f3d1f362ff84ca8f87124c385877c87ab0f5417747bb89fe134c6b145279a2e149a3dcc64718611ece154816c8f5301ac04546c184a60fa450840d38d82034a3cfc3ed18751e5e60583e518191de60ee806d011d1b763bc8c268d831b7436046eb87aa1baa3c8c06f0a251e3e1a380a28b9f138c2e785428f1b19c42f1866e8f0b13b4175478387ca28ba3bccc2b0392308a3bbc6e900191dd628f83068a27144c183410d9a120432176c2cd05d904ce032813287fb19cc1fe4773853a35623b8c0711a310dae166836a8e0f094438344a380c6128a3aec2c70f2d1d6e3398bf88e7b05a46984151828205420aac14102a91a163398684831705c40c5418982e20622171c2c505c5055e0a0815682a705040a941a582e6069234bc6750d2d1a6633a86988d2b19d434a46818ce61a0217ac2c705e91a0e33986828d3719d434d46fb8e7a1bea372c73d0dc91c363c2870c8eaf1e143c1472f8f0a1d72361c72f0d85136e39784da8d931de436445058ef21412376c7790dd91d4e3d4875a8dc71ea437141078f72041a385c7c30e151b163e186c48ea31f0c3ab472b8f9a1caa390c7cd0e410d063d983408dcf1eec37346bb8f761aea257c791095d1d3e3c784ae8e5b1e34257443f8eee10fa395c771087d1c363ba843e8e171dcc21f43418ea20d02373c74f06811b263a9834085231cb414846c58e560a420f9c70b03e51b0e38681f2820f1b9c083400d8d860032360c6c100191aee35d800c8a0b1b1400644db8d920032192c0610a09061e26d818684cb0b341924077859a099202bc07700ad088628a8220837305ec0dc41b782f606da0cec1790339066e0bc819a833305e40cc41b582f606d2174c2cd05d10bbe16682ee860f0b3c18343b985a60ee2175c2cd05d50b9e16682e68a37146c3cf4d0f80f234a25f2c2cd17c92ff62348d0e86d70dac1754501862e2ff20d1c50102e634f40d145c58b8a149a6aac43f052235543ba474b862e1d2a3a6c4ed0e9935563c2872c97fb00ec5fe8d170e9534f669e852a8f7b112c208426382f6098c28e81b68f6f0f143d8c77d0ec31f0c3b0474b858a134c3a5410d8bca113408683b88f33042c22643d387a63552170c2c505c1099e0b981a2837b01d40bd82670379021e01680868db3038401545298db21e642944387870e11323cfc2cf00ee1014183478b8b4e12bc3ce87bd0f15) (ReplayFast.packedGroup 6 0x10f4397835884ab1c6412a4d8180e204ea147cced0e420a3c09a41f99cea07e267ec42519f92b566888dfb15a9355e4df81c304311d7614e875d1aae383a3c9c67f13ad073e0e78c4e8cff1e4c140867f1b1a1e4a33fc60d0cfd1ece2d28d808f2719fc75e846d0f6618343c94d8f86720eaa615ce471856363c5cc47938f26081411c814a8f2705143c94ebd8cfe11b4753c60d0d21391e76181cb03a2308a3d9c7b31d7a39f2718cea713d91ece75e80eb0f6638c44df47a78b4a1e9c39b4e3181d63af40b68ec90cfe183423686910486080c2aa815d13da391c0db8e31144614547488eb117a63b2e0768b909c8f288c7488e47057a2fbc6238737042e1e9a764ce850cfd3b1e2c182069adf35bc762cba318ae070c6184ec3971207145c64ec185de0fe402582049d7f14642e04ebd8cfe3aee1608e558c1a386233fc67f054239f2719c0b1014519fe33f82bf1d3a0a7c719819f036e36ec7188515053e0a8c4df8e5513d938ce74e829f1c66284a75cc3b50c5a180c2f44eb78aea38f42654e33937e0b047194e9d831a3a72735c47b1cd636da719ce3313d93ad63df8ced1af53a5622084450711395674a8e549d632e0c7588bee9d670d0c1c44e5597063954758c1d317ed2bee5c68bed01da2f4257acafb15e93abe6778a569d2b03344d44b8f9d2a2e3a756ccef13513aae00880e89d5304bc5274ea794ae26a46778a5a95ff11e46bd812f1cd52bee57f8dfb15f53a9662d8b8f039a3092751c195023e090233fc67f1445087e0668e630b4a087c37b4ea180da06ea74ec241028a343274ccbd7172e03b45fa4e7f83d2078c0368d4c8f2f01b43cb4cef8b4a398c6778db68cff0acc33f8a589cfb03ac0024e5f877e32ca714cba31c62315a688c4771b3919fe33f829705761ccc67b8d109c3b03ac0b64d119c52030c2358e1d148e116468886829caf1e843d4467f81d6001433f4e37817a081233fca59052e38dc0c682810a7a395c0f4806d1c1a05ec33f8e5f1a6a047c08d84bd1cfe00aa33fc277031a09040918d8d0bd61a0433f845b08b215545a480c31cf938de14b8e371d320aec3988cf113da398c15489a89c5b119c7164e999c6e0aac52d4e37852e3a4415a873119da38dc74c89bf04c703ac4f68a13034235ec5278395012628c40418e9d171e098c6c98d0f036a36ec74fc0750f793a763318e9717193a6e1d982f09d3338dc14b8e91056a1cc467680eb13da284c4df8d7b0342293c74c80931462020c5c84e998852311c74bc51d1a1e06d403a840c9c6f03ac71b4e95971607145e34e938562296a748ca1304de26fa747c08314613a366a185fa9d170a5c3404e898c1a3a1e3568e18843b169410e443988721a62742c5830d5a37fa741cbdf01da2ffa740c5a50b910a3e14786969cff02c46864e539ca607e273ec18d041939ee2aa81fe9cf30d0c1b9838b07e539966d782950e22399273bcd09012939d60be82429ce716041af4e718a8219c2737c2fd081939b616a83569cd733bc0a94e698886112c1b94e678a7a177a732c7330575398e23d874684ab095410d4e618f7e1f2439dce090e75397e0c682409cbb159c0f581fa843f1c6c10f4e3b818638ea72dc1970c22092272cc5eb1b19037e07180de9caf14f40c681e2851f0a3c109825c8db3039436c4dd5823e375272acbef1b76311a729c17d048138960668e249ca3027c0078d4e9c9f119c6844e4d8236047c0154e4b99e60aea06fc0df005516ce21485b29c9318440cb82429c8f2c0c5968ab1034209bc6234e45889e3422721ca4f025e26a26f2c2d11bc924ae1218245009a0662494c9291256132a720c567159538fe5aa8e2115b12d3e5b2871d169d38f61a485529c7711ac0a54e39814a052a6aacd55048d38de7138a5a95532a147108aa88f27080c1234747819a0552192c7930e8e0c9271ac04b05dd179e2f384ca9c67068462b4e3180da06d2717c4631c3938b6091814a9c570a5c714ca570e3a28f2713c2b102d9383e2b78e0e9c4b11e40aa4e2381860822710c2971c3636a2389c7131b5d387e097847902a533e62b28cf90e39387609180c302951c762b2871c9c371f2436882ba8c5f18bc31c84ca9c1f02ac0ff45ab8b5616c42654e07831a07a22d9c2f7081916b62d685b309950c8e33a832289a70c7426946bf86321afa6f0c2971bc100b618b802c8f770c343dd4dd78c26383a2e2c4f11bad0bc62338e06828713ec2e2405b80b60bc202cc31d00b102160e88084820f050c08341f382ea07ca361c1750d851af60ba86bc86830b241a046c985921b22373c2c90dcd377e23d86988c631224318432780de0c9a6acc03d1ab1174628b85d09b5b11b46ef4da188b236823aec29d1b590196032875c8a4f13bc29343d589e20f5208cc05102313866236868c8eeb01e43ba4e1799e233b423d869902a61874093840a9c2b114c24a4e1389420eaa708c1210295383e0918dea9c1b1f24368813e9af711dc6bd4e0b852a0ad26ebc2e708d6375a704c47b19e233b40a982530d31381e091861307b50956676869b0d2e10e412a81349c0b09bc15e474182aa1d040794e038926380616e86989bff183434546318b7a18c434f407380e635326fec58d06bd37de246816c9acb1b4c0aa45278092080c0ce436f86860d9c226436186c20dbc22644d389a6))) (q (ReplayFast.packedGroup 6 0x37640f481e31cfe010403683828a4f14f4293801903d239fc01f83838cde0cd4046423794b6178c141853d1d9a058414f82a101de08dc33486710c3a39fc0c883830aaa149c294814b089e119c4d4847b0f421bcc37c8cf70fa61a542cd874111720e5421686370c5a3ada3a0cbef1a962962294c5e301d60a7c150853d050608dc33486711cfe063c30e816101de26a423d87a10dea1c8c3a0801b024a14a450047419a9a079c19a8d468a531094294807d03ce067c50982251d52097a294c9ed019a1d021c1c2090bbe05241c08d091a6d08de2f182830a7a3b340b0829f054203bc2f583830a5215542c289a90f421bcc38f8cf7165612ec3ae8527046e052c2278a0117df2964342c29b0d0908de0be85eb046d2cae07580ef053e0a84141853d0bd615542c283830c36119c5f7817d0a4e052c11bc11114022cac11b829b14b12cae1438225165e36ac5954bef840a07a40f18e7f017a01b4769866e8a5308242ef814906ee14a41c085e48bc7296c1418161053e0a8429e80ef135211ec3d086f90fa6178c334861d0d2a166c2ef8bef1cfe067400780431a9a079a5f7c4b109de1d722f1c29f05420a0c29e80ef0706178c1c78597098212e430d875d08ce149c6ec814a8f43398c4f645e38a7a177c14f82a105060584077838317de110c22084670c3612ec2f1878d0eba371c1ca837d0f4210442164bef853e0a84141853d0706177c76680ef0a5212ec3ae8dd91b8e01240a545298b560e046844383896213cc3ae421f8a52387414f82a114ae296c4d4847b13da1694731821f07061be43e9869504a2284a1c1c28313da16940668c7507062fba71fc4831c7d39062148d1a9a2b0d0c1fb4b3b94b63ab44f64ad99a2a153c68247358e6a1594720473596762b6212ec22505721cd412e4edf8bfe1a3276ec1910eb93b6e0c881e29db305f41054ed7804600740744b6b8c662daa27dc26d0571134e27d84d28e331c640f04ed58c3619a2769c42b01193b4621483aa9a1708941368d0a9d9f0a6c38e4ecd82f205ec0f14dcb88ca372a060c18f01820832682c4b10b812dae2128d0496cb2dac6bd8b6486c30d841eb468988d21a22765c26d16591a262c386090d111f36234835f0d1a15dc2c387cc9d93182c3444eaf8bd633f2749c0491d2313a40cd4e8f89ca186a307c60f0ce11dde02887769cf314543344d0b856a342c1194e758c1e132a68bc209040e012468b4e5d85a60b341eb45fd8c6e17e617f8520894b17f425285f883f70a540fd4e5397a63b2c5f74e3f871238c617b83aa9c530a540ff4def8aa20e226eac36d0b2535e61c5808c9aaf09140268242828f05140a340198032003c0624b5788f6054a5aac61908ca1a4259ec3571af236a259dc56f16a92b76062814a8b6f3a4451145258a4a1732073c0e70b6d2aa62cd80c7044516de2db822281df2aa473e80ee95530a8407746a58692303233fce2d0246051a2ddc5bb0b7e132a172c3b30846118c17283d684af11ec6ef825702a506863068dee81df068454b80ef04f227b40d0867f0d4a183470c86ad13ae2b7452d4a978c1a1a8470c46a5857e03ba0d0c0ef04f20682294c1611445098e2358dd4834314a40d086931d250686294816103421ae452c867f01de0a041318a97071e2aa2131c67f01de0a044eb829d04d6288c52d82b50e6233b413141a181de0a044df8a130cfe14a40b080ef050227b44eb81a114b62b7471483951d1d14a607780eb04fe05b2077c5290d4a1a84077474d87660f7c1ed84230e991e4e1db844c8d4b1a9415487928f9333a43d9479393da1e4c52d852901de1ab43e48add8cea07ac5118a5714260a543d985a504aa1cc23e4c1610d4b03ac352816c8f670a5415d46a58a5203bc35986a51c611dce055856908ae1eca355c6191aa114a652c8ac50a521aac3c98a570ace0a743e487730d051f263e486d1027e288a38cc54101191aae38c86ab01dd1c6607787190a52058435c4acb82f2090a294ca5913da14a43c9477388b2291a294c1eb0ee614a2562c6131aa113d630984671d91051e0a384f504811c6671880eb02da1adc0774147848213cc12240ef81de051c1588e1c828f39540a341f98c3a10420a3ca5b13da1c6433f80ef15962b144eb81eb052a0aec399871103f2355c0558d51048609140be814703f6155456e8e7916ad2b7614a81eb02fa07ec2aa8e5d1cf238fa562cb3d158a2cec2d28add1aa632aa565cacb0cfe275c52c8e210a512b2e0778a228e33296c52c867f01de27b4565871914ae159c56e84eb1951355e05281451ca52b762b385a5195234546554acb8bd62b1456d8add052e04fc398873319da33dc340842f08b63674565838f15b107e638881f885230a4473142198c3a19a2077c2a502c226a44f680ef1d5e296a077c16113da39d46e4867f1ce626a44eb8555019a07ac52d8a3d1cc602ac37986f70e221b8c38d81fd01de08640be807d1aae067c0f04e75854a39d210ec0cd04393b260918cfc843b08747314e759cea3b0e0b08e309ceb0a9473a42918df20a42495c24309de24aa73ac79302c239d269bc5ab07020ddc69b4ebd815615bc0fe4e7594b227b452d89a9053a07ac73186f30e22383c2944e4788760d523aec1e303d201b469a47198bd619fc52c89d703d61d74294c38f147910f60ff85290e2a) (q (ReplayFast.packedGroup 6 0x1ccc23984710e2225645a98ebd15ad0666294841b083226320b9c2a90a39015e1ca802d0bba175c627848d02e6192432a842d055a0aa402b8d0f1d3e06d202bc07b0bf2122c6f28057028f056c3de405786ea015c12181471aae05e40518b2882e7313c2ee8395071e1ab435b802d0d4e0ab45fb8b4902e606e41548e97036a147400c866d17ae17ac5f78a6f17e105ce0e489c508e607245a484950ef61e1c67686d112d20aa434c861d0cda17ac0b981471ca6094457d417392f629bc54841198552343a04bcd6d071102162398075852a1e5202fc4730f2900b62eb86630c9609e414086610cae1ab435b826b0916313c35385c3071e2d241ca802d0712112c203805f055a06d40db8bd9001e01d400c84b1172e322464988631d32066404283e71301017e5a4822300be2f6408c803a805b09ac6928223005a017e5a48c2b02e6017a016c26b044e08e40ad802c8077088c64b8b9718fe324c5fa8c4d0636085c0e58a88805b04641118b490916068c01684d30296012406280970076017c60b8173938a26e423984950f0e1b4415e8a99150e36fc53e405f96922b0c4b882bd0f2a1ccc2398cf714c225cc6d4898a80772e345c38b85172605cc02f803a982f020c51589cf13ca36fc51a44d39692110c0a4840b09a62fc45f782970f2a11cc238895916a602ac56b41a3972e31fc64a8c931936305c5fa8c4d00aa136418d82590396068a71bc45308a228e271ac49706b60af2715c4970f0e1b4443182bd1435386e01080130189384630983de9c0705e41034dc788da1a4203fc48d00fd36ae1218be507b936060bc820485f30be4290423b847633660918246999f11cc24a4cc39986333c1878cd89a9b330c5d68d4b861a2eca661c3150636330a6a2c45508a2245269bc41b129d313e35b848d02ba05b2594ce4d16512f6e239843097b32fc415e87390eae1254239847112b227142948b4289a72f645ed8bd51702134c5ee498788a611444c34bd798fe2f5c64a886306a628aa5fbcbe505ce0994278824897e3287c20a8a2097df292c20a8a5297db0a7c1508d0e96bf01445af4be788a6114447846078c0e1a425f1c4731c050916122824302f239325c1c179170526265f28248847708e411d496d88aa114c4c440118022003c074496992d204fc4b64b8382f607825b4c4ed1c69080623a820102a52d96238849296bf013c12341c98392311c62781d3171907265af8b9903922e425afc1cb038e31c25a7c4551d1508ee5f2823b07b92cde22a8453166d00b65f38bed17c62fc45c18d4517ee018c0164b4b83d2079c0c98d0f07121114050814a94df0a5c70d8e8a94db33dc6d44a6988ea3592431cc93172e0c54644485b90c6216c6d4886e92bf29bc4af8a6d1b7e29a25a4c45508a611445a54b3b816e05b2597c39501192cb62468b2b873a05b2594c14b0056110c0874b2788960e22574c757092d25c614a829712e10fbe23883ee958727344f18a27129236fc50e497b95d22ca44bd8b271b7e2b0a592c4430bd108460a082108c03180473a42b788ca3b220fdc47b03f508a631887cc83f719d414981eb1b3a1f3c3ea87110a4e1b440fd8229056d2c8e0b28952963b13ac2c9472188ca1814346425b82ca2c72108ccf10e4204d40a8821104b52c764a98adb95b6030615280c09617390c5094b0588da39da56aced715aa132a581c0691d56023257ac4f30c352bae03a8d3495b703ac56d816c95cf2b646c0418f831e38da56dc2b1018114a6041852895b3008400d80e88bcf34242f3844c95ab0da401280e895a71624304868a957f11941eb48b9852e09b43848da08f4314bc19c40c18f4203ac0b680c10f4203bc15482850b6e31ea3d3c467017a38423d0c2a11d8513fe0a584ff04091d061f080410036049239ac21718ad10e614982348183030452d421f809a0812060c21f056639f406043cd8906385a197c0eb056605b2060c21f01de1d040608dc90aaa10e419783cd0b4a32ac2a785c11d7e145c62b8caf04a21e84585443993da087c0608a57057a1cdc3678dc90aaa3a021e6cae704da2baa197cecb1645030610f874101de03041358a5714b20a5c15d87310e6633dc715834313da11ac67682970e6a030c1978e3a818303ac10f82b302da1d0407782bd0e621ccc6768cf70f4e03045738b0515d60a4c38e8da11af62bd2060c0ef043e1d0407582b302da0af4398873319ee1e9c6768d9d08de10bc39a83cd164a0a5c38e80c116390f3615e873119da3674217846f0b4a344439b86cf0e6633dc14980c1079a15542e443cd841205140a4843914b10306077846b1c76030c1a1844d018215543418a588183042c0608373079a049239ac5a5195633b45608ad919522b4c39a856711722afa569c675165e2b6c0f582549173159c6d08ad515a51e9e6768b2316062da459682931b4208945b28b5f051e121c23384250766303430e8375080d0cbe2d28d9d0d2e10bc30e86830d0215542f583730cd60cbc33444399b421c743408b4f1d5e2d22147cced0cea10e4147407b82720c0403d47a185260aec3d389ec8e83295c1548b3a8d2b0a5c34145e38c5a0ed42034529972e2e641888b94846f119c606421f843e08dc511452783d60a6436243838b0a388a11bc29f01de03ac15082830a7a08dc739846d1c3237242c185270296) (ReplayFast.packedGroup 6 0xe9432386410c9e09c466086470c9a193c271853709d214cc2738539074a09c465d8cb3197a30cc185831902d605fc65b8ba906a60c9c1068acc8777139c2748c3d186e218c18c870f17150e9629c853313810d4e5d48c33196e08bc0378c0900820e44047416b86a62ea465b832717c1030606086470c82138c0b581650d16255a13acc610616317a060c1690a66191c060864d0c82193c29b84e909c6139c29c827502d60e9404181650d16024c4bd8bcb178a0efc1d58419149637ec52943a58d1628d216ec475092a0b746ef416b8a6614dc3268647074a11741dd898d02d6262c64e498d8c8e1934320864f0a6e13a4273853904ea117404982d712f60efc5e58c45039a330222ec3a504ea139c29984e90a6e193c320864d0c8e26340b2845c92f725ec5d8445d85ae117452447758eea2e2c0e08ba88eeb3a945d8877506162eea22ec45d1466294420c8169132111761d983d708ba118c1d5498d82ca26324b4c96919cd26460608990931b14e429b80929317292452b841b146526060e68c2c874b191c27183a5195125c601e81c112e231a438183bf12e734ec17143a58c8e193432789730c82133429b84e909c6139c29c8275074a0f924b8c18b038208b463448cb90c631840e08cb680af11cc02b43a58ace26044b883a5139e275c20c841b13aa232c4e949818ace0d3c0498207130225042b3808317622e2c5d48bcb0f8300f41df822d0f8126062b389ce92f730dc0e68cb292e7138c27489730ace159410389d08f831f04171497389c6191c654496b997a31040e08c6691d718ec69243e58c9a191c64e42d7997630f40e68bc484eb14e427384e30a6613a432786410c8e23ac4bd838d0c8e1934320864f0a6e13a429984e309ce14e4475897b0566133416b827512e6159c4b583e5056625cc2b3896b040e29fc540841908c635fc541496b81822a144b589718176083213ac34f19a233944c58cd10be632ec61e82b3007a09d40c442d78c8e1934320864f0a6e13a429984e309ce14e4475897b056613345518ab1130233444c68aad05ae30f46728cbb0be625c24c6caa315622604668834f0776262e61e8ce5197600f469e89899a3a0b8a4c0c41b08322ab44658aae92f727044dc8565056625ce6738cbd18823354116803d12e309d469e496999c60efc66a494b9a861292475c5390c82138c323868b1385232e2318d7e90c730e41858c368f7711cc14b84950ef61df43c38ced19ee1b4434c8681057218742f5879b84d619b23c1c2970ace36643d9470d8d621a3a114c6a1045119fe3598e728c072ba439c45f98d62372a2edc4151349053e0a0814e8ae30a5c386452988f6374a27bc4551bf1136650d841b143d00661ce801889a70724402419388e6064c24943e793760f9620d89b687bf0a7434043259cc236a2178c4190836242a0e9c47308ea11c453b41b9819a34ba0ccc47308ea259a03fc483081101862238b268033006403f405b86e22da201dcd37129500662eb85db007619543318d51189e122c1c7801900760e5432a866304862f940cb865f1c0e2b2c32484130d5a1adc6f281f50d4e170c2468b4900c20e2422585e91d6e13e402d8199014306e40508315063631f20cccaa7154a2a4c0a1c47302330a5c3ca405b80b606e405081d3063631aa050cc81061e322a02dc4f71d62016c5cc8b9d17362e54192814280b7074c64f8ca5190232846458ca30bc20b1426c854700b61d243cd8d670ae2232c475867b17b50186565848b1bca0bc4216403b872a0e3c050803b0c26048c6d5403b81420064627848b0bba381c1568395071e37945fb85db1c0608ec08c838908960f7c01d81730cda180c75b84f909a6381c1f381991d6213dc2948b99173a2e6c5d08b95028601841f28d6105e914a60e98ca50f06322a27bcc7118e62e4463a8c6b18da050c6b0805a89a7134c6498c7f172e2fd464480550f75134e6498b9703a631ba01dc1c907ce00ea1efceb9080e18dc75b41198032313c24585dd071e02841ca8bf71c0e176c11d8e03055a379408c81c905e20f7c1f3c3e7153a105454f43e78836106455543df989e00641ca80a1055a04642ee8e07071e2fdc01d42f19d720bfc75b423b8c220bc2050c395071e195c11d86610c960a0432b826b189e0e5435686b709160e3c3538b49063e02841c4844b080e2f64715431f96be0ba2050cc4f00320ab41ca81190bb6380c33082810cae09ac35686b709160e3c6f286a701423ae417f8eb705e3065c27b40a1969200ec5f88bef057a1ce43ab849508e602820dbccc3005b2eb46a58bbc8033175c00c8395005a122c627838f0c26198c1788389024606da178c0190cc6197c0168425072a1dd40f3867e836f112c22281b683732e645c9830d172906de4c483de8033175c01683950916313c1c78019036e0e2200cc613024638b474d83dd00320c7c2588306836f112c1784147889611141ed402d8bb600b2050cbf31686106c5ae40579c021252016c057005a14f40f38c4f091a02843248395085a175c1568119028d064e6c8877a82fb124c3b383f081430e3c2eb802d00ae14f40f483950d5a1adc62786a7014208fc156848b05522d2a050c1e907e6064c0be81e70cda0ab405041a388e61a62050cb49091604640de8389089602842048bd717de2fc414b82bb0f2a)))) (q (q (ReplayFast.packedGroup 6 0xd40c04077820a05ac5dd40638c8e00d464386470c9a00d418480630a360622031c6470c9a014464e831900ee018c0ef8ba280ef191c3208cac80c7191c326803700a232741df81bf0f7208b460d824f04e61c940318d030945018e39387250f56340c0604035861200d4031803506120dec288800f060e0ffc1ba844d06de119c03b406386f600c432085110c9a35cc175832b06ce0d741e98cfd04c200741be80d4806b1bac3238bdf00a2191c326806318ae040c02881df0c8e020401a8c3081030c24081804500a2191c3208037037e051c6568081049e306c0358d18828f01440ef87b88207053c323864d0349018e0ee81cc80a30c2401886410a2219342a18063002e003c00a8103009e01440dd862f0bb217546988553028e01da028c6470c9a00dc0318103008a193c028804b0612061c0c581cd9746069664883131939062e01885110a86191c1bf814f073a3a0c49f41879d4a071c0e08b8a8207040c184818683133274648830b190d061e01885110a860e7404941038c9a191c0c040638c8e193408180630303053c6438319193905ae666831919b5053e3238ba2820b04145e2830f19a1041618583131761040e1848d2881f7070462b40638612018a06ac4630e52111c69885e680c700c41758511071e150a01bc64f0c8e31ea018c03709ce138c274864f0c82191c06a87270dfe00c465e8c4119aa018c67340318a7200c432386410c9e13a427382b7006e0f9406a87270dfe040c4318c87061600f465b8d3d19c103561f282b709ce138c32380d501f633541858cde81f703541f28037056e05ac27384e9099a193c320864710c6321c185803d196e338469e80fb077e1c0c2b28972820730c40c3832717bd0356288853900621c3c31d8ea10a6e146c01b84e90c9e19043238c57183631ec6188cad049e08b413940c18bf612a41334063807a34f2018c4e70c9a191c0318cd10c8e19340318bc50c8e19343278537056e018c65d80370a7213a43208031061e30f4672808104962632031c037056e05ac29c84e709c613a429b84cd0c9e19043238063018203545e58b8b175203ee01e83bf045a252c69e40d58c8e190432784cd0a6e13a4273853902d60adc01b84e300c62ec4060c313063230dc66b8cb3005e08b40c480810dfa1c041258d030f5a17dc2548ccd0a36349462f8267183d018e0318bc906323352031c06306260c646598ccd19ae30dc28d802f183e0204125824f00f3349462f40638ace15945c58bcb17620efc34e803d131100de15b853909ce13a429b864f0a22193432380d5006e25ec16b831906161dd45c5863b03823a945dd8079037500de323864d193a139c3238c87018205ac07d85670aca035415b853909ce13a429b84cd0c9e1904288864d0c8e0c2c081863b1d42232c4b88c250a360c9c1bf837d0f122f3c5f58c0f00c6310c01b824f042e141c17187050349040e18584cd0e1e0eec3e08ce081f70adc29c84e709c613a432785110c8e33544b5830b00da06ec66f863b0e1d035606082b709ce193c3268647197632cc18c8ba9056e191c32686410c9e138c65d84e719660c2c162867302d614e42748537099a0e9465b8c33197a33041bf851b0e1e0c9c0b8803d0aca155c2b3867b0cf2300460e837d0c762f84171805d013232fc692873f0d76316c36d86e7020a040c10b80d50d7a053a060c0fb05be030451340fb85be03ec4ed82b70a72139c27184e90c9e193410681811b9e31ac6378327061631b20c0c64109d2193c12180fb05be0adc27384cd0c9a191c138826f161a18ec58f8c31195a321c64e81cd077e0c2c0c584191746060438044a5996a32c418c8ba6831700f40c541818ed21eb420e84a507c61c3c67040fb89d2191c3448c31056e05ac29c84e709c613a429b84cd0c9e190432680fb192a320c6398981061607045cd8c8d18a223ac38740fb830205fc2b481f701f6373c0e68b93173e0b8c36384a481f703ec17188e30e8632643d684a481f731ac5ea81c101f600fc3bc8c4891c70c2c17187430f5a1294647832717b91e2661b8c45077e30f2344c4e70c8219343238c9d195a0efc643463598ee0efc63542df89c6191c6e442b78182138c29b86410c8e0b7c15b868b16690ade16f816b0a72139c27185370c8219343238635154a0adc5698689153a29fc3c48a9a8c6b191c32686410c9e14dc27184e702d60b7c4718635162e0adc569868916222ae458787898ad225a231acdff14690b7e0b580c10a72139c27184e90a6e133432786410c8e090c50d863505be2a344c8826f16110b7e31a86470c9e14dc27484e309ce14e4060816b14361e24547826d196632f461985650ace0b7a3c4c6470c9e14dc06088e3143518d632386410c9e14dc27485390182090c50d861d0c7618d44db8789154e238e1388c7a8f13187432386410c9e133429b84e909c6139c29c816b0182090c50d863b0c6a26dc14b8a7d153e238c47282711b3e32cc6608cbd18661cc42f785650aae33b46ac86970e7e16843c44a7d8a6e030450d861d08ed26de58c8477162526466598cbd186615942b3803d1bcd0e961d28cba88ef11dc6e0813e931b336c28d8d251842093c631416b8c82193c274824302d5117613789c0874b397c660416b8a6605ac501435388c60dca0b5c5370a6628cc29980c1144a) (q (ReplayFast.packedGroup 6 0xa0c6d346dd88aa0f7a0e8cb8f0386074463246bd9016213406a8852839f1b7435e81c1039d099e6ce886d04ce34ba148c1410cea0a4237fc88d11c236a447446c78fc21b1c3fb46fd8fda1fec3f087f50fc61bae23985691b1119e633c847311111b6e1c5888d11d21b6c47646e78fda1fdc2b787e08db711cc06a88e68d8f115414e83138d961a0a16bc2d7108a0e6418946bd988e071463846bb8052005c012846d1d1213343568dcb024a2b7233dc881116a05fc44a45d588da182c2e9c12502950b5e1898509059e0b342ea85d3072a0e7416b88ec86df0dbc6e4893a8ba7166c33d83130bae174c1918dc908391a2e2cd832285af0b5c050467b871e0c4a186cbb117760c345e3435385a20b341a9467990ee21fc3ad88848c9b193443245dd90de19ec3fb43138626085c31d438188ea1242189c313093e17741c0867905860eaa33cc38b108a0e0418984130b36125c3bd877d19da33dc1f288451c8a130c25a858f0d1634240a4820906de11cc34d45dd898612f41c085c10626166c1c8839b054239142098845092e1df467b8679126e237c48383e50bba24ea33cc32310890c4e18988450b3619e41c083e50586107419188588d3b244c2b288f08d170c8c49d468988e611d4439467b92463894457464d915219343f74679862618ea326c0c1122918ee16988448bef119c72e426784ce1fd2169c2b105a5179e4538565115d177614b871c8b8f0a5c21844f79036205441e826d052637cc70f40b985a20b3405c846b06e6155427b4585872e10b22c0c4891c9d155e001839710510b4e2ab850905a61a8442688231002214c23a8297091205ac161883085a700a400f82ab0276160416782d3090a18cc20845818052007c09e8801107a206c0978c1a8aaf05942a4c2a51bed14fe22a8297020514e622a82970b31146e3508dfc8a13122428445198ea61e02284c2af059e007c16880250a1114461ad82b88a1316d41c4839d056203a2223c123088d141e3bd8cf11c3d107622a845312010f861e88dc907ca2044426855508de3624244885887a31acc70c8dc90b0611b40b2841d029637640b0867f097a007c28382a1053e14441e8850907c214fc3ae43d18d6638640b2846d083a052c014801707a23aec092451187ca11bc01480170a22000c1e88e89024914463f4888d11c2217c6b488a48a0f1acc2838e188a1317646f445078cba000c1ca882889bb02dc10444cd8b0636b225cc5811b5912a62c1868a894b05fc61343bb85a20b342c283ba8947049471d449d8aaa0dca231c6b31b0d111e16682d308ce3842220c46b0172052a20ec017004a19fc35980c50b06372220bc46d01fa052a1ffc46903410f962368d08877711ac0618372874b1df467b8da084c30984249427388de11cc23a847104e50cae30e832a86f718740d1421788c2085a1b7c9071b52227a189c39305e3000c41442e38c3619c2133c86d019a22b20ecc873019a22c2017c4191079000e00180ff002e0c2400f808d000700bc00181d9061e0b3463f41d9859e3224017c2cd059e000c01682df0612130c25e84b506260c64171854306de129403b80350ca6332c664802f06560bc41b382670b1e0e94663402f8bc206fc18c8313059e0b3420c841b0e0e31740ec8c35005e137c69e822d1d190dbe16682cf000600b4330807685c70b341678003005a177403b402d99860c4c18e83191989000e001836f0bba0b8c016436f859a0b3c03b42e3859e0b34171831186160c445d743678c160dea016c2cf059a00b2001c2cf059a000c1b78d4d06ce2ef21b7c2cf059a000c1b7830b062e0d9c5da43a5898612f425a84c7125223e42b2892c80070dbc16f84c3097a12d416784c700060f8c5cb830b08320bc4494826706f623e42c7892d0aca2eda1bdc2cd05a62afa001c36f06f62f041dd83a512160b5447a800305eb1224161c46b1a11000e1b783bd05aa0b7c48f845112421f5c16682cf1a9a2ef426e8bb316de2dc4161892708e600d420f8bc30ef61e0428485e10e561b3c001854b0a92171a001cd670e9e1d24364800305e90e961bd82cd059e35345de82cf05a6120c1d243bb896a0dec16682cf1a9a2ef426182d304ce0f5c22084650b1e2efc1d2832686f70dbc16f84c3096a0b3c16682d306160dec178826707ae11942c78327176d0dee167836f06160c5c5da8bb9059a0b4c1bd83d708820e9601a840686f70dbc1df883686df0b345c942f185e2247c20b890e86cf194c03b432b859e0b4c5fc432791ea24842b2892285c72eac18b8bb485bf0b44169849d0936113216bc01f002e023215bc77d092d09d60ba81770d8909ce16782d310d237c4439426788c63972130c83d082a20da10bc4811a11084625884b90b25077e02d83d50295077614e856708aa1a0a0e6c54f1a0a163a0ddc637080d069603385e105e635242fd418b8ece12420c4c04d1ac5021e2878086830311543dd416b8aca13da0a7c50f0a3207920a3c293044a0ad41088730820b169419140c1819a0302081c4750f29035614e856709ed030623a84551ac9020623a84f680c70adc288854280a3117c6d14035806e19043268647061201440df853d006a018c04081df03ba317c6348c63184a13741df8275007a34f438787010e060f8c3b48d3b083a0b8c246834f01fe0eaa040c6470c9a) (ReplayFast.packedGroup 6 0x18160bd8015003a05e438c8ecc8c0702340f246019b9a1abc6e4845f002a009c092814b00b620cc357838d072620b441285f785aa321a2f3c60b19f917762428b6a8b9f204c136881e8aa715cc34784450aa5171e31e84c686230c445d545bd9be6054a2ddc58d1c4516b672587468b570d6c12245978832125a2c2c4530205160623882448aff0edc09b840a8007008400d80028aeb0df4206455788ea1d1a295c2971b320aea284c3430b1a2ff4061838b0b8a1db227bc47309e311443658da089c30bdc03f44d38c6617fc25e84c6879310541d784910f620f22070c0b101c236ca265c51906a9131e242869e898711b46e48e19093a2c7225ec5bd0b720b7a25ac253049e3152251cc1904a2304224ecedf15a61a3c2bc82de87db143c2e741f38d9207ca122c4510925019603283ed0e8903de07b8d4e8097012c02d82ef09e21a42001c003048911be0018eb6888f000c303442b80062ca220ec0030e410f960018e4c8453000c11443e1800618021e8c0030f990f3e00185ba8777000c2d5436f80061b6206fc00301bd0d9e0018d4086c7000c2ba4353800616b2199c0030c5d0cae0018dda864f000c6ee43138006185a17ac0031a590bae0018604812b000c04a42df8006132a015c00300550b5e24286330d3d0b4e22a847306250b4622a8104859f1b5c29542cd8a4e1cca130c041182908660a583d907b6012c278836305d5085e09f8cf31cc505fe17f87bc82e305fc0fe40b997e2288a017c17109c200f42bf40258526367a00bc7630eb1000e00182df1089000e00b8413000617dc169885908e600bc012846d01721a442aa884d042e12542288836842f11cc3bd87810f0e33b436786d10d32173415e861d0a461e6a012c02f05a6216423988531a8a0462001c0030bd600bc00b841305a61834309885310b235142398e8b0f7e1f1c67687570d320cac13040038bd612d4263800307ca086430d40038bd6005c24680250006086441b8415042e20f210cc02f002e104c169836710b2214c23984551a563a2a10bc48702d9005e0018823002e0b4c42c4017804a1f7400b880b01d3180c3d940b9804a12e435d401788e6005c05c8811092e1dec676869907ca120c153883d0c4e206a05cc853005311cc22a85c6802f11cc05c80e9002e064c21885a50526133445e40178052005c229821709462f9a10bc473080215542c1858d1b1223f2074c47301d2115420e8d450776030c1a9893303b315546c440b9817203a420e8e2f1a8903a623980e8817311cc74284970ef633c46768e631b3a0f4443640258aae02e440082df004a119c1e7884503b20f942418413073a125c3bd802f10b233b407e8e2d08de213427b8d9d054e20420ecc0b9004a16040ec40b9891602e20ecc1d90826155a0ecc00307221074411868901d3171c4294025873a009206dc5551b59009601282170c76009616f802507ca120c2c2855681730b5c16782d101b60e22012c025005f000c411402582be2114426868910a60a5c0b580b91061007e240869e800705940b0801f03b2000c3fa802f05be211416882cd08d6030c1e783730ff616343fb8455054204143f1401f803e009410c82a101d1086616f884503b21fb422980030fea0b5c16782d105420e243f18489020a1fea0ecc1d905ea0a840ec816100060b5c26184bd096a0b3c2638ad51d2a213416f8845043221cc45880c107c224ea10cc2191021099e3bd849684330b7c4228689005e0b441668d89018612720ecc16105be211400185970d120b5c26184bd096a0b4426382cd05422b541f08e3f083a163c1d584950ef61df46788ced19ee1774215836f088e09fc32682670cfa17ac1608cd5180a25a41df81d9066608645f1426785be211400181610b2e1a2420e84950ef633b42698509064e1054133442b8536368434186810d3a17ac21585f686df000c16f884506de22f22cbc16105ae130c25e84b5059e0b44263848905422b541c443e18d620f82284c5e71159134e49b89070aca24ea1e8c48b07c90dbe45088c305e311cc6ce42c397fe1cd4655419b816e0812001c39d003e12f414f82a11a6a005c00182830a7a2cbc0f34003803e12f414f82a11a6a005c04582c309a612f4261802f0542131c25a82c305be058456a801f053e00a409d82d7059e005c29d8829000600d432c87bd0bb210b41038d5103350b0e00f8017011612f435b829f054234d425a827f03363b1440242738d6237fa017c27308da0f4426184b5005e164c386402f84e60f9416f802f0716120c21682f084e70b0c1b787c70eae0b7c422802f1a8a058424a8497082609ca161c38f05850dbe26184b50b2e0b0c35b82df0a1200bc0b0885b06de21146a28475092a1dec16782d1072a19e429442c385be211401782d30cf60b0c422838b0db6120c21680028cf70b7c42282d3005e059415086fd1062202c426883710b21dcc4084679908a35142378483092a10b43be800319ee1bfa017c1650e0617e42338d09002e009406281611c5a0b7c42286bd083a11bc24a877d19ee216c16f8845083a11bc24a877d19ee1dec6768cf10a12005c25a819d0986165c167801f072a120c37f808d005e1adc380836f0cf2377c0a986c70dce020c5dd8b8b07da19ea363c6c701062f22381c5f9071e119c68482df0d7b211423786bc8e03))) (q (ReplayFast.packedGroup 6 0x16b235dc415086107e609381f88d6b1154295442187661084205461382f605e430946798322081a0ddc3e10cf106a61d9842509060bfc0dd40e583520394111467988ce0bd467e460f8d620f42069c4690d21026602e809901a500c6018860e8ca315bc59e464d8cd600d433846438c163a1a31dc5d70d710d6e1ad87b284bb0a4c12e46178526342a2a9c6a30aa5179e23285e68b9f01043d4457f890e15fa12ac67504a907ee0a081fa84bb09b412e446f877611ba2e0c29d1c1d01ee071807a88470ecc21184e08b231a846e5458d891a14462fc816c899f11544e144a38a22124a21cc58d1b0510ce2c882b8838b05ec31d8c57038a329a166cd011b71023e136822508710166166808f02f2016415182a11d8e10ca13dc4731b11016626782ad0552056c0ae84a30b820b3402c827b0c85170616684c5097e17042368e190a1a173c30b864518f5185e0bd8c57183632bc16182591145128e04785831c05016604784cd03e22314166892f01de22dc4688293115609b415a873119da35ec48d80eb098a12fc2e08adb00b211142348e3e86bf0a4c3ca42cd854a0ac426741f782f600740bc8d6e811f07dc07580150046023c062814902f600740bc808b06da0d7c34886531856195c30b408f89461934328838f071603ac26284bf002a007415882ad02ba17040fb808f0599194633c86510c9a0ab4158827b101d19e6328864d02de128c23481f1055a0aa41588059115519461c784a28c9b05bc2674527852a114402f44cf83e23872264c4751ad1128e0758015003a07dc04581f7094607c4075817b02f205b4158815d099219346158be901da2e345c481c11ca6198432d8e188993220c43d887510fa221c21ac29508a6017a219c84910aa203c67787fc859b05ec0bc82c31d8a21e20f8c0510c0105be0bc82050945016626284bf041e170425b817b02de13240bc86af11a21f6449488c5125e03bc2d28675116e0a4c112826d05761cc43998737051e095438f86e30d9e188431281f103d6225c2e485cb0aaa133c348820b1ace17ac32a8657014a1b5411a8cb918b2016407a427b854609ec21982cd109110ce46a810511b509ee151842f08a21944200855504f623546c488da84f70a8c22886510552182c13d85cf08a610d421982cd057a231c47d88bb0e662ff411285271131194615188cd12220b362368679085e10cc21a845108a60b341788d890faa155436884011d4e0aec14988b2859b0aa407588c90ca2245c48188c10c160a4c1128bfd05760b3444d4679820a2152328c17b002a00740bc860d04860a04330808b1856221a321c2ad101d19062ab80cd0e9517562f885ef095d16f63288643049116463988cf119da16f2196c79d0b4d04ee13682970e121a0207cc17b02f21904135813b0bd60cb40b382810cb6079407c85d5108219e42c882b90e6633dc5a7884e8b7b37d45548db68a031154249427b82f2336209dc4a3103e0cb432082810c0209ec13584c5096e005400e80270a0204ec42085911026205c3fe82b908ea1cc439985bd19ee04bc41c86b5024a20cc6d0884f1c3211b434886ad0882164a35ac3b3084a17741e688548b230a4c14a888a8a03057c196c7db03ef128c40f80eb0c8206fc0bd8015003a05e40fb85910cae191432d865d03ca02341968c07193a329c6578c8709fa14022c8c0eb0c82128c140860102da0ac432082810c02210442a85910c820a04560884f08e6190413582b90e721d5c34fc455092916460fb84c5096e386423686ad0d2237540a541f78c8209ec40b8641050218040a2826b03ee17ac2ea8ac105721ccc67b880710821b7442741f781d6190425182810c0205b4158826b0d6a2b0435d82b90e621ccc6768cf71af61a7c075864109460a04300816d0562051400a8027024a03ac26284b702f6005400e817903ee1af42c841f781d6128c0bc86c70d722f7c6188ca903ee37ec44846c782f6005400e81790d7b14f40f2839f01191aee44d892f12721154710878312060e3c49a46b581d619041408015004e049426284b702f600740bc84011c321ab433085931af2079234fc807109e36a4416469d88aa29ba33cc4a3103d19063208b831d9a0cdc412465988da052a320cb83002a00741848d188b9f173c40b45d5802a009c2ea44b588ea0a740b544a385460a7c33c817904fe090c12084b50d3a05ec25186410cb2073c40144b5803a34ca251c69f096a128c60944b584b212d4623469f98f212d460c469d853e205a07dc17b02f230c407d8c7a8cf30a8c3fe8679054a2152344c2830c0919e6344829f0d3a205c4098675028219e234ec47b02f61f3c3798155018e1a6c160867a8d130a84407467b8b360b0a33cc2250a4e201a32cc27d1d990f76196833507b918be3178b888c9b05ec0bc8bd11702070c5e6463d985e314c0e18b9e8c7705e4618462f838e308a309cc271722070c62346078b1e380a04bcbfb012d1806303826b0c5e180414b82b90e6633dc14b83990c262122300c601109d18be30382bf103d181e0b488130c02213c40f829b0c0e212415d873319ee184e38e86128c2f18144014613871a20b2303c8130c0e058c3fe46078d6a0a6c0bd860710aa11ec09f873119e233b45ab8699024e1874134881704da096462d46078556205c13682b50e6233c470f8dc31071) (q (ReplayFast.packedGroup 6 0xe066e5830707e20e042288441854a234a1c0ce191b9213ac1168e190bd60b2c1628dcb07e20f143b0877d05620c1c1c0891c87df38641f78dc887e30a9446743818702219a0efc6b10d42237200bc307058a0b2400b86a11262114c1f88919080215540ef835487e3114c16282cb0592077c1aa85551b8e0ade2f583c50f62125a0efc751056d005e1a7846d060e372470c8dcb0aaa17ac0ef8321002e0ac41f78867123a11d425b4017869e0c8416282cb0592005c48c43ef89d608b21e1c5af05ad062e23a818a86430c1c125890d08ae23da125c45108a623ba0c5c14105920b2c33984550e161df42804007860e210c003845108a6115441a882f10a2182c2fc8bfd104203a440441318246002e220816c800f0c1c42182c70596001c1f786cd0efe2d92003c00710a204c4005885682630c1c421847107c60b2c164867502621ac4410817d8f2a0a2c3e14131860e210c6e5832080170c1c421847105960b1c15887ff05560f0c40c4007800e2064183884308e20b2c163818b07e204bc12987ff02c2128c4104007898619cc183884308e20b2c164824b02fa12fc256800b000e12ac0a681310dda1ed4314418b860e062c421417d860e05f442144c38ce60c1c42184710c4e2064183884305521ffc25ec2cb059212f225fc7ff097b05043e144a388aa0a5c25144b7858a0b2c1648b7b16f21f0a253c7b3111d05f616382cb08e205f224ec6b915b511be236804b0cb2013c1ea82ef09da371a223c65d0cc61a32190c307058a0b2c16382c90f862de45bf8b7d064210b2183c169060d10862538d470cb11076180808c860f0c1c41043e988fa10821dfc3e91bbd0c1e18383be879f099426a876e860f0c1c1cc884a860f111c22b8835060e10740a0847b079e37344284447858a0c1c33a82c90596107423d81410e561d541aa8555079e214422f86af0d1d0f3e16582c9079d0c1e2158851083a05342e1834f07261abc1798856802f0d5400b83c485e70abc2408dc91c3213ac2308dcd0c6217fc179822d047a0b9422683b90036042c183814b082e3944175442b852e116c16282c90aca365438e441d82c61ffa207c5551b8d0f9636887b287c30a5c15c43d18aca14aa1e7c45b0aca15c21e1c12f07e21dac37d8e1e877f0e3441743bb890e362a10fc145043e04921d4c1910a6a07a218acb550c323552187c31519a60c3c66e431586360c54666435d86ba1e640d34095812a399c68b43a3831a39fa1b7c45b199d00560d4846700290d8e0d4848308ce10941d98407002b0c046068349069600521a9c2c905961c2a199c57700450cc609e80e48657172c3e58db68653114c66741c79746071c62b4327968e2d146f08b3286271ce43ab84730d3d007e354801e85eb189c5f141d18aca0742179c0230b1e17fc6cb42eb8a9e37ba172c4eb037715440114015802a06ea170c0150c1d0b7e00a84bc847b005424e422f802a130a116c01509a508a600a846e83ef005422341c5802a10aa0e1c0150839070600a83e4834b0054582417b802a08a20bcc01507c105be00a83d0827b00541e740ff802a0eea07dc01506dd037e00a80de81f300541b14095802a0d4a048c0150665019e00a832a80cb00541934059802a0c4a01cc01505e900ae00a82ea804f005404a4023802a0b7a00ec02b002b005400e8023037e01640458039004e05e40bd86611855016602c80390cc2009a02cc02302f205ec07f8c2a804f05ec0118179039e00e43298065037e005400e80270486180403380fb01f20aa41558269027a05b40b7853b01220164409416f82f2066c300817b0046073c01c8653037e131425f84b7002a009c2a186b91b8e164c22082e5024903ee160803880cf05ec0118179039e00e4329865f00ca06fc00a801d0c2631bc6138c4718f2024419883290c6a0c2463581c105c2019c69382f280cb05ec0118179039e191c01c4059804605ec0bc86130c7a08b43174039807205bc01181bf03ed00e607d80650072008c0df84bf096e05ec00a802702f206940e28ec500b2196c3328543066204942338d7e834b008c0e28039004606fc0bd801d02f214ec3158ec481f703ec01140658046019407d40f980461b1c40f4065834a03e401c8023037e05ec00e802702f2092c09e8c57038a03ec7628c1b0cb6193c3158329195a32bc1848c910a16178403240f9804603e407d41c1804605ec0bc8c291896070463640f980720aa407c41a5807203e601181bf050a016611e822704d6008c0df817b003a05e46188c57038a3b1401b8cad09be19943158331065232bc64e8309190e32441df81a48073008c0df817b002a00740bc8c071862071407d8ec50072196c3278665195a32bc64e822f0786137c2f085fb0f5e34ec04883090662103c64340238046200c07c81790336081406186890c0a05b414082b1038601643f987eb0ff21f9c1d187e48387200c07c8179040a008c0cd868902da0ac430280c31c0615540e180231081070e4018281038623fc49c88d7117e0e8e22981f18526017a0e1c6b5103d008e0f88023100603e40e184c5096e030c30341c39006360407c4023900603e40bc8167040a05ec00a801d02f2008c1d483a3011a03140f285d9040d061e0c38c5b1866070c5d441d188b614aa0e5c1d1171e30940e58c3e8d8f09bc40b46bd88ea) (ReplayFast.packedGroup 6 0x82e026820a88c7287c2618a2508e613c41ca84d8879b037c1e68066866b1e442178380803700141508491000a006c052816912a213b4527401b800a0a841fe8659066a0ff400284df0d66386423684631bb217e475d8065053e1d0429684a9001f006c0078124866b0ff400284df0d6619640b48e1908da118c6ec86b3053e17e4141853d0e0239fc3378335085913b64d3864113d513ae287822289bf0014150800502d212441fe8951054a0b0456d846d0d1e15542fc81d309d6137c678877b092a114452244eb83a629cc5358d8914ed137e2ab89ea895306d461589bc89230584002c005071a0ff400286af1b9a11bc1c98a3b145e17dc52240139b96004a04ac6ad0b0612a456985ff012900160028a4e830b114c20d82d5092214641ab4005800a0e3c0c243e5852a10c20c2c4df144206141f287870da21ecc4ea44df87fa133400243e5865228ea0c2ce2714a9060e14982bb0e6233b46ef8cf116ae1ccc38f81830bea061430b4257817a00720c1cced1b6e140c3108129030610ac08a84a28463158c0c281fc83070a646768db70a0633c43108e0904ae04a41188183030a12fa1eac46d0d420c4a002ca4f02da29440028a211c4e29544ea8473052a0c841ea435b88a602ac2b4835b1c2a10dc1ac83e50ebd001600284de89c716242bc802289bf293c7138a2114a227ac1fe84e30b76137c14982bb0e6233b41788a5489c70ff42368ea70aaa09ec52a44df96422c6c26dc4530209134e2cf85590b91132e2ab8cf10ef6131623a8e1480c719ac32680630ce10cae2d2832a8987159413d44bf882e122225ec455092a348c6d444b788ea1b4c2ab43fd87fa294a256c5691cc90ff61a983fd095a0e3451d44af88f6074422d82970a5629bc15d856b0ab61cc467686991b6e140c2f08098895b116c295856507322942255c53d0cd102662d386ef091d001e0038098894f001c2ea402f800e00ba006c0070019128e00384da8013001c004448f800e1cb2244c0070e9d11060038d668857001c2574417800e14121fec35302d228821f8c56507fa17241448cfe87df07ac2e043df8e9637d21c0c0cd01e21b7c3708cf10ea235f43a34353949e0e041a98a5314420a5c22a82b100be29521eac2ad13d50f361a58e32870f02ac732438182c20d4a1b8c29b02d50d4e1a9816c86df001c14e8455092a0c8c3bd877d19da33dc6ef83df0d06178428184d70aba1e2a1b2c2970d790d4e527835306ca0abc52a436592a2294c4d380c113d50d4e527895106ca0a841a9845506de27ac6778a5086df29ac0828a7286cb0a844a88365134e27ac7318cf10ef60e3c1b78a3a86cb254453a8b011cc633c43bd8329071e2d421a9ca75160233bc5b3423588da118a02dc5eb0aaa08d402d8dae84673b64119432199d63672189c63104790c1e33a814119e233b412b813485bf0c4c09f422d845a2c9416f42cb8c6e18b401142c987660f32162c7c91b390a2e2d4855281d31624348405b814a044432c4017816e052a003c3071086001c00b84730cea20d422880e90ffe05844108795092a0a2c02d40e9829a11cc33a88350ffe1144074401790ae005c003801310a105be35082d702de01942a7822e80b70d4c3be404f809e171402d865882f702cc05f801c818b13942718dc680430c0403f4013891211b4350817b1c323724318823d0bfe1824172822d089a0ee401080130216196420b80c4800f005c00388510b22215a003c017000e21442398413037610042aa883b0832209c1c5882f058a0b2422984cb1c2906ee200846707660d8c0d48c0d1bc618b40dd42c787660d8c00a8d5f00fd005e00b82c710ae0ac43ff42c788ea19cc22a80e982820b24165872b1a71005e23984550ce60b2c16484950ef61e1c39586d102821ffc0b0813f1041001e00b83f1000e115416582c90cea11cc3e1828b07021ffc0b087951041001e00380e9107505f633f816c81d3005c1f880e902c21ffc33a817d1bf60e04228883482fb20bc33a8453070103a6428801707e203a4410817d1bf6125c088877d0f0e1d8436882c70a12129a163c2c5059611441e3404f809e0e1c6cd8dc68497372432a8dc682fb11cc33a82c505960b244178453091e1dec3be872b0ea20d542aa8dc91b8e0f5432a8b7681d320841f8801702fa37ec71d865908da11cc33a82c505960b2407484930f861df43c387610da2092c6e385eb078a129a125c2c5058e0dc41b28b7706d62dd20bec01707e211cc33a82cb0592179c125817c81d311441908e3b01d2223a02dc05b1b8d0ade1c2841083171964236874d1b8d005e0038307002e215c0c583ef08820a9422a867305960b2415882b710b90fbe15288d8831721441f7818b07e30c1c421418b8316128c21583f10562370c43544a383160ac43ef839110c10fc6433815f0fe10fbe15880eb05660c1c0b6438185960b2415bc14108ea1f0a0efc3b7026e046c0874017860e0b14165846d002e0e0435081df1262241449283f110e2121c1b0891908a20adc5fe889d06b60fba1b0c3b30c161004212836087e30fc46fd891887e30c1c498847508a212f4146879487030c1c16282cb1c32372c2f583811262246422883c50ec21df41f7c307092e24c21c0ce190bd6372c00b8307058a0b2c1c083ef123a24244798451078a37f43b283e51125))))) (q (q (q (ReplayFast.packedGroup 6 0x1ec193406995b20044092403180620a840134035841213bc1024031804e0a7c2468ed109060c141b980350766119c1b1844d00620d241654035860a009c1b98247054a0da405e8149028a025c01a8e9705fa022404587a901260c04034807f00c20cdc0e68d170ce102260c38e93039100d631680bd004e091c152848d006a07a46de825701120eaa0f4c6370906100c035844d011a0d242a08edd059500d65a480350ce22bd40f440358c3a00d42a089a105ba28da04bc4830cd619bc1a284e515ce186c1fd809686d3009c12382a5091a082410281cd09de163c1a48e3f00221dc41fb836886e70afc013436989c20eaa1a6c4e106610bf65a482fc868b19ac33784490bca3a3a193c4cf05fb0bf44d9431f864626ba189c01d04ae028a187c45508a62bda184c4110c92102203fc4e1083a01fa182c2c1004d0bf64e0810513890b9e687865f0c8e1454575840c848f0584013422d8a6a3b6a0fbc2d70c662b4c1168312832b0a5c0ca41df88d207da0e2c4250766119430585e708022ff46b5413392ee2614082898281d3182407440b5826602d400e4027804e123471341a788da18dc193823c832f15443d441958ef61cec3c3418192c236844ae41738a7606020acc58b0af6008a099c78f0039043e22a8451131d02c67488777067101ee0e581870cca193c20640278162030c01382631c5e38ec2358eb9021e065c3c781c100f60bf41828d7306d215ec1a2837280f702c471d80270186043c246816d090e098c3c781c1032e3ae4717846b06860e2c759844d1ae639a41b3807b1a1a024a087c0270162098c246816d03be037a080c60d17f902c6246816d004e077c0ac83cd021e05240a280b1017a0ab400e80df091a0654180814d07c6069c248840d038a0fe40c684d702e60eac1848c071836324462b81010265071612386450481069e21484d5034d065675c860d1d4e16242bc84e304060b2c1828249088e1032087c3cd02b212340b6802703be121c087814b0886071417380df032a16f41bf841085df171418f42e7885212340cb82e7034d0716087814b088612340b68027079a121c204837f090e052c221840b0812111405182ef06020712177c1951d461914123410f891a05b401381df023e037c0ac810f0852099424683cd004e069e26b83aa821f12340b6802703be047c06f848d02da121c1e68027023e0ab40ac810f032e0bbc0d381c509ae0c042048061039a08220d3c0a308920d341654197832e0812087c46d0a1a133408784291c25043e2368ea70af216241658eb909c619642868487021e112418281c102ba028a0acc4f5004d04de22a84531481009e246816d090e0534013813708d6030c71d84c30a1234840ac84ed071e123435c8343082611341da83b707ea069c6e8858b0af6008c30d84970f0e1b44231830f1cf235d2276c159026e11ac68a4159826e38ec061846b091a05b41e68158898737ec09b430f84d60af209bc48d02da0534013830f026e348415484628923121c6de801d0602102431d806088c713b450343f788860edc2e943cd891a056c0b643bb834e010419c420b8a5e14dc0114137891a1334768846d091a05b41878137041608f41c2c2ff0c6e1032105c487021e0c0417f83270afe102c28c83b509c602f41058658864f18b431f84de826f12340b6830f08de13342368137027214642a88327047a0bfc1d5852f1b1d0c9e246816d026e0c3c09c85190aa211bc266848706620bdc19c85e30ca614bc26f430f884a056c280410f881a178c31f863709bd009e246816d090e009c23580c31c7616ec1a1838f0d72043c15681590f26104c6fd8343024a069c020804d06e60e2c2aa858b0af6125c3be8781089a0dac1658cf70d9e0ed430d8023061e148c33285310a2a061c2678327152a2a646d08a8a864f1a542e68ab2861f19a41358327061b0c3c1864327891a0c9c13d8e3515d905661a184870f26121c0ac8dfb0686069c1b9837f0b1615ec165840c82b337ec1a1844d076a0edc0d383730b1615ec01182ff1d66145c206410f9bf60d0c243813702b204940d3838b00822fec1fb8eb300ee166c191845508a22d02013c10f08aa114c5208027037710940dd410f804e1e9c246816d021e04dc1e6410f804e1e9c23383b3091a05b4243844d06960e14180810f00390e161d984870a160eea087c039021d009e71b848d02da0ab4013820d004e130a106c491143a27dc2318a26804f12340b6848708da11bc2668027026e04e428c80bd0aa21964026820d0b1215e45fd83ab0aa610a43d04027899a12340b68487004e38c415bc50f0d160182013c48d02da11b42438027076e037c05e821f0cb1009e1c2844d08120adc1a480268aa7008c76885e28aa302f4295c0410cb106c618281b10a411466092801d0162196226fc4e31b8d130e26184de8a1f01fc285c411082618745f1450580c201fa198c48d075506461028191066113ee14984fa8a030ecc00a807e84af02c412b44a988a212a2278c48300fe357c20344d79d7203e411dc6370b6205fa07cc0f9045214cc11d42c7884a0b1a1f0c61d06c500266768ddf19e212645a7869507c2178426b8e09001112465a48af115ca124457744ed949a286445c8a6089bf050c50240278c6e192401344c3969207c2254c453169912466d08d23199d) (q (ReplayFast.packedGroup 6 0x2ac0f58e891b9227dc2aa80bc811b02344e640b1809200c40588dc30186114c06d808501c707c474489c881b7114c4ee829501561ecc3ca8733086e1d4406d83588187370c52189d1010a11443218a38816301246e180310162114c06182df010a276a061cdc30186388453040c39b8600c44ee4049806200642468097009102f611282990879025e241816d0756372417b8211045e05741754049891a00c404b8e27166e012419183ab00ae166c17b84290c3a35c420687711c7d02c652182df1481025e24680310032389c241816d07560bdc21485e3012e372470c82110c120b9469f815d1c7d025e2ca8ca9012e114c058835b1c4202145b640b188a602c402f8323052e2b7c2d28ab481632b842b28ae2812f025c3d987310e6633b467b80b1010a068c1f08b4881632d640ee8b5a812f2b4416f8ace811b28744f18dbf144d022e3ca82951281022612180739d7218440114049967e2bcc5638dbf167100de01b8cfa8087070432c403f8092067201bc03f0a55006600c8395091a05b40ae8019091a056c17b842909060c242d982b10a0a110c31f86b90ba21a4200cc48d02da00dc045804301c60cc400c80890126023403981db03ae010412486550ee21032021c08b006e120c19880430612175c03040438032024c241813901120234130804303b606f43cb8249071219546b8408b806e343c180833101130064049853d050201aa01bc037006212340b6808902ba1ab41d584290d42056c28285b31aa634fc31f8dc6811312340b68089072a0ac435c4089891a05b40ae80370662175c246816d090601840ad8308810f192c331840c806f0bdc246816d05620eac356803680d7078c60581e6806f12340b6814d0062005401b820d1a4100de5a484631582017a018c027054200dc035803100e30e540d48483084a0ecc23387a7071e1a940bc83d707b61e1417684e701120f4a018c031004e00dc14f80bd1d7209fc72483831d8203fc75c809701f214b42fe4031848e00c401b8027046a043c0c4819900d625644a1808717c6064c249861d0b361df467b8071040234bc09380c70cf62fb43de4087806e00c41ca803a80e306044b2406b804e1adc01bc027006e01ac036c29f012d0126024804d0cb101ae0138031060a01ac6fe81b5054a030a035c1bf09060c14013803700e20ecc212806d08463574043806b0b9e0f74322808a810f0bdc21282bf030e13d43d380b080e300c401382a5053e00dc087807101260a8c72b85b30c3a015c4ac40718062043c01382a5037e120c03882f70852178c4ac8473057e0724151820b127a0d242948d3880e300c40878027054a06fc2418305006e00ec64e8331068604cc0e48187054611ac274836b010e0e24063807082670c140188027054a00ec64e810f0cca072c1f98133061a0df41bf82c3128506fe0188037127d065e2d2819280e329a40cb406d891a37ec1d54037806e009c182829f0506390403883490852069c11b806c806f0cc401382831d3a00da0dac9870bf225b20cbc96312b604144b34189854a009a0a7c99312ca36e44ca41498c6e1482061c95512b204144a140699c76030c03440bd84fa3a7203fc07f1939027e2328c0c81170cdc3cf81ce80df27044d982f1138901161d9804500d60232022c04500820f62035c06b00de362a036c5410cde0e8c3378671017a13cc73f4031804e00c435885f91bfa3864236846f1b92069c2ff823d0af201b4214820b1a360bec19c8197081901b601380310d6237f426683308063009c018829f071e0e5403682a11d7213d413f82ef01f23a7431b852d0b620bfc04b852080db00c41c780270d6e0a7c0b082a506e60a84045806d037e024c04b81c90a6614b4114862d076a17a42ec8d16812f343c6dd8d93036a147474f408b8766109423381a9181a0d2410c8179028a0f5c5f2820480db0e3c5a4808b0a7a063c1748097011a01b411680bd0826027c0dc89ad133626bc27b89a4812f14f41d481e71a1e02f4209830d012d02f63c682e2813f27a44ef89f309ee27c204bc9f9146e28d427b8a2c811726d44dd89c513860f9c27b408986ee177a03fcba3190e1afc603407b93d2106c4f2407188520a0c7208e710a8239fc27982ca806f0d0c2418e3b08d6063c6fd8793024900c6013803104fe13d475c82a1054a0acc241830502c2392401b80c308d6388c686857b02b213fc16582ff0cd219ac10583ed08263acc06384970ef633c4038842f08aa11440aa8a7080e329a46908999020a26aa01bc48d1da200c4013827f1c9213d45a4816105420a942468037028a090410183ab00e21874165807f1c7900de01884f51692009c13f83051c920a7c0b082a1054a12346868209040a3a5c03d81cd0b1e08fc1a480630ce219ac71f8037066e031c53481c714ce298c0828a6480ff166c18f84b705ba27ca038c2f7004e058401884f516920a8415280711aba16cc03081270b360c7c25b8e6b13e501c604f80710602103203dc02700620a8413f816109ea2d241528e5b0296110c03d834d15ce101474a859b063e12dc27889f280f7120c33784071aba0bfc2a14031804e0a840184069840a00d40c44031806238ec23580c3004e058418282a509060d0c6fd800f00d20e2c226835d076a0fdc6e8804d0af6056461d82ff053e0e246998ebf029e) (ReplayFast.packedGroup 6 0x106c16a806c836b26bc4d682df133d06c61528185135e11cc0b28031127a265c0d881850062265c4d58569127a02ac2398453091a12543be87810ea21b8c36781b4836302ac22984bd135a1acc6e484950aaa1df43a8835906ae0cec04f89a505aa0e544d041a9855e00220c2c009055e12340d8816d036211d40048185145238543c386d10f6627741538a1909f6281c05b8d0d1c0a27120c2c1cb098a1dec6788df516ae1e1c36880eb036211d4004820f0352073415381cf0ad21ecc40e8a0902520b1c1cb8a1f1436001c0c241cf939a272c70482bc839b1e1c36889d90f6628920d4c1cb098a1dec6768ddf0c3a36dc2cd8cf11bea031c0d88009054e088c0d481bd19da377c30e8db70b3633c46fa80c716ae049c0c3817f1a4a138c71e8679004506f61da8dec835313143bd8cf11bea031c0048ced1b6e166c11182a71bbe187424686b9016e066c05681a90982061c16383971a4a088468681d51da906c60e5847508a612340b28031092a06c43be878114be25644ee87510dc61b3c0de41b18396059423a8453091a12540d8877a83972cb40e3c2a1001106fe152816c837b02ac2b481b586b203c42e4833b018e166c71f41b1833a0eaa0d4c0b7041202b42c741799d72010c09e84e3016306cc11140ad816e00d204bcda50cb101b605b82090cb2155408880b0800f02b4003405994da1bca008c60d1d7209cc13f806d00b214f431b8668801300444f381790022002404b8451026e253451c82a502c20ecc52189a3005606a420984f08353398c0d2ccf104cd025e0088179129a002425b81611345004600881a5035206c405589f108a6025a0d8c1a9034a05e40088009036225e20d4c1a502f200c44e341a5801200440bc81a9036a114c25b8161034906d60d4803108a612dc0b08996835306a44ab81b1897a11d40b0893c835300c44a041a59b7e26b20cec2f7030d06664d68da9132d05264ec8da914b903462b2856913b501b6359860d1bfe3a1413f892a802300240688011073a00c475d8dad00ca15f401f85b1033214b417f806d0291066603286370a5a1c040d88420831728dc20d8a4c831312344c540d1802205e4198402b846e0d2c23286a505fe0c0401580d082f3059400440f7946e0b545264011872a10a417b84830bc6002435885f902f20e5c0188ebb08da372470c821100320b94175844d002203dc1fb418799da33c4241852916ae377c22581f8830312dc4d5417982c200220a9c1fd005e0d5a0a3c4250a01009e2388026822f10542c040959d0a025207cc0310035036e35383c2818709b40a3402788a20f2200cc065045d003622883e4801300641f1800d004e036c061830f0011038e2b28694801327c44f9899908e60c8c53484950ef61df43c38cf119ee1b440a9805d0011030e06d8027001a038c23a89e713e6114c24a8a690646015c3bd8787018e166c30e8cf10da2054c09380c303e2277a061c46d1d723a9c3d980c3138d038e01380191331036e01389e281a300e40c540c382fe138a019c2db05b212fa013c00d003200cc013845308a204dc045c1bb1471009e045847514d212dc29f8495018e1dec3c38cf10da2054c3d98127004e29844ab89db020a29740f88397140a13d417784d6804f022c23a84950f0e1b443d98027099a038c4ee402788ea12543bd8cf102a6049c3c386d10f66030c01380db01a2290a06dc48308ea12543bd8cf102a6049c53480c7020a0adc0f882ff14063ae430684de81a312543c386d10f66030c3be87610ea21e5423681a7016e06ec14985b30cb229345038a3702220b5420d8ea7078e1554723408b811626ba061c9d9020a277205eca4d072e0b5451b408b88e6041424a89ab0f0e1b443d980bd132d00ce0068019143a28a44cf8453020a12dc512839d129100360458033001a030c29f8a408187022c0068033018614fc067c2ab142d030e23a8453092a1dec6788153024e177431987870da214fc09385b309f628145258a3505de0b5415e8253190902f61ce80268117022c35080db0c6216e411740338032268c00680190066370c4d689ab0093159435a4033801a00640248033011716d414586a3090a05e42634033932e26ac3d980bd0e6d00364f180f9166e0064006803112be11d425b80c312f9003615580f9166e060423a8a69092a0344067877b19e2054c50e8033073a0032019c4750115003659b812708ea12543be87610ea220745138a09144a04a42b2837113ee02dc7168a1f0c6616cc50d84d905aa06141aa843b078e00cc08b86e90019060600c899e81f3121407c85b50d460a2c6ad81798b8e069207cc0190092267c5128475143a273470a8781017b1b3c05e859b01b71a8416b40498d4207da00cc01901f2057c0188049061e27c415880db15f2388455b404982be00c407c8049056205e409f82df0e662774521871107dd05e616f89588093057c01880f9003204dc4ab89db009202141558a6082731e0c35a856513a104ce1cb8a32812f12f46d4856f086e35da045ca1d144e12f44e640198552057c01880f9091a0064024813308e6025c3218987011504ce0af80490562256207cc15f12920aa402440db810a271a061c97f097a25ba05ec5690b9102c672383c6811b0a640ff40498092370c0588019006227345148675011a287450489e308a6))) (q (ReplayFast.packedGroup 6 0x11ec149847f072633d415d844d139e031c399806105aa1d4401b835701da2ec200fc2950f661cc439987110ea2007c49e89a501560e4c1ab82d51341007e1078393054e001c4a38a0f141602ac736400799da377c6db850319e22d5c6fa805d0c4204a4183817503da054c0558006803b000400f8025003a28944e089ef00a2280c1388293056a1cc4678816702c60f544aa89ab1cc6297a012c01f0002117c00e8a3f144a27bc02886af01d2365c3058a030d1e08f452482930aaa15e4298845702ce058c4aa89ab07aa297c73186f319e21d4439882b504d609b423f8393142a28cc04881af05aa19bc1348355084e0cec086401d803e0004357801d13ce059c0b1894d13460f546778a42803f00041cd801f004a28fc51289c112aa01446cb860b14062924138846f072628cc049808305aa01fc5d24025803e000422f80510d5e1a3c00e8555143a26e44fd80250e6e1b3c1c985251455007e1cd800108be012c51f8d970c1601140c7845f0d5e08f429881ab1b2e182c524868f1dbe007c1c9813d146601e407282d5040601ac223802c80970004157845f02c60144357801d047a287452189a313f606ac1538293141a09b421940459d82012c01a401f8b1219e200ec01d00020e4c00f402d80fa196427f81910a6230ec016401f88be058c3478555008a007a03fc2a7050901166e5846f08be08f42df847f1b9601440b3868d093e01140a2821f09fe042c0d5844d06f2088a022cdcb008901f62df851f06fe088a03cc5bf0a6206ac0728602803f01dc0b3816308be127c24d8c9d003e11bc64380f705aa0c5c4f4832b1349007e347857903861e9c00f8785190d01de4f28a37134211ec6c44045990e3274603807f078200dc516830b192100b60db802d062100be1c980f6803f327418c830b062e2e8c6488ca7008a0c0c289401d87aa000600e82c10001007600e8adb12a60594000401d82d2000200ac0cd0669000600a800114b20aac52e8a27073600bc4ab8a41003a276c06880ab1cca0abc4f8401d942e0abc4f88957019a00743988cf11c3e054400f8a52803b27c4354863112ae0e4c066814d09f6381415e8a05138609ac0c68077014a1e4423c8a53011216e400e4077946a1184520814b1c5a099452582d518062c0c24f837f00ed0006000807914ae074451e4079802a00041cd82ab00fa25340e68297141a0aec3988cf11c3e28ec15789e7019a01e203ec1d112aa071414b82af13de04fc06685ad0e6211e46788a5100f3054400fc4270c6600740938574800300545118167143a0aac39e8a09144a25242b2845b055e278c066838107e202942cd859f0b461dbc088800119e2387c510801d8c66007a000c0a7015202942b2845b103a1b7c3d187bf01e6173438e8ecf0cfa0004268828713ee38b450f85ed0912105c1d8812902a2041c37a4015802a28a45218a5f03a2298200ac1b5002a29640b3801d005e255c67782a713e10076513801d005f058c4d6401d92ae290450b847b15fe006c00e89db01a202ac3d98d1307be1cc439985a10b3a032c0648cf119da1c443a88b571bbe07f41ab81290c4200ba00ec47f19de27c45208a1701c201f46788ced030e2d5c6ef82f70602049c30e8259146a0fa452583cf084e0b5470b83b7003a063c250807880fb1b7c39887a31c0a13ec15e89c3140a09ac0c68d0d040e02942aa80f50b9a01f42918e06802b06d40e380151446072c39e8a09143a2524071811f139a02ac14e8da90ca233e43df87c5030e1b8c17b80f50636286a08fca1d1412038c4a48cef13c611ec2b2845b01c2073c3aa87bf1d9e19f44fb811f0fa61be45ab8df5024e04a409680c701921594689859b0b421674230881d084e051c2828a1f060217b401981c11c720d5a08fc47d08c2377c6db861d0b360d8c50f839314360b541ab8355014a0cec3b78793023e070407d8dc4839f11f45048a1d19e233b40c38b571bea377c17b8301024e0964063861d14360fa42138a1f079e385c22482d5076e0c4c0c78d251c26317a0e5c73d129233bc15389e2802b071c0da81d1147a253409f873119da072c5068d7b0036073409f873119da0a5c23f8675028211ec67a8217060e36dc0c380c90a9a00542138a391c2e11641d6878303e61caa0e5c1cb039b058c4d141cb929a085c15389e6838f071c0b38a22838f06d40e88167147906d651f8a5702ce25540da81c582c626aa0daca5d144a211c10b84ae8363294c5308aff142d038e57f8a2114a2116c14b8e6101c506a60b2801a82f318346ff82790afa15cc49580910955039e0d580e682472cec71640ad824638b435582770629025e3568614811702941a8809680db18346f5402b942a0bc44ba4009835201b40e38a1d148611cc0d880090062274414a82bb0e621ce46768757034618743ca849708a2104c2418a39076600ac203400980da290c0d8800908a2022a004c06d0362071c50e800901ba06d414a829313a227ec05b80ad01c211b40bc8ea6836b002403681c7143a0ab408189a2836301b452081c705be2872058c4550f05010e75c8043004604f40584185852a0a4c55d40858d621432036c009055a06140d8899f08a600240368031132e021415789ae80db06a40c281b1036a267c4d7847308a612543be87870ea21d8436883970f6626844cb81c5134a) (q (ReplayFast.packedGroup 6 0x38ec71782bd0222292c13580071cb2009a038c4511c5e292a02dc05b0562298405889dc80b711cc16f832100ab0a544ed405188e604146c4832108a2155414a8401157900560288015140627bc52e82b300aa28fc0048453000a0ac452f80570c4e0aa450a40558c1a0acc234810101a606844ec855514be1ecc73284730e621ce40528ced0eae122c0a58e2d04c61a6c08d8a490b36037c08b82451d66001417b8188802b005474482b3097200244fd800508a611c43ca8295099a272200ac2b114c20aa41c78009026e005402b40518552014416f82b114bd01461588051052e115402f8a1880a30ac422a8051028627ca028c05504d609bc02880770d3a00a42f5841300b601c203bc0f90c4e11da038c9b1027e14f4398866d19da0dea02dc26b052e19dc339848d0f6607ac3988ced1af6068c1a9861d04a20934336866b026a0b9c5b94055852e115415c87390eae333c028c05113ba014e5f980f880a325646df838f1485012e5e984571b6a31ac15e8351077a10fa022c3910001010e2c381de807f11b46d8803e807b1ab40bc40378d0e24aa017c033078d004e3508012805b1bc470f402582ea05dc09a401d8ade36a438987c48033278431389ea802b285c3138a52800f270c1378a168003001c1cc8000800f001c150800702c228f400c8a5908b619cc4f68007000200544d48141003a254c07780cd14020a6c1528a5b1cc61bcc37b86f519ee1b8c39186b7053e284c11286c5004a01c452385f30d0a155410480a501e1009650989a9149e2c2c31381570426097a00ec39d000100660038001046a005600a82a1000d005600a89a902c2001a00ac9d713da001c00a829903d60a7c5098225054a296c1488b22802b28040778b22800f28f40008a23002a00745098007012a0abc52c8a5b00320ab44d44019852e116c0fa883f1cc21a5474585550ab6006450080ef041202dc4a94019852e083c13684fb08661cc40cf8cf1060e09746fa809b0c4a1b0c2534007803a284c00a8a23147a00044eb80070032009452c8da91a0e13ea012c26d02be254c0558e0b0e661c440328dad0aaa05c407389be803f0a54192401d854e00565118a3d000227b400a8a59003a0aa44f68a130562296c00c829708b609b411284fb02761cc42f98ced051e291c6bd861d06c6293a00eca2313da007400f8019940203bc00c401f942626a400f8a5b1c1a13ec57f8da10e62293c52384250591007e3398a131352030c6e18b0a803b26a451189ed0556296c10b8019873a254a00aca23147a0004003801d1426006400a829504da089470587331b5a3a1c388871f00b5007651184cd0d5a05e44eb8a01052a07ac0328dad0c86057c25d84b10a5a18e42aa8a4712a602ac71487150e2203fc39787331cda0ad4518827105f206bc4df4019899a275a00ace891401001e59580018002005400386b104b5001e00a8a3d14ae0004511800712a605b40778a0105260ac452d82bb0e661cdc38887510dc61b3c00c89d7003a0ab44f6401d85260ac452d82bb0e6e1b3c399871f0e6233b441f85a51a22134c34b85c90b96293c30e85550ac213f40dd8dc70496291c2f5857f0552284c136822504aa1884047823303de10ac08a811304ae014c25140198ad202ac2e485cd02e20d5c0fe823101e203d42d0803d063601541674007802a295c000800702be288c4d483d514b611b407480b7002e00644f680e101ba0a9c0cd8209142601342bc8aff149e120c0d381bb0086087c50083f7021209b4205801d088e31ea00ec4830f260dd4184401988f603a41668db90b4a0c8413587d11cd60a24149871b024e086c500819f049e3a9c5098579012209a2003c15f0002005452b8a3d1446275c00e89a91b92084400c854508da143450082950ad2004c52d81fb0f661cc439987110ea2001a00ec2950d42296c0af82bb13521cc4399847b19da1c443a883210d361674003c9ed0ad2001c1538a12802b05a4000801d002a28940288a030d5e276451f845f1b9a365c6e48a490bd617fc2aa821105ca007c0b38954803f115c14a80ab08fe0e4c2268a33075a0b541ab87590ebe1d8c36887170796009415a4015803e00b450e89e3139a15a401782b1133e059c4a480ab002900be4f181eb1452058c4cf821d02ce2522016c01f005a27444f3805113f600bc52182ab141a09b4705873119e20aac50686af02c637244d1821102de387c51d402f83d60a5419085a50f6611ec39889a304aa0aa4506402d803e00b44e386af02c6265c0b3839312820bcc67789dc805b1abc00f845f02c637346cb8dc908de18242ff82110b260b942a7802d090205bc22683b9021619640b38e1a805b059c1c9856900ee15a40168cab190e169416a89e8805b27cc1c38958803f007c4e6839b12922874055856908be11fc3578dcd1b2e0e4c6e48a1f0bd617fc50d821108ae0b541728357089a1d643af8751075a1d8c37287a5005a0f1200fc01f073625344e88051030a27ec41586af02c637346cb8dc9055e268c51c86091486164c23d854519ea03240658183054e2832016c0f5063a173200fc167003d009611581fc803f1abc6e48555055e373400f89dd12b21ecc05587330ea200bc1ab401f8d5e37246cb86090b26153c2a282110bfe0b942aa8dcd08de058c028845f003e25044cb89c913a6) (ReplayFast.packedGroup 6 0x2e246801d0016046c131822700063ae4011834301f60bfc241813d07110246246801d0262267c4cb89af0a4e2692006c00d1441023e50689cb1b52285a044c199134501fe00489a7147629444ea84b514a5015606b8347015e028a021c4b10966010a015c9cb1af6277200ec227055a000e001802b0022001c1528165003a0a7c02c81170ef633c46768055133a35ec4d74071882a28e2036ce1f1429016e51b8aff1415016603889a480ab387c2ab8946803b09fc5624003800e2cb4001400d94122bfc5144003805600440038003001a0074246812300aa016452e802f149101661f18059082a2fbc1b28049129e0e4451c40598a72292c2288201032e04bc0678a6080ab11c402c89ad134a0a5c35d401d944a267c513845507c6123409180b90402065c0978a2905562822006c00300560044003800c802f267c70f8a08801b1234091846d001a00745248451022e10541d781b90efa25543b085bb002e28fc08883c705aa04ca00ec48d0246003400e846d0b762a5c753855500aa293426d8a3880ab05042388451022e10541d785990372065c3be828d12b2290c3a887610f86022c05e8356803b11b41f1848d0172287c2288117075e06e43be85bb12921d8450e801702220e5c1e382d5143500362468123135626942288415032e2a5c4d74003805600440038003001a11c4246803700aa016c0988e2d014a01b44ec8a3f003a2972036c1370272276c2568a4080ab11c42288415086214e402a405b9496292405889d2806f28944e680d5144d00364cf8997135602c44d64003952e00ac2388011001a02240568037082a000a01bca4d1492274c1628a1e800709e42368ea70a1a00dc2aa8451022e08046978787024e031c368800300da1ecc02d89dc80db287403f8a28800709e4306824309de000c0368577012209a40d681c102f61e3a044c00d152e1234015800700f201c471680fd02d902165068aff148501e6228841500f101c65078aff149900360158011000e01c423885db001901e6238849304021e1c09786d114121ecc4e5407196aa38b42aa80a5133e39944cb400d933e265c00689a48057021401581a880630e142a1402b80f202240428011000e014404f82a5001237ec0158031096e1154228808f19de2d8a018c071001100ae004809f1bf600ac04d810e80570a9404f803108ea06e4249877b19da053c14f894112b207ac14e83070055027e03e8008813711d40d2874680f30214008800700a20594004807d054a026c04f8031135e26ac03c8996813f29e40828a7a813713d402c40938cfe26b2042c093010a0e74002409380120e3c042c08514a2021400880070126269c04d8a21026e294c1e88a3a813711d43068a971b8e076452a4093810a0e440024085810a0022047c45508a22d82042c00700e70e446fb405988aa1144538402f852e115420a85988023277c017800700b2266415289f3002227ac57f805e80230a944f986b7001200444f883a708ea20342e1803106de271a02cc99900b200244f389eb08ea38543bd8cf11c3e017e14f89e080b301f44cc82a513e60e444f8845508ea026c01882dd053e0062017c0071332278c0178e8913e2021402c89f3071e024a02cc9e31d1227c40428999091a0aac4f0805f09ea38b4098816d13d6279c05b8e1f00b2271a02fc6a70826017c03d863301b60b5c29d85a900e6199a042c29708aa16644cc402f800e2664017808f13e60214049c00913d6017c57f8dd713c10216003802f091a04c404283a100f5023e017841313de266423a89e3091a2a5c4f8809308aa0a5c369816b093205544f38127018e098c0988e3b00be01ec08d86331cde02d2017c9ef133211d40a0880d013e2a5c4f98675011e00244f389eb08a6385457f8201032634bc5f1877d13c2017409585a10b3a0fac30f876100da375c3e1811113d20cfc017408f9332027c23a89e3091a04c408089e90b56023a04fc9e30a7227c204dc9ef138e03544f8409588aa114457e409393de27c405889c6811f1ecc4e34085800e37da03ec4690109001e0b0807d000e278a03ec07d000e05844fb408987220022041c16b13a101f6158815f00f901fe4e686eb144901f6003816100fa28a42368ea71d12155413d8a2480fb05845138a2905a22894513845500a20ff402b86270552282203cc56704f501de1c58a3280e30e2c01d406f882a293202fc9e9082a27aa02dc4731b122762003c15f000d014e22e8a1480a30e3c00440158c4e015a003c015000e01444ef805301f20404154847113ce278470a877b19da35ec15889f280a7250c159848d138e389c14a835b13e6279c02f87b308a21cc41a189e919da027c6eb801903450146028800707aa001c028801500a6281c082827b08a2155420089fc80a703e423885c30c1a040415480531486286470a877b0f0e33b436882bd1c0a09ac6c6806e80a7041413d844f0aaa3a9a028c007002a0acc2468e2700a60144503405385661834029805b08e2001202dc40f04f6277414a8e650f2a02942288e2d1499014e3068009090e0ac423480d306c2155413d89dd0f66009e39c87570716062c24b4007802a001c4f880b100a6271a003c007140a11543c18bf301f22722003c05b01f22fcc0038137020a0ac4530400797e611c40388105092a29843c382ab0da2)))) (q (q (ReplayFast.packedGroup 6 0x8043be87c309f215542a5861f00ba032409587510ec2022c00e407180aa132c03881b880db01540198009003619d400184750282253c4a68943128a045c20a83af099a36b40c9877d1a5e1f0c4a08555042a1c443b0808b011900ce02d8a4313e6132c4ac400d801a26ac03c806d00ea00ca03cc033001a01ec4cc83e305e21f4c3ab8497071601e203dc00d00b101b600680591332041422889a480b3016c4d7403380b600344d7899909b6268a00cc2930575003602c89ef01060164019800d003201b41fe8dfb08ea025423584950ef60c8c2cd8a69018e0d0c241819d030e371403d836b0f2605ec0a58c3b1d3101b6036801900ea0032036c00d0032020c02c808508ea125402b8a6906461dec30e859b19e22d5c09380c7091a006c0b6817f05c10066041867500b20044006834f08ea00644f884550536020424a855f0ef600dc03640198b1a020c02c8018811327a401e89f080330064042c45113d100661f1801108ea015c1af8019053e278a041c07d00b300cc02c8cef0106115452e803300b233bc041858d08a22922041c4b7006501fe11b801a80b300cc25b80c108a2016203acdfb0035016602d848d00b21444530405980b62932019c9430066003402c895512a211d46ce87d30eae37ec034c38b0076125a02cc033001a01a44ab82d100b101a64aa84751b3a1f4c3ea87570da2045c4a785bb12821ecc2fc89488067016c4ac400d88ea0504004806900ea004400686730cee115414d83fd092a1dec3be8cf70d021a0c2f885ef0066015c191803704ea140c2a3806d08820dc419640338022016c57c8371160d003603e89e70012006c194877b19e22d5c2298a690192032c19180570a06004433a84750282187c01b812b07d61f0c19e89f1101a0d7c23680630d6217e434689e90bd600cc006407d80b627ca03ac4cb00ea33bc51f40758996016c52140699286016c4ac895509b6253202dc01705621522005c00b139227ec4cd84c91289016622a818112a900be0178944802f0e44009c165002601a40a68059143a11d470a877b19e2005c155805a802701a423a801300ea012c0058119140901d6009806908ea0a4c02587948027004c02dc0690016016c5218a2900ea281a02dc07d00d2016457f8a09054e016a03ec0690016002403e89fb14760a4c15d87310e7200dc574407d80d2016c005800900fa27fc57f82a713e901f603480758526161202dc069001611d402d8a431452281c229835e80b701a40058475073a018c02d89e713f628fc039c2930641016e005806908a601cc26d805b140501ce229806908ea0d7c008406982ca002c0af899b133e0a4c00489a708e2268c229879480c728744f184db1449016e1498102801b105400640598012288202ace370001014e31681bc809704dc0004003844e000a024c3bb024900f61d28116803f19d420c801e806f33c467683bf16ad00d613884a4805b1c4473d8dac804735ec67484fa803f0b4c2b6806c803b00cc1ab400d88a2045c1d787b68017089c00182a7005e002c1138003003a12340118037003e36141578009026e074c09184dd0aaa00b400681b11bc20a5c34187bf0f8e33c467687570932124c3608ddf00dd00b600489a700e600b200fc22700060abc01b8023001600bc00e801f0012074c05b8d0d0412155401a8043001a06c414b8de102d6014a01ac9a3135626b4024899e803f123401b80230d72002c1138003005e02ec02a8d0d041200d42bd8e2f08d638ec1d0806909fe070403180d9085a3ae4165801f02b100de0058227000600bc21c8023003a1234157860d016e3954091819b08de371c68686591c6e15540888239006e016420a8117075e1df43b083c7005a010c16a839700b500de00481d3134e28ec5108a1114aa29144de81410cea09bc025402f803a089c001848d054205b2016c9af05ea267200fc669036613aa005c22700060abc0178dd7001600bc04b822700060a8401b8009003a00f4209801f083201d40d88043001a016c03e89dd143200b46d4407d82e6002a03ac089135e3ad44ce401f8012269c51d8a5514a6007c510403d806e002c0178097026e002400e81d300fa124c4d78a550a0e2862017c22700060abc01b800b1c6e002400e822700060a8403a89af145229540378a4d005e0804530812f007a286203ac00b044e000c15080370012007471b848d00fa02e47448bef054e0024039804300ea007e4ea801f142101f6005822700060a8401b8009003a074c249877d19ee3a2404482a7001a023c0ca81b080f3269c20c89a080df01bc52a4075882a0162039c9a5082a269a036c14109261dec678877d03262f8c6fa8b5704ea151c281861f07d6123c3e1809d068100de1c7800a805712340be400b803a002c015802300fe01cc01b8a3f135628940a4802f0f7e29246788dd700d900de00e800b0056008c039807f08e204dc01b82970f06020a039c07f08e204dc4ed8075144d00ae00e80730047089c15080028017089c001801d0542002c54b82a70012074c0118009001a010c70a877b0f0e33b436887b300562752021c009010a28ea011c9a3133e265c21a89ae8017183400e8227000612341ff807d0086034c2bb82a702620244005802314aa01e452640238046275457f89ca804700343d987390eae0e44002811700b1) (q (ReplayFast.packedGroup 5 0x2a82003c00301dd00166f98e248007000c156800501d61234003816c800b005c00280078542000a002c9490012255c22a800701f225043c1800512a900264a4800701f225444a080090f661ce40dd875700d1001e4a4805b12b200bc0118947054e000a002c05112a1000e006800302c20014001815f000e278c14981f10576114c228873913ce27a43ab834300fe0e2c2cb89e4800b000c0b0800500060044075800d08e6001c005801b1bf6004c149832105761ce43ab838b071e292420f8a328027287c1c78451020a2892005c00500060034239800700160a4c19082bb0e721d5c2cb838f00ed002e1c78a2507160bc450d800b0fa500160018011001a001c0098455055211cc1af80eb0012001400a8a088027000c003800d0022004c239801f004a190c025801c804b11cc02a8027144e287424a80251399009e02a835e803f000c009800d000e007c266804a803f11cc266801d86be289a009c00d08e6000c003806305260c841af8453147d00460088003000e004c14d800d08e6057c4a4832112aa007400d80091bf60e5401d8028803b000c0af800d000e008c15489468027000c0b0800302be007400980510035007600684730006001c00b801312ae0e3c4a482930c86253c02a86ba802700342398003000e2524039895480230584001400d8006007402d801302be001c1a1801100fe0a4c1c5800d0575004e02d8003000e004c004801b08e2290c229835f1a3d007600e8003000e016c0088293004e0aea00ec05b0026002400d84710952000c00380110526016c03784308023053402d8d208007005c001400d8e7228dc005c7570b2d000e0018999001600340018011003a007c1c789a31b7e265a005c00d0006004400e800b012637da005c01f1346002c4d68997065200960f580ab053200b43be401f81f2007c22a838f13460ca402b87870c4e1b444ce813f053e267a00fc4cd135900760018058802324f4001c02b000600340198037003a004423a85c300fa00941a7839f13e2115414d89e5003e271a01bc00d0066123407c803d15fe017c0b6402580220c3c4f389f106520a6c33a847502821dec3be8ced006e009467b869b0d320b4c34086230c3e151c2f880988067000c00e800d00b637dc14f803309960e3c0214033801a37dc14f838f00662bfc4a3403d871e00ca015c0030c86003200ec01b1bf60022001c00d003a000c1c7800907fa00ac04480108057002403883fc80070074006838f00120ff4001894f128a00f44ab401d803a00ac006401d801211d40a0800d00360154019867500da01c44f389e9101a0ca420a83af00ca36b4191805714d2) (ReplayFast.packedGroup 4 0x3ac158804900120bfc0068039005e00cc32b80531b8e00f41d5400d805a0ab415480091a1e011407580430042003c0248d47006207240064031805a0ab415480091a1e011407580430042003c024806a805b0ab415480091a1e0bfc02280eb0086008400780491a8e0ac40b0815b005a00bc01986530cbe198402980c509be00c401f81e080130114004803b005e197c323815b081900ee004802d808a03ac0218021001e01246a382a902c214f4142802d02ba05147294009808a0ac40b08009007200ca004c15b008a0024017806502ba08ea004c0530042012402782b1055a058402280eb0086121c3568309010e112c01d8041009a011c0ae80610756354c3b685bb06ce0794004404980860084022848705ee0e54214802f02b60c2420683b70c8e012201cc38f00010026050800880431094090811d01be05141d9815b1b66008401c40458006002a021c003000d00f62c3833280770ecc1db8124800f001c0054037871a000201ac007003d000e00180448067000c24e402f80062b6a016c0030b6d00ae00189a88053000c4eb4027800627b2012c003148d008e0018a22803f000c500401d8006293a00bc003142500560018a5a8027000c52b401180062962006c003137d002e00189528003000c000400980062cc45648b15006a))) (q (ReplayFast.packedGroup 3 0x2c00e80030072001c0b0802b19de2bfc01382a7002d001e01b8012800b00dc001c01f002a006c015801d004200a415780270006002c00c8011053a0a940118007000a0aac0074021802a007c000851b0022006c00e802b054a0aac01180171c3e33c4398813e803f0ac400ac001071a005200dc037001a000c0df401980721a84017400f802e09b400f400980120ab40134009801600e40178023000e007c00c873119da002435080148013004c688800900350036000838f001305840228009056200ca004c0090cb211b4022802f090e00041a180b3017e1e4c033817b06020db41258dc70c7e1032004c161008a) (q (ReplayFast.packedGroup 1 0x440018001000a0034015847b1bf600946d087bf19da36741508026800f008c01782b3000e1ae43498004800f0acc0758009065d000e0008391006e) (ReplayFast.packedGroup 0 0xdc0228039000e00d401780130d62))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok22231 : (runProg 6 (evenMask 217) (s22231,get4 s22231 0) p22231).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H1_R1_H3_R1_H2_R1.H4 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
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
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z251 := (m.upC 5 0 [4, 7, 37] (by decide))
  have Z260 := (m.upC 5 0 [7, 1, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z266 := (m.upC 5 0 [1, 21, 37] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z895 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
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
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1050 := (m.upC 20 0 [21, 28, 4] (by decide))
  have Z1056 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1332 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1364 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1386 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1439 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1441 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1443 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1448 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1454 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1457 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1469 := (m.upC 28 0 [29, 24] (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
  have Z1471 := (m.upC 28 0 [29, 12] (by decide))
  have Z1472 := (m.upC 28 0 [29, 60] (by decide))
  have Z1477 := (m.upC 28 0 [24, 20] (by decide))
  have Z1483 := (m.lowC 28 0 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1489 := (m.upC 28 1 [30, 24] (by decide))
  have Z1490 := (m.upC 28 1 [30, 20] (by decide))
  have Z1491 := (m.upC 28 1 [30, 12] (by decide))
  have Z1492 := (m.upC 28 1 [30, 60] (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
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
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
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
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1880 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2008 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2011 := (m.upC 38 1 [39, 46, 54] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2063 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2090 := (m.upC 40 0 [41, 44, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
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
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2265 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2305 := (m.upC 44 0 [46, 12] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2310 := (m.upC 44 0 [36, 12] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2313 := (m.upC 44 1 [45, 46] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2318 := (m.upC 44 1 [46, 40] (by decide))
  have Z2319 := (m.upC 44 1 [46, 36] (by decide))
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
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
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2423 := (m.upC 46 1 [44, 38, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2494 := (m.upC 48 0 [49, 16] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
  have Z2502 := (m.upC 48 0 [56, 32] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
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
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2615 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2687 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2693 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2694 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2737 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2745 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2746 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2747 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2751 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2752 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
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
  have Z2791 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2792 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2794 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2829 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2874 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2880 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2883 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2964 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2966 := (m.upC 57 0 [49, 41, 25] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2969 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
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
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3017 := (m.upC 58 0 [62, 50, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3021 := (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3030 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3034 := (m.upC 58 1 [59, 50, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3079 := (m.upC 59 1 [58, 57, 63] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3081 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3084 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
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
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3405 := (m.bitC 8 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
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
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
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
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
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
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3950 := (m.poolC true [42] [16, 32] 0 1 (by decide))
  have Z3955 := (m.poolC true [47] [16, 32] 1 0 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3983 := (m.poolC true [7, 14] [32] 0 0 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4027 := (m.poolC true [7, 42] [32] 0 0 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 62] [16] 1 0 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
  have Z4055 := (m.poolC true [11, 14] [32] 0 0 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4058 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4063 := (m.poolC true [11, 21] [32] 0 0 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4065 := (m.poolC true [11, 22] [16] 0 0 (by decide))
  have Z4066 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4075 := (m.poolC true [11, 26] [32] 0 0 (by decide))
  have Z4076 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4077 := (m.poolC true [11, 31] [16] 0 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4079 := (m.poolC true [11, 31] [32] 0 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4082 := (m.poolC true [11, 35] [16] 1 0 (by decide))
  have Z4083 := (m.poolC true [11, 35] [32] 0 0 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4085 := (m.poolC true [11, 37] [16] 0 0 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4087 := (m.poolC true [11, 37] [32] 0 0 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4094 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4095 := (m.poolC true [11, 41] [32] 0 0 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4099 := (m.poolC true [11, 42] [32] 0 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4101 := (m.poolC true [11, 47] [16] 0 0 (by decide))
  have Z4102 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4103 := (m.poolC true [11, 47] [32] 0 0 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4105 := (m.poolC true [11, 55] [16] 0 0 (by decide))
  have Z4106 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4107 := (m.poolC true [11, 55] [32] 0 0 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4115 := (m.poolC true [11, 61] [32] 0 0 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4118 := (m.poolC true [11, 62] [16] 1 0 (by decide))
  have Z4119 := (m.poolC true [11, 62] [32] 0 0 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4219 := (m.poolC true [14, 37] [32] 0 0 (by decide))
  have Z4220 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4232 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4239 := (m.poolC true [14, 55] [32] 0 0 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4251 := (m.poolC true [14, 62] [32] 0 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4278 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4280 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [19, 62] [16] 1 0 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4343 := (m.poolC true [21, 41] [32] 0 0 (by decide))
  have Z4346 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4347 := (m.poolC true [21, 42] [32] 0 0 (by decide))
  have Z4348 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4367 := (m.poolC true [21, 62] [32] 0 0 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4372 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4388 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4396 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4448 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4456 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4513 := (m.poolC true [31, 35] [16] 0 0 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4538 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4547 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4550 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4551 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4565 := (m.poolC true [35, 42] [16] 0 0 (by decide))
  have Z4567 := (m.poolC true [35, 42] [32] 0 0 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4585 := (m.poolC true [35, 62] [16] 0 0 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4599 := (m.poolC true [37, 42] [32] 0 0 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4603 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4606 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4608 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4614 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4618 := (m.poolC true [37, 62] [16] 1 0 (by decide))
  have Z4619 := (m.poolC true [37, 62] [32] 0 0 (by decide))
  have Z4620 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4655 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4658 := (m.poolC true [41, 55] [16] 1 0 (by decide))
  have Z4660 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4670 := (m.poolC true [41, 62] [16] 1 0 (by decide))
  have Z4671 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4674 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4675 := (m.poolC true [42, 47] [32] 0 0 (by decide))
  have Z4676 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4691 := (m.poolC true [42, 62] [32] 0 0 (by decide))
  have Z4692 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4707 := (m.poolC true [47, 62] [32] 0 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [55, 62] [16] 1 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z6001 := (m.poolC false [3, 43] [12] 0 0 (by decide))
  have Z6003 := (m.poolC false [3, 43] [60] 0 0 (by decide))
  have Z6401 := (m.poolC false [18, 23] [12] 0 0 (by decide))
  have Z6533 := (m.poolC false [33, 34] [12] 0 0 (by decide))
  have Z6541 := (m.poolC false [33, 43] [12] 0 0 (by decide))
  have Z6565 := (m.poolC false [33, 63] [12] 0 0 (by decide))
  have Z6567 := (m.poolC false [33, 63] [60] 0 0 (by decide))
  have Z6597 := (m.poolC false [34, 63] [12] 0 0 (by decide))
  have Z6649 := (m.poolC false [43, 63] [12] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 58] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 43, 58] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 18, 23] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 57] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 58] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 63] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 23, 58] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 63] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 43, 58] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 58] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 57, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 58] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 33, 58] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 34, 57] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 43, 57] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 43, 58] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 51, 58] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 58, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 54, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 63] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [43, 53, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [43, 57, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  intro h12 h24 h64 h76 h78 h80 h88 h94 h95 h103 h104 h124
  have u12 := negOk (f:=f) (i:=12) (fun eq => h12 ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mp eq))
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := posOk (f:=f) (i:=95) ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mpr h95)
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u1 := Z1
  have u65 := Z2
  have u14 := (R u78 Z671 78)
  have u16 := (R u80 Z777 80)
  have u29 := Z1466
  have u93 := Z1467
  have u89 := (R u95 (R u93 Z1489 93) 95)
  have u85 := (R u95 (R u93 Z1490 93) 95)
  have u77 := (R u95 (R u93 Z1491 93) 95)
  have u125 := (R u95 (R u93 Z1492 93) 95)
  have u31 := (R u95 Z1553 95)
  have u39 := (R u103 Z1977 103)
  have u40 := (R u104 Z2030 104)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u60 := (R u124 Z3052 124)
  have good : Claims4 f s22231 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R (R Z4056 u12 12) u76 76),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R Z1121 u24 24),(R (R Z4986 u12 12) u76 76),(R Z1121 u24 24),(R Z1121 u24 24)⟩,⟨Z2230,(R Z7127 u64 64),Z2230,Z2230⟩,(R u124 Z2975 124)⟩,⟨⟨Z148,Z4292,Z148,Z148⟩,⟨(R u124 Z1454 124),Z5320,(R u124 Z1454 124),(R u124 Z1454 124)⟩,⟨(R u109 Z2411 109),(R (R Z7646 u24 24) u88 88),(R u109 Z2411 109),(R u109 Z2411 109)⟩,(R Z3181 u64 64)⟩,⟨⟨(R u1 Z408 1),Z4616,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R u103 Z1809 103),Z5575,(R u103 Z1809 103),(R u103 Z1809 103)⟩,(R u49 Z2579 49),Z3493⟩,⟨⟨Z895,Z4862,Z895,Z895⟩,⟨(R u104 (R u103 Z2011 103) 104),(R (R Z6719 u24 24) u88 88),(R u104 (R u103 Z2011 103) 104),(R u104 (R u103 Z2011 103) 104)⟩,Z2774,Z3761⟩⟩,⟨⟨⟨(R u65 Z28 65),(R (R Z4079 u12 12) u76 76),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u95 Z1191 95),(R (R Z5006 u12 12) u76 76),(R u95 Z1191 95),(R u95 Z1191 95)⟩,⟨Z2269,(R Z7382 u64 64),Z2269,Z2269⟩,Z3012⟩,⟨⟨(R u65 Z227 65),Z4372,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R u95 (R u93 Z1581 93) 95),Z5377,(R u95 (R u93 Z1581 93) 95),(R u95 (R u93 Z1581 93) 95)⟩,⟨(R u104 (R u80 Z2481 80) 104),(R (R Z7674 u24 24) u88 88),(R u104 (R u80 Z2481 80) 104),(R u104 (R u80 Z2481 80) 104)⟩,(R u124 Z3291 124)⟩,⟨⟨(R u78 Z503 78),Z4680,(R u78 Z503 78),(R u78 Z503 78)⟩,⟨Z1846,Z5642,Z1846,Z1846⟩,Z2626,Z3572⟩,⟨⟨Z941,(R (R Z4927 u12 12) u76 76),Z941,Z941⟩,⟨(R u104 Z2069 104),(R (R Z6827 u24 24) u88 88),(R u104 Z2069 104),(R u104 Z2069 104)⟩,Z2792,Z3823⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R Z4102 u12 12) u76 76),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R (R Z1354 u89 89) u94 94),(R (R Z5027 u12 12) u76 76),(R (R Z1354 u89 89) u94 94),(R (R Z1354 u89 89) u94 94)⟩,⟨(R u109 Z2313 109),(R Z7560 u64 64),(R u109 Z2313 109),(R u109 Z2313 109)⟩,(R u124 Z3080 124)⟩,⟨⟨Z292,Z4466,Z292,Z292⟩,⟨(R u95 (R u80 Z1642 80) 95),Z5441,(R u95 (R u80 Z1642 80) 95),(R u95 (R u80 Z1642 80) 95)⟩,⟨(R u113 Z2515 113),(R Z7731 u64 64),(R u113 Z2515 113),(R u113 Z2515 113)⟩,Z3321⟩,⟨⟨(R u45 (R u29 Z634 29) 45),(R (R Z4736 u12 12) u76 76),(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨(R Z1894 u39 39),Z5772,(R Z1894 u39 39),(R Z1894 u39 39)⟩,(R u124 Z2674 124),Z3633⟩,⟨⟨Z991,(R (R Z4948 u12 12) u76 76),Z991,Z991⟩,⟨Z2151,Z6866,Z2151,Z2151⟩,Z2835,Z3874⟩⟩,⟨⟨⟨(R u1 Z101 1),Z4219,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z1394,(R (R Z5056 u12 12) u76 76),Z1394,Z1394⟩,⟨(R u109 (R u78 Z2359 78) 109),(R Z7604 u64 64),(R u109 (R u78 Z2359 78) 109),(R u109 (R u78 Z2359 78) 109)⟩,(R u124 Z3096 124)⟩,⟨⟨(R u103 Z342 103),Z4556,(R u103 Z342 103),(R u103 Z342 103)⟩,⟨Z1736,Z5505,Z1736,Z1736⟩,⟨(R u49 Z2532 49),(R Z7795 u64 64),(R u49 Z2532 49),(R u49 Z2532 49)⟩,Z3393⟩,⟨⟨(R u80 (R u78 Z806 78) 80),Z4777,(R u80 (R u78 Z806 78) 80),(R u80 (R u78 Z806 78) 80)⟩,⟨Z1956,Z5848,Z1956,Z1956⟩,Z2746,Z3708⟩,⟨⟨(R Z1036 u88 88),(R (R Z4967 u12 12) u76 76),(R Z1036 u88 88),(R Z1036 u88 88)⟩,⟨Z2188,(R Z6991 u64 64),Z2188,Z2188⟩,(R u49 Z2895 49),Z3992⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R (R Z4063 u12 12) u76 76),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R (R (R Z1145 u85 85) u88 88) u94 94),(R (R Z4991 u12 12) u76 76),(R (R (R Z1145 u85 85) u88 88) u94 94),(R (R (R Z1145 u85 85) u88 88) u94 94)⟩,⟨Z2237,(R Z7247 u64 64),Z2237,Z2237⟩,(R u124 Z2983 124)⟩,⟨⟨Z177,Z4312,Z177,Z177⟩,⟨(R u29 Z1470 29),Z5330,(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R u109 (R u103 Z2422 103) 109),(R (R Z7653 u24 24) u88 88),(R u109 (R u103 Z2422 103) 109),(R u109 (R u103 Z2422 103) 109)⟩,(R Z3205 u125 125)⟩,⟨⟨(R u65 Z434 65),Z4651,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1818,Z5588,Z1818,Z1818⟩,(R u49 Z2589 49),Z3517⟩,⟨⟨Z907,Z4874,Z907,Z907⟩,⟨(R u103 Z2029 103),(R (R Z6794 u24 24) u88 88),(R u103 Z2029 103),(R u103 Z2029 103)⟩,Z2778,Z3765⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R Z4084 u12 12) u76 76),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1309,(R (R Z5011 u12 12) u76 76),Z1309,Z1309⟩,⟨(R u124 Z2276 124),(R (R Z7503 u24 24) u88 88),(R u124 Z2276 124),(R u124 Z2276 124)⟩,(R Z3021 u60 60)⟩,⟨⟨Z260,Z4396,Z260,Z260⟩,⟨(R u95 (R u93 Z1591 93) 95),Z5385,(R u95 (R u93 Z1591 93) 95),(R u95 (R u93 Z1591 93) 95)⟩,⟨(R u49 Z2496 49),(R (R (R Z7681 u24 24) u64 64) u88 88),(R u49 Z2496 49),(R u49 Z2496 49)⟩,(R u124 Z3296 124)⟩,⟨⟨Z524,Z4694,Z524,Z524⟩,⟨Z1854,Z5661,Z1854,Z1854⟩,Z2651,Z3589⟩,⟨⟨Z968,(R (R Z4932 u12 12) u76 76),Z968,Z968⟩,⟨(R u104 Z2073 104),(R Z6838 u64 64),(R u104 Z2073 104),(R u104 Z2073 104)⟩,Z2815,Z3830⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z4106 u12 12) u76 76),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R Z1359 u94 94),(R (R Z5038 u12 12) u76 76),(R Z1359 u94 94),(R Z1359 u94 94)⟩,⟨(R u109 Z2319 109),(R (R Z7568 u24 24) u88 88),(R u109 Z2319 109),(R u109 Z2319 109)⟩,(R u124 Z3084 124)⟩,⟨⟨Z302,Z4510,Z302,Z302⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5468,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2519 113),Z7738,(R u113 Z2519 113),(R u113 Z2519 113)⟩,Z3327⟩,⟨⟨(R u80 (R u78 Z712 78) 80),(R (R Z4740 u12 12) u76 76),(R u80 (R u78 Z712 78) 80),(R u80 (R u78 Z712 78) 80)⟩,⟨(R u109 (R u103 Z1911 103) 109),Z5797,(R u109 (R u103 Z1911 103) 109),(R u109 (R u103 Z1911 103) 109)⟩,(R u49 Z2687 49),Z3644⟩,⟨⟨Z998,(R (R Z4953 u12 12) u76 76),Z998,Z998⟩,⟨Z2159,(R Z6877 u64 64),Z2159,Z2159⟩,(R (R (R Z2864 u24 24) u40 40) u64 64),Z3879⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4232,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R Z1410 u89 89),Z5211,(R Z1410 u89 89),(R Z1410 u89 89)⟩,⟨(R u109 Z2363 109),(R Z7631 u64 64),(R u109 Z2363 109),(R u109 Z2363 109)⟩,(R u124 Z3100 124)⟩,⟨⟨Z347,Z4584,Z347,Z347⟩,⟨Z1760,Z5521,Z1760,Z1760⟩,(R u113 Z2552 113),Z3417⟩,⟨⟨(R u80 (R u78 Z819 78) 80),Z4788,(R u80 (R u78 Z819 78) 80),(R u80 (R u78 Z819 78) 80)⟩,⟨(R u104 Z1962 104),Z5864,(R u104 Z1962 104),(R u104 Z1962 104)⟩,Z2750,Z3719⟩,⟨⟨(R Z1041 u88 88),(R (R Z4972 u12 12) u76 76),(R Z1041 u88 88),(R Z1041 u88 88)⟩,⟨Z2199,(R (R Z7083 u24 24) u88 88),Z2199,Z2199⟩,(R (R Z2942 u89 89) u125 125),Z4012⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R Z4068 u12 12) u76 76),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1160,(R (R Z4996 u12 12) u76 76),Z1160,Z1160⟩,⟨Z2241,(R (R Z7320 u24 24) u88 88),Z2241,Z2241⟩,(R u124 Z2987 124)⟩,⟨⟨(R Z191 u76 76),Z4346,(R Z191 u76 76),(R Z191 u76 76)⟩,⟨(R (R u29 Z1483 29) u31 31),Z5361,(R (R u29 Z1483 29) u31 31),(R (R u29 Z1483 29) u31 31)⟩,⟨(R (R Z2457 u16 16) u40 40),(R (R (R Z7659 u24 24) u64 64) u88 88),(R (R Z2457 u16 16) u40 40),(R (R Z2457 u16 16) u40 40)⟩,(R (R Z3209 u94 94) u125 125)⟩,⟨⟨Z459,Z4658,Z459,Z459⟩,⟨Z1826,Z5610,Z1826,Z1826⟩,(R u113 Z2603 113),Z3528⟩,⟨⟨Z922,Z4894,Z922,Z922⟩,⟨(R u104 (R u103 Z2060 103) 104),(R (R Z6818 u24 24) u88 88),(R u104 (R u103 Z2060 103) 104),(R u104 (R u103 Z2060 103) 104)⟩,Z2782,Z3774⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R Z4088 u12 12) u76 76),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1328,(R (R Z5016 u12 12) u76 76),Z1328,Z1328⟩,⟨(R u45 Z2299 45),(R (R (R Z7511 u24 24) u64 64) u88 88),(R u45 Z2299 45),(R u45 Z2299 45)⟩,(R u124 Z3030 124)⟩,⟨⟨(R u78 Z281 78),Z4420,(R u78 Z281 78),(R u78 Z281 78)⟩,⟨(R u95 (R u93 Z1595 93) 95),Z5408,(R u95 (R u93 Z1595 93) 95),(R u95 (R u93 Z1595 93) 95)⟩,⟨(R u113 Z2506 113),Z7688,(R u113 Z2506 113),(R u113 Z2506 113)⟩,(R u124 Z3303 124)⟩,⟨⟨(R Z533 u12 12),Z4707,(R Z533 u12 12),(R Z533 u12 12)⟩,⟨Z1860,Z5712,Z1860,Z1860⟩,(R u124 Z2663 124),Z3614⟩,⟨⟨Z972,(R (R Z4937 u12 12) u76 76),Z972,Z972⟩,⟨(R u45 Z2090 45),(R Z6847 u64 64),(R u45 Z2090 45),(R u45 Z2090 45)⟩,(R u103 Z2819 103),Z3852⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z4115 u12 12) u76 76),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1369,(R (R Z5043 u12 12) u76 76),Z1369,Z1369⟩,⟨(R u45 Z2330 45),(R (R Z7573 u24 24) u88 88),(R u45 Z2330 45),(R u45 Z2330 45)⟩,(R u124 Z3088 124)⟩,⟨⟨Z317,Z4534,Z317,Z317⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5480,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u49 Z2524 49),(R Z7753 u64 64),(R u49 Z2524 49),(R u49 Z2524 49)⟩,Z3339⟩,⟨⟨(R (R Z745 u16 16) u31 31),(R (R Z4745 u12 12) u76 76),(R (R Z745 u16 16) u31 31),(R (R Z745 u16 16) u31 31)⟩,⟨Z1931,Z5805,Z1931,Z1931⟩,(R u113 Z2713 113),Z3665⟩,⟨⟨Z1005,(R (R Z4957 u12 12) u76 76),Z1005,Z1005⟩,⟨Z2178,(R (R Z6959 u24 24) u88 88),Z2178,Z2178⟩,Z2868,Z3884⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4251,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1424,Z5296,Z1424,Z1424⟩,⟨(R u45 Z2383 45),(R (R Z7637 u24 24) u88 88),(R u45 Z2383 45),(R u45 Z2383 45)⟩,(R u124 Z3104 124)⟩,⟨⟨(R (R (R Z377 u16 16) u24 24) u40 40),Z4596,(R (R (R Z377 u16 16) u24 24) u40 40),(R (R (R Z377 u16 16) u24 24) u40 40)⟩,⟨(R Z1788 u39 39),Z5540,(R Z1788 u39 39),(R Z1788 u39 39)⟩,(R u113 Z2556 113),Z3460⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z4811,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1969,Z6003,Z1969,Z1969⟩,Z2756,Z3733⟩,⟨⟨(R u29 Z1057 29),(R (R Z4977 u12 12) u76 76),(R u29 Z1057 29),(R u29 Z1057 29)⟩,⟨Z2211,(R (R Z7108 u24 24) u88 88),Z2211,Z2211⟩,Z2964,Z4027⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R Z4075 u12 12) u76 76),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R (R Z1169 u24 24) u31 31),(R (R Z5001 u12 12) u76 76),(R (R Z1169 u24 24) u31 31),(R (R Z1169 u24 24) u31 31)⟩,⟨Z2247,(R (R Z7341 u24 24) u88 88),Z2247,Z2247⟩,Z2991⟩,⟨⟨(R u1 Z195 1),Z4354,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R u29 Z1505 29),Z5371,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R (R (R Z2461 u16 16) u40 40) u64 64),(R (R Z7670 u24 24) u88 88),(R (R (R Z2461 u16 16) u40 40) u64 64),(R (R (R Z2461 u16 16) u40 40) u64 64)⟩,(R (R Z3234 u31 31) u64 64)⟩,⟨⟨(R Z483 u12 12),Z4671,(R Z483 u12 12),(R Z483 u12 12)⟩,⟨Z1833,Z5616,Z1833,Z1833⟩,(R u113 Z2614 113),Z3536⟩,⟨⟨Z932,(R (R Z4923 u12 12) u76 76),Z932,Z932⟩,⟨(R u104 (R u103 Z2064 103) 104),(R (R Z6823 u24 24) u88 88),(R u104 (R u103 Z2064 103) 104),(R u104 (R u103 Z2064 103) 104)⟩,Z2786,Z3800⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R Z4098 u12 12) u76 76),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1347,(R (R Z5022 u12 12) u76 76),Z1347,Z1347⟩,⟨(R u45 Z2305 45),(R Z7538 u64 64),(R u45 Z2305 45),(R u45 Z2305 45)⟩,(R u124 Z3034 124)⟩,⟨⟨(R u78 Z288 78),Z4452,(R u78 Z288 78),(R u78 Z288 78)⟩,⟨(R (R (R Z1629 u16 16) u31 31) u64 64),Z5433,(R (R (R Z1629 u16 16) u31 31) u64 64),(R (R (R Z1629 u16 16) u31 31) u64 64)⟩,⟨(R u113 Z2511 113),Z7714,(R u113 Z2511 113),(R u113 Z2511 113)⟩,Z3314⟩,⟨⟨Z556,Z4730,Z556,Z556⟩,⟨Z1868,Z5724,Z1868,Z1868⟩,(R u124 Z2669 124),Z3618⟩,⟨⟨Z985,(R (R Z4943 u12 12) u76 76),Z985,Z985⟩,⟨Z2133,Z6853,Z2133,Z2133⟩,(R u103 Z2827 103),Z3861⟩⟩,⟨⟨⟨(R u1 Z91 1),(R (R Z4120 u12 12) u76 76),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1380,(R (R Z5049 u12 12) u76 76),Z1380,Z1380⟩,⟨(R u45 Z2335 45),Z7584,(R u45 Z2335 45),(R u45 Z2335 45)⟩,(R u124 Z3092 124)⟩,⟨⟨Z332,Z4547,Z332,Z332⟩,⟨Z1729,Z5499,Z1729,Z1729⟩,⟨(R u49 Z2528 49),Z7776,(R u49 Z2528 49),(R u49 Z2528 49)⟩,Z3359⟩,⟨⟨(R u80 Z755 80),(R (R Z4750 u12 12) u76 76),(R u80 Z755 80),(R u80 Z755 80)⟩,⟨(R Z1948 u40 40),Z5813,(R Z1948 u40 40),(R Z1948 u40 40)⟩,Z2737,Z3674⟩,⟨⟨Z1019,(R (R Z4962 u12 12) u76 76),Z1019,Z1019⟩,⟨Z2184,(R (R Z6976 u24 24) u88 88),Z2184,Z2184⟩,(R u104 Z2878 104),Z3955⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4258,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u124 Z1443 124),Z5308,(R u124 Z1443 124),(R u124 Z1443 124)⟩,⟨(R u45 Z2395 45),(R (R Z7641 u24 24) u88 88),(R u45 Z2395 45),(R u45 Z2395 45)⟩,Z3175⟩,⟨⟨(R u80 Z390 80),Z4604,(R u80 Z390 80),(R u80 Z390 80)⟩,⟨(R u103 Z1797 103),Z5558,(R u103 Z1797 103),(R u103 Z1797 103)⟩,Z2575,Z3465⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z4824,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u104 (R u103 Z2007 103) 104),(R Z6565 u64 64),(R u104 (R u103 Z2007 103) 104),(R u104 (R u103 Z2007 103) 104)⟩,Z2769,Z3756⟩,⟨⟨(R Z1116 u24 24),(R (R Z4981 u12 12) u76 76),(R Z1116 u24 24),(R Z1116 u24 24)⟩,⟨Z2220,(R (R Z7113 u24 24) u88 88),Z2220,Z2220⟩,(R Z2969 u60 60),Z4046⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),(R (R Z4058 u12 12) u76 76),(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z1140,(R (R Z4987 u12 12) u76 76),Z1140,Z1140⟩,⟨Z2231,(R Z7136 u64 64),Z2231,Z2231⟩,(R u124 Z2976 124)⟩,⟨⟨Z160,Z4294,Z160,Z160⟩,⟨(R u124 Z1457 124),Z5321,(R u124 Z1457 124),(R u124 Z1457 124)⟩,⟨(R u109 (R u103 Z2419 103) 109),(R (R Z7647 u24 24) u88 88),(R u109 (R u103 Z2419 103) 109),(R u109 (R u103 Z2419 103) 109)⟩,(R Z3182 u64 64)⟩,⟨⟨(R u1 Z420 1),Z4618,(R u1 Z420 1),(R u1 Z420 1)⟩,⟨(R u103 Z1810 103),Z5577,(R u103 Z1810 103),(R u103 Z1810 103)⟩,(R u49 Z2586 49),Z3495⟩,⟨⟨Z900,Z4864,Z900,Z900⟩,⟨(R u104 (R u103 Z2013 103) 104),(R (R Z6736 u24 24) u88 88),(R u104 (R u103 Z2013 103) 104),(R u104 (R u103 Z2013 103) 104)⟩,Z2775,Z3762⟩⟩,⟨⟨⟨(R u65 Z29 65),(R (R Z4080 u12 12) u76 76),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R (R Z1197 u85 85) u88 88),(R (R Z5007 u12 12) u76 76),(R (R Z1197 u85 85) u88 88),(R (R Z1197 u85 85) u88 88)⟩,⟨Z2270,(R (R Z7489 u24 24) u88 88),Z2270,Z2270⟩,Z3016⟩,⟨⟨(R (R Z244 u77 77) u85 85),Z4374,(R (R Z244 u77 77) u85 85),(R (R Z244 u77 77) u85 85)⟩,⟨(R u95 (R u93 Z1582 93) 95),Z5378,(R u95 (R u93 Z1582 93) 95),(R u95 (R u93 Z1582 93) 95)⟩,⟨(R u49 Z2490 49),(R (R Z7675 u24 24) u88 88),(R u49 Z2490 49),(R u49 Z2490 49)⟩,Z3292⟩,⟨⟨(R u78 Z504 78),Z4688,(R u78 Z504 78),(R u78 Z504 78)⟩,⟨(R u104 Z1849 104),Z5643,(R u104 Z1849 104),(R u104 Z1849 104)⟩,Z2628,Z3575⟩,⟨⟨Z960,(R (R Z4928 u12 12) u76 76),Z960,Z960⟩,⟨(R u104 Z2070 104),(R (R (R Z6828 u24 24) u64 64) u88 88),(R u104 Z2070 104),(R u104 Z2070 104)⟩,Z2794,Z3826⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R Z4103 u12 12) u76 76),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R (R Z1355 u89 89) u94 94),(R (R Z5028 u12 12) u76 76),(R (R Z1355 u89 89) u94 94),(R (R Z1355 u89 89) u94 94)⟩,⟨(R u109 Z2314 109),(R Z7563 u64 64),(R u109 Z2314 109),(R u109 Z2314 109)⟩,(R u124 Z3081 124)⟩,⟨⟨(R u78 Z293 78),Z4468,(R u78 Z293 78),(R u78 Z293 78)⟩,⟨Z1659,Z5443,Z1659,Z1659⟩,⟨(R u113 Z2516 113),Z7734,(R u113 Z2516 113),(R u113 Z2516 113)⟩,Z3323⟩,⟨⟨(R u45 (R u29 Z637 29) 45),(R (R Z4737 u12 12) u76 76),(R u45 (R u29 Z637 29) 45),(R u45 (R u29 Z637 29) 45)⟩,⟨(R u109 (R u103 Z1899 103) 109),Z5778,(R u109 (R u103 Z1899 103) 109),(R u109 (R u103 Z1899 103) 109)⟩,Z2677,Z3637⟩,⟨⟨Z992,(R (R Z4950 u12 12) u76 76),Z992,Z992⟩,⟨Z2152,Z6867,Z2152,Z2152⟩,Z2840,Z3875⟩⟩,⟨⟨⟨(R u1 Z102 1),Z4220,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨Z1395,Z5194,Z1395,Z1395⟩,⟨(R u109 Z2360 109),(R Z7617 u64 64),(R u109 Z2360 109),(R u109 Z2360 109)⟩,(R u124 Z3097 124)⟩,⟨⟨(R u103 Z344 103),Z4565,(R u103 Z344 103),(R u103 Z344 103)⟩,⟨Z1737,Z5508,Z1737,Z1737⟩,⟨(R u113 Z2549 113),(R Z7826 u64 64),(R u113 Z2549 113),(R u113 Z2549 113)⟩,Z3395⟩,⟨⟨(R u80 (R u78 Z807 78) 80),Z4780,(R u80 (R u78 Z807 78) 80),(R u80 (R u78 Z807 78) 80)⟩,⟨Z1957,Z5852,Z1957,Z1957⟩,Z2747,Z3710⟩,⟨⟨(R Z1037 u88 88),(R (R Z4968 u12 12) u76 76),(R Z1037 u88 88),(R Z1037 u88 88)⟩,⟨Z2189,(R (R Z7041 u24 24) u88 88),Z2189,Z2189⟩,(R u113 Z2921 113),Z3996⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R (R Z4064 u12 12) u76 76),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R (R Z1146 u85 85) u94 94),(R (R Z4992 u12 12) u76 76),(R (R Z1146 u85 85) u94 94),(R (R Z1146 u85 85) u94 94)⟩,⟨Z2238,Z7313,Z2238,Z2238⟩,(R u124 Z2984 124)⟩,⟨⟨(R Z188 u76 76),Z4318,(R Z188 u76 76),(R Z188 u76 76)⟩,⟨(R u29 Z1471 29),Z5341,(R u29 Z1471 29),(R u29 Z1471 29)⟩,⟨(R u109 (R u103 Z2423 103) 109),(R (R Z7654 u24 24) u88 88),(R u109 (R u103 Z2423 103) 109),(R u109 (R u103 Z2423 103) 109)⟩,(R (R Z3206 u94 94) u125 125)⟩,⟨⟨(R u65 Z441 65),Z4652,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1820,Z5593,Z1820,Z1820⟩,(R u49 Z2590 49),Z3524⟩,⟨⟨Z908,Z4875,Z908,Z908⟩,⟨(R u104 (R u103 Z2057 103) 104),(R Z6805 u64 64),(R u104 (R u103 Z2057 103) 104),(R u104 (R u103 Z2057 103) 104)⟩,Z2779,Z3767⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R Z4085 u12 12) u76 76),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1321,(R (R Z5012 u12 12) u76 76),Z1321,Z1321⟩,⟨(R u124 Z2282 124),(R (R Z7506 u24 24) u88 88),(R u124 Z2282 124),(R u124 Z2282 124)⟩,(R Z3023 u60 60)⟩,⟨⟨Z263,Z4402,Z263,Z263⟩,⟨(R u95 (R u93 Z1592 93) 95),Z5397,(R u95 (R u93 Z1592 93) 95),(R u95 (R u93 Z1592 93) 95)⟩,⟨(R u49 Z2497 49),(R (R (R Z7684 u24 24) u64 64) u88 88),(R u49 Z2497 49),(R u49 Z2497 49)⟩,(R u124 Z3297 124)⟩,⟨⟨Z525,Z4696,Z525,Z525⟩,⟨(R u104 Z1856 104),Z5675,(R u104 Z1856 104),(R u104 Z1856 104)⟩,(R Z2652 u60 60),Z3591⟩,⟨⟨Z969,(R (R Z4933 u12 12) u76 76),Z969,Z969⟩,⟨(R u104 Z2082 104),Z6839,(R u104 Z2082 104),(R u104 Z2082 104)⟩,(R u103 Z2816 103),Z3843⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z4107 u12 12) u76 76),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1360,(R (R Z5040 u12 12) u76 76),Z1360,Z1360⟩,⟨(R u109 Z2322 109),(R (R Z7569 u24 24) u88 88),(R u109 Z2322 109),(R u109 Z2322 109)⟩,(R u124 Z3085 124)⟩,⟨⟨Z305,Z4513,Z305,Z305⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5476,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2521 113),Z7739,(R u113 Z2521 113),(R u113 Z2521 113)⟩,Z3331⟩,⟨⟨(R (R u78 (R Z722 u77 77) 78) u94 94),(R (R Z4741 u12 12) u76 76),(R (R u78 (R Z722 u77 77) 78) u94 94),(R (R u78 (R Z722 u77 77) 78) u94 94)⟩,⟨(R u109 (R u103 Z1912 103) 109),Z5800,(R u109 (R u103 Z1912 103) 109),(R u109 (R u103 Z1912 103) 109)⟩,(R u49 Z2693 49),Z3647⟩,⟨⟨Z999,(R (R Z4954 u12 12) u76 76),Z999,Z999⟩,⟨Z2161,(R Z6882 u64 64),Z2161,Z2161⟩,(R (R (R Z2865 u24 24) u40 40) u64 64),Z3880⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4239,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1413,Z5229,Z1413,Z1413⟩,⟨(R u109 (R u78 Z2364 78) 109),(R (R Z7633 u24 24) u88 88),(R u109 (R u78 Z2364 78) 109),(R u109 (R u78 Z2364 78) 109)⟩,(R u124 Z3101 124)⟩,⟨⟨Z353,Z4585,Z353,Z353⟩,⟨Z1761,Z5527,Z1761,Z1761⟩,(R u113 Z2553 113),Z3427⟩,⟨⟨(R u80 Z823 80),Z4794,(R u80 Z823 80),(R u80 Z823 80)⟩,⟨(R u104 Z1963 104),Z5865,(R u104 Z1963 104),(R u104 Z1963 104)⟩,Z2751,Z3724⟩,⟨⟨(R u29 Z1044 29),(R (R Z4973 u12 12) u76 76),(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z2205,(R Z7094 u64 64),Z2205,Z2205⟩,Z2946,Z4014⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z4070 u12 12) u76 76),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1161,(R (R Z4997 u12 12) u76 76),Z1161,Z1161⟩,⟨Z2242,(R (R Z7332 u24 24) u88 88),Z2242,Z2242⟩,(R u124 Z2988 124)⟩,⟨⟨(R Z192 u76 76),Z4347,(R Z192 u76 76),(R Z192 u76 76)⟩,⟨(R u29 Z1501 29),Z5363,(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R (R Z2458 u16 16) u64 64),(R (R Z7667 u24 24) u88 88),(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩,Z3211⟩,⟨⟨Z469,Z4660,Z469,Z469⟩,⟨Z1827,Z5611,Z1827,Z1827⟩,(R u113 Z2604 113),Z3531⟩,⟨⟨Z923,Z4899,Z923,Z923⟩,⟨(R u104 (R u103 Z2061 103) 104),(R (R Z6819 u24 24) u88 88),(R u104 (R u103 Z2061 103) 104),(R u104 (R u103 Z2061 103) 104)⟩,Z2783,Z3793⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R Z4094 u12 12) u76 76),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1329,(R (R Z5017 u12 12) u76 76),Z1329,Z1329⟩,⟨(R u45 Z2300 45),(R Z7521 u64 64),(R u45 Z2300 45),(R u45 Z2300 45)⟩,(R u124 Z3031 124)⟩,⟨⟨(R u78 Z282 78),Z4442,(R u78 Z282 78),(R u78 Z282 78)⟩,⟨Z1606,Z5413,Z1606,Z1606⟩,⟨(R u113 Z2507 113),(R Z7696 u64 64),(R u113 Z2507 113),(R u113 Z2507 113)⟩,Z3305⟩,⟨⟨(R Z534 u12 12),Z4716,(R Z534 u12 12),(R Z534 u12 12)⟩,⟨(R u104 Z1861 104),Z5713,(R u104 Z1861 104),(R u104 Z1861 104)⟩,(R u124 Z2665 124),Z3615⟩,⟨⟨Z981,(R (R Z4938 u12 12) u76 76),Z981,Z981⟩,⟨(R u109 Z2110 109),Z6849,(R u109 Z2110 109),(R u109 Z2110 109)⟩,Z2820,Z3854⟩⟩,⟨⟨⟨Z88,(R (R Z4116 u12 12) u76 76),Z88,Z88⟩,⟨Z1370,(R (R Z5045 u12 12) u76 76),Z1370,Z1370⟩,⟨(R u45 Z2331 45),(R (R Z7575 u24 24) u88 88),(R u45 Z2331 45),(R u45 Z2331 45)⟩,(R u124 Z3089 124)⟩,⟨⟨(R Z323 u39 39),Z4535,(R Z323 u39 39),(R Z323 u39 39)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5489,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u49 Z2525 49),(R Z7758 u64 64),(R u49 Z2525 49),(R u49 Z2525 49)⟩,Z3341⟩,⟨⟨(R (R Z747 u16 16) u31 31),(R (R Z4746 u12 12) u76 76),(R (R Z747 u16 16) u31 31),(R (R Z747 u16 16) u31 31)⟩,⟨Z1943,Z5806,Z1943,Z1943⟩,(R (R Z2731 u85 85) u125 125),Z3668⟩,⟨⟨Z1009,(R (R Z4959 u12 12) u76 76),Z1009,Z1009⟩,⟨Z2180,(R (R Z6971 u24 24) u88 88),Z2180,Z2180⟩,(R u104 Z2869 104),Z3885⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4252,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R (R Z1437 u12 12) u60 60),Z5299,(R (R Z1437 u12 12) u60 60),(R (R Z1437 u12 12) u60 60)⟩,⟨(R u45 Z2385 45),(R (R Z7638 u24 24) u88 88),(R u45 Z2385 45),(R u45 Z2385 45)⟩,(R u45 (R u29 Z3115 29) 45)⟩,⟨⟨(R (R (R Z378 u16 16) u24 24) u40 40),Z4599,(R (R (R Z378 u16 16) u24 24) u40 40),(R (R (R Z378 u16 16) u24 24) u40 40)⟩,⟨Z1789,Z5541,Z1789,Z1789⟩,(R u113 Z2557 113),Z3462⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z4812,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1975,(R (R Z6401 u24 24) u88 88),Z1975,Z1975⟩,Z2762,Z3735⟩,⟨⟨Z1065,(R (R Z4978 u12 12) u76 76),Z1065,Z1065⟩,⟨Z2217,(R (R Z7109 u24 24) u88 88),Z2217,Z2217⟩,Z2965,Z4030⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z4076 u12 12) u76 76),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R (R Z1170 u24 24) u31 31),(R (R Z5002 u12 12) u76 76),(R (R Z1170 u24 24) u31 31),(R (R Z1170 u24 24) u31 31)⟩,⟨Z2253,(R (R (R Z7342 u24 24) u64 64) u88 88),Z2253,Z2253⟩,Z2997⟩,⟨⟨(R u1 Z206 1),Z4366,(R u1 Z206 1),(R u1 Z206 1)⟩,⟨(R u29 Z1507 29),Z5373,(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u104 (R u80 Z2470 80) 104),(R (R Z7671 u24 24) u88 88),(R u104 (R u80 Z2470 80) 104),(R u104 (R u80 Z2470 80) 104)⟩,(R (R Z3235 u31 31) u64 64)⟩,⟨⟨(R u78 Z491 78),Z4674,(R u78 Z491 78),(R u78 Z491 78)⟩,⟨Z1834,Z5619,Z1834,Z1834⟩,(R u113 Z2615 113),Z3540⟩,⟨⟨Z933,(R (R Z4924 u12 12) u76 76),Z933,Z933⟩,⟨(R u104 (R u103 Z2065 103) 104),(R (R Z6824 u24 24) u88 88),(R u104 (R u103 Z2065 103) 104),(R u104 (R u103 Z2065 103) 104)⟩,Z2787,Z3811⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R Z4099 u12 12) u76 76),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1348,(R (R Z5023 u12 12) u76 76),Z1348,Z1348⟩,⟨(R u45 Z2306 45),Z7550,(R u45 Z2306 45),(R u45 Z2306 45)⟩,(R u124 Z3035 124)⟩,⟨⟨Z289,Z4454,Z289,Z289⟩,⟨(R (R (R (R Z1630 u16 16) u24 24) u31 31) u64 64),Z5434,(R (R (R (R Z1630 u16 16) u24 24) u31 31) u64 64),(R (R (R (R Z1630 u16 16) u24 24) u31 31) u64 64)⟩,⟨(R u113 Z2512 113),(R Z7717 u64 64),(R u113 Z2512 113),(R u113 Z2512 113)⟩,Z3317⟩,⟨⟨(R Z559 u76 76),Z4732,(R Z559 u76 76),(R Z559 u76 76)⟩,⟨Z1871,Z5743,Z1871,Z1871⟩,(R u124 Z2671 124),Z3619⟩,⟨⟨Z986,(R (R Z4945 u12 12) u76 76),Z986,Z986⟩,⟨Z2136,(R Z6855 u64 64),Z2136,Z2136⟩,(R u103 Z2829 103),Z3866⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4196,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R Z1381 u31 31),(R (R Z5050 u12 12) u76 76),(R Z1381 u31 31),(R Z1381 u31 31)⟩,⟨(R u45 Z2337 45),(R Z7587 u64 64),(R u45 Z2337 45),(R u45 Z2337 45)⟩,(R u124 Z3093 124)⟩,⟨⟨(R u103 Z335 103),Z4550,(R u103 Z335 103),(R u103 Z335 103)⟩,⟨Z1730,Z5501,Z1730,Z1730⟩,⟨(R u49 Z2529 49),(R Z7781 u64 64),(R u49 Z2529 49),(R u49 Z2529 49)⟩,Z3382⟩,⟨⟨(R u95 (R u80 Z756 80) 95),Z4770,(R u95 (R u80 Z756 80) 95),(R u95 (R u80 Z756 80) 95)⟩,⟨(R Z1950 u40 40),Z5816,(R Z1950 u40 40),(R Z1950 u40 40)⟩,Z2742,Z3675⟩,⟨⟨Z1023,(R (R Z4964 u12 12) u76 76),Z1023,Z1023⟩,⟨Z2185,(R (R Z6978 u24 24) u88 88),Z2185,Z2185⟩,(R u104 Z2880 104),(R (R Z3974 u12 12) u76 76)⟩⟩,⟨⟨⟨Z139,Z4270,Z139,Z139⟩,⟨(R u124 Z1448 124),Z5312,(R u124 Z1448 124),(R u124 Z1448 124)⟩,⟨(R u45 Z2398 45),(R (R (R Z7642 u24 24) u64 64) u88 88),(R u45 Z2398 45),(R u45 Z2398 45)⟩,Z3176⟩,⟨⟨(R u104 Z392 104),Z4606,(R u104 Z392 104),(R u104 Z392 104)⟩,⟨Z1799,Z5567,Z1799,Z1799⟩,(R u49 Z2576 49),Z3467⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z4838,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u104 (R u103 Z2008 103) 104),(R Z6567 u64 64),(R u104 (R u103 Z2008 103) 104),(R u104 (R u103 Z2008 103) 104)⟩,Z2770,Z3758⟩,⟨⟨(R Z1117 u24 24),(R (R Z4982 u12 12) u76 76),(R Z1117 u24 24),(R Z1117 u24 24)⟩,⟨Z2222,(R (R Z7115 u24 24) u88 88),Z2222,Z2222⟩,(R Z2970 u60 60),Z4048⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),(R (R Z4060 u12 12) u76 76),(R u1 Z10 1),(R u1 Z10 1)⟩,⟨(R (R (R Z1142 u85 85) u88 88) u94 94),(R (R Z4989 u12 12) u76 76),(R (R (R Z1142 u85 85) u88 88) u94 94),(R (R (R Z1142 u85 85) u88 88) u94 94)⟩,⟨Z2235,(R Z7166 u64 64),Z2235,Z2235⟩,Z2978⟩,⟨⟨Z164,Z4308,Z164,Z164⟩,⟨(R Z1460 u76 76),Z5322,(R Z1460 u76 76),(R Z1460 u76 76)⟩,⟨(R u109 Z2420 109),(R (R Z7650 u24 24) u88 88),(R u109 Z2420 109),(R u109 Z2420 109)⟩,Z3183⟩,⟨⟨(R u1 Z421 1),Z4619,(R u1 Z421 1),(R u1 Z421 1)⟩,⟨Z1811,Z5579,Z1811,Z1811⟩,(R u49 Z2587 49),Z3498⟩,⟨⟨Z901,Z4867,Z901,Z901⟩,⟨(R u103 Z2016 103),(R (R Z6752 u24 24) u88 88),(R u103 Z2016 103),(R u103 Z2016 103)⟩,Z2776,Z3763⟩⟩,⟨⟨⟨(R u65 Z30 65),(R (R Z4082 u12 12) u76 76),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u29 Z1255 29),(R (R Z5008 u12 12) u76 76),(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨(R u124 Z2271 124),(R Z7500 u64 64),(R u124 Z2271 124),(R u124 Z2271 124)⟩,Z3017⟩,⟨⟨Z247,Z4384,Z247,Z247⟩,⟨(R u95 (R u93 Z1583 93) 95),Z5380,(R u95 (R u93 Z1583 93) 95),(R u95 (R u93 Z1583 93) 95)⟩,⟨(R u49 Z2492 49),(R (R Z7676 u24 24) u88 88),(R u49 Z2492 49),(R u49 Z2492 49)⟩,Z3294⟩,⟨⟨(R Z509 u76 76),Z4691,(R Z509 u76 76),(R Z509 u76 76)⟩,⟨(R u104 Z1850 104),Z5645,(R u104 Z1850 104),(R u104 Z1850 104)⟩,Z2647,Z3581⟩,⟨⟨Z962,(R (R Z4930 u12 12) u76 76),Z962,Z962⟩,⟨(R u104 Z2071 104),Z6829,(R u104 Z2071 104),(R u104 Z2071 104)⟩,Z2796,Z3827⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R Z4104 u12 12) u76 76),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R (R Z1356 u89 89) u94 94),(R (R Z5036 u12 12) u76 76),(R (R Z1356 u89 89) u94 94),(R (R Z1356 u89 89) u94 94)⟩,⟨(R u109 Z2315 109),(R Z7565 u64 64),(R u109 Z2315 109),(R u109 Z2315 109)⟩,(R u124 Z3082 124)⟩,⟨⟨Z296,Z4494,Z296,Z296⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5459,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2517 113),Z7735,(R u113 Z2517 113),(R u113 Z2517 113)⟩,Z3325⟩,⟨⟨(R u80 (R u78 Z708 78) 80),(R (R Z4738 u12 12) u76 76),(R u80 (R u78 Z708 78) 80),(R u80 (R u78 Z708 78) 80)⟩,⟨(R u109 Z1905 109),Z5779,(R u109 Z1905 109),(R u109 Z1905 109)⟩,Z2681,Z3639⟩,⟨⟨Z993,(R (R Z4951 u12 12) u76 76),Z993,Z993⟩,⟨Z2157,(R Z6868 u64 64),Z2157,Z2157⟩,Z2841,Z3877⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4228,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨(R u95 Z1403 95),Z5204,(R u95 Z1403 95),(R u95 Z1403 95)⟩,⟨(R u109 Z2361 109),(R Z7622 u64 64),(R u109 Z2361 109),(R u109 Z2361 109)⟩,(R u124 Z3098 124)⟩,⟨⟨(R u103 Z345 103),Z4567,(R u103 Z345 103),(R u103 Z345 103)⟩,⟨Z1749,Z5510,Z1749,Z1749⟩,⟨(R u113 Z2550 113),(R Z7831 u64 64),(R u113 Z2550 113),(R u113 Z2550 113)⟩,Z3399⟩,⟨⟨(R u80 (R u78 Z817 78) 80),Z4782,(R u80 (R u78 Z817 78) 80),(R u80 (R u78 Z817 78) 80)⟩,⟨Z1960,Z5853,Z1960,Z1960⟩,Z2748,Z3715⟩,⟨⟨(R Z1038 u88 88),(R (R Z4969 u12 12) u76 76),(R Z1038 u88 88),(R Z1038 u88 88)⟩,⟨Z2197,Z7055,Z2197,Z2197⟩,(R u113 Z2927 113),Z3998⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (R Z4065 u12 12) u76 76),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R (R Z1147 u88 88) u94 94),(R (R Z4993 u12 12) u76 76),(R (R Z1147 u88 88) u94 94),(R (R Z1147 u88 88) u94 94)⟩,⟨Z2239,Z7318,Z2239,Z2239⟩,(R u124 Z2985 124)⟩,⟨⟨(R Z189 u76 76),Z4332,(R Z189 u76 76),(R Z189 u76 76)⟩,⟨(R u29 Z1472 29),Z5342,(R u29 Z1472 29),(R u29 Z1472 29)⟩,⟨Z2435,(R (R Z7655 u24 24) u88 88),Z2435,Z2435⟩,(R (R Z3207 u94 94) u125 125)⟩,⟨⟨(R u65 Z447 65),Z4655,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1821,Z5596,Z1821,Z1821⟩,(R u49 Z2591 49),Z3525⟩,⟨⟨Z920,Z4883,Z920,Z920⟩,⟨(R u104 (R u103 Z2058 103) 104),(R (R Z6806 u24 24) u88 88),(R u104 (R u103 Z2058 103) 104),(R u104 (R u103 Z2058 103) 104)⟩,Z2780,Z3769⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R Z4086 u12 12) u76 76),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1322,(R (R Z5014 u12 12) u76 76),Z1322,Z1322⟩,⟨(R Z2290 u76 76),(R (R Z7507 u24 24) u88 88),(R Z2290 u76 76),(R Z2290 u76 76)⟩,(R u124 Z3028 124)⟩,⟨⟨Z266,Z4408,Z266,Z266⟩,⟨(R u95 (R u93 Z1593 93) 95),Z5399,(R u95 (R u93 Z1593 93) 95),(R u95 (R u93 Z1593 93) 95)⟩,⟨(R u49 Z2502 49),(R (R (R Z7686 u24 24) u64 64) u88 88),(R u49 Z2502 49),(R u49 Z2502 49)⟩,(R u124 Z3301 124)⟩,⟨⟨Z529,Z4704,Z529,Z529⟩,⟨(R u104 Z1857 104),Z5698,(R u104 Z1857 104),(R u104 Z1857 104)⟩,(R u124 Z2659 124),Z3595⟩,⟨⟨Z970,(R (R Z4935 u12 12) u76 76),Z970,Z970⟩,⟨Z2083,Z6841,Z2083,Z2083⟩,Z2817,Z3847⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z4108 u12 12) u76 76),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1364,(R (R Z5041 u12 12) u76 76),Z1364,Z1364⟩,⟨(R (R u109 (R Z2328 u77 77) 109) u125 125),(R (R Z7571 u24 24) u88 88),(R (R u109 (R Z2328 u77 77) 109) u125 125),(R (R u109 (R Z2328 u77 77) 109) u125 125)⟩,(R u124 Z3086 124)⟩,⟨⟨Z308,Z4526,Z308,Z308⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5477,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨Z2522,(R Z7740 u64 64),Z2522,Z2522⟩,Z3333⟩,⟨⟨Z724,(R (R Z4742 u12 12) u76 76),Z724,Z724⟩,⟨(R u109 Z1917 109),Z5801,(R u109 Z1917 109),(R u109 Z1917 109)⟩,(R u49 Z2694 49),Z3649⟩,⟨⟨Z1003,(R (R Z4955 u12 12) u76 76),Z1003,Z1003⟩,⟨Z2171,(R (R Z6947 u24 24) u88 88),Z2171,Z2171⟩,(R (R (R Z2866 u24 24) u40 40) u64 64),Z3881⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4240,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1414,Z5259,Z1414,Z1414⟩,⟨(R u109 (R u78 Z2365 78) 109),(R (R Z7634 u24 24) u88 88),(R u109 (R u78 Z2365 78) 109),(R u109 (R u78 Z2365 78) 109)⟩,(R u124 Z3102 124)⟩,⟨⟨Z354,Z4588,Z354,Z354⟩,⟨Z1762,Z5532,Z1762,Z1762⟩,(R u113 Z2554 113),Z3428⟩,⟨⟨(R u80 (R Z828 u76 76) 80),Z4797,(R u80 (R Z828 u76 76) 80),(R u80 (R Z828 u76 76) 80)⟩,⟨(R u104 Z1966 104),Z5871,(R u104 Z1966 104),(R u104 Z1966 104)⟩,Z2752,Z3726⟩,⟨⟨(R u29 Z1050 29),(R (R Z4974 u12 12) u76 76),(R u29 Z1050 29),(R u29 Z1050 29)⟩,⟨Z2209,(R (R Z7095 u24 24) u88 88),Z2209,Z2209⟩,Z2952,Z4016⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z4072 u12 12) u76 76),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1164,(R (R Z4998 u12 12) u76 76),Z1164,Z1164⟩,⟨Z2243,(R (R Z7334 u24 24) u88 88),Z2243,Z2243⟩,Z2989⟩,⟨⟨(R Z193 u76 76),Z4348,(R Z193 u76 76),(R Z193 u76 76)⟩,⟨(R u29 Z1502 29),Z5366,(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R (R (R Z2459 u16 16) u40 40) u64 64),(R (R Z7668 u24 24) u88 88),(R (R (R Z2459 u16 16) u40 40) u64 64),(R (R (R Z2459 u16 16) u40 40) u64 64)⟩,(R Z3232 u64 64)⟩,⟨⟨Z479,Z4668,Z479,Z479⟩,⟨Z1828,Z5612,Z1828,Z1828⟩,(R u113 Z2605 113),Z3533⟩,⟨⟨Z926,Z4903,Z926,Z926⟩,⟨(R u104 (R u103 Z2062 103) 104),(R (R Z6820 u24 24) u88 88),(R u104 (R u103 Z2062 103) 104),(R u104 (R u103 Z2062 103) 104)⟩,Z2784,Z3794⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R Z4095 u12 12) u76 76),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1330,(R (R Z5019 u12 12) u76 76),Z1330,Z1330⟩,⟨(R u45 Z2301 45),Z7522,(R u45 Z2301 45),(R u45 Z2301 45)⟩,(R u124 Z3032 124)⟩,⟨⟨Z283,Z4448,Z283,Z283⟩,⟨(R (R (R Z1627 u16 16) u24 24) u31 31),Z5429,(R (R (R Z1627 u16 16) u24 24) u31 31),(R (R (R Z1627 u16 16) u24 24) u31 31)⟩,⟨(R u113 Z2509 113),Z7698,(R u113 Z2509 113),(R u113 Z2509 113)⟩,(R u124 Z3307 124)⟩,⟨⟨(R Z536 u12 12),Z4718,(R Z536 u12 12),(R Z536 u12 12)⟩,⟨(R u104 Z1862 104),Z5715,(R u104 Z1862 104),(R u104 Z1862 104)⟩,Z2667,Z3616⟩,⟨⟨Z983,(R (R Z4939 u12 12) u76 76),Z983,Z983⟩,⟨(R u109 Z2121 109),Z6850,(R u109 Z2121 109),(R u109 Z2121 109)⟩,(R u103 Z2821 103),Z3856⟩⟩,⟨⟨⟨(R u1 Z89 1),(R (R Z4118 u12 12) u76 76),(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1375,(R (R Z5046 u12 12) u76 76),Z1375,Z1375⟩,⟨(R u45 Z2332 45),(R (R Z7576 u24 24) u88 88),(R u45 Z2332 45),(R u45 Z2332 45)⟩,(R u124 Z3090 124)⟩,⟨⟨(R Z326 u39 39),Z4538,(R Z326 u39 39),(R Z326 u39 39)⟩,⟨Z1723,Z5494,Z1723,Z1723⟩,⟨(R u49 Z2526 49),(R Z7762 u64 64),(R u49 Z2526 49),(R u49 Z2526 49)⟩,Z3352⟩,⟨⟨(R (R Z748 u16 16) u31 31),(R (R Z4747 u12 12) u76 76),(R (R Z748 u16 16) u31 31),(R (R Z748 u16 16) u31 31)⟩,⟨(R Z1945 u40 40),Z5807,(R Z1945 u40 40),(R Z1945 u40 40)⟩,Z2734,Z3671⟩,⟨⟨Z1017,(R (R Z4960 u12 12) u76 76),Z1017,Z1017⟩,⟨Z2182,(R (R Z6972 u24 24) u88 88),Z2182,Z2182⟩,(R u104 Z2872 104),Z3886⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4254,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R (R Z1439 u12 12) u60 60),Z5301,(R (R Z1439 u12 12) u60 60),(R (R Z1439 u12 12) u60 60)⟩,⟨(R u45 Z2386 45),(R (R Z7639 u24 24) u88 88),(R u45 Z2386 45),(R u45 Z2386 45)⟩,(R u45 (R u29 Z3121 29) 45)⟩,⟨⟨(R (R (R Z379 u16 16) u24 24) u40 40),Z4600,(R (R (R Z379 u16 16) u24 24) u40 40),(R (R (R Z379 u16 16) u24 24) u40 40)⟩,⟨(R Z1791 u39 39),Z5554,(R Z1791 u39 39),(R Z1791 u39 39)⟩,(R u113 Z2558 113),Z3463⟩,⟨⟨(R u49 (R u1 Z849 1) 49),Z4814,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R u104 (R u103 Z2004 103) 104),Z6533,(R u104 (R u103 Z2004 103) 104),(R u104 (R u103 Z2004 103) 104)⟩,Z2764,Z3739⟩,⟨⟨Z1095,(R (R Z4979 u12 12) u76 76),Z1095,Z1095⟩,⟨Z2218,(R (R Z7111 u24 24) u88 88),Z2218,Z2218⟩,Z2966,Z4036⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R (R Z4077 u12 12) u76 76),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R (R Z1172 u24 24) u31 31),(R (R Z5003 u12 12) u76 76),(R (R Z1172 u24 24) u31 31),(R (R Z1172 u24 24) u31 31)⟩,⟨(R (R Z2265 u12 12) u60 60),(R Z7352 u64 64),(R (R Z2265 u12 12) u60 60),(R (R Z2265 u12 12) u60 60)⟩,Z2999⟩,⟨⟨(R u1 Z207 1),Z4367,(R u1 Z207 1),(R u1 Z207 1)⟩,⟨(R u29 Z1509 29),Z5375,(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u104 (R u80 Z2476 80) 104),(R (R (R Z7672 u24 24) u64 64) u88 88),(R u104 (R u80 Z2476 80) 104),(R u104 (R u80 Z2476 80) 104)⟩,Z3242⟩,⟨⟨(R u78 Z492 78),Z4675,(R u78 Z492 78),(R u78 Z492 78)⟩,⟨Z1838,Z5620,Z1838,Z1838⟩,(R u113 Z2616 113),Z3542⟩,⟨⟨Z934,(R (R Z4925 u12 12) u76 76),Z934,Z934⟩,⟨(R u104 (R u103 Z2066 103) 104),(R (R Z6825 u24 24) u88 88),(R u104 (R u103 Z2066 103) 104),(R u104 (R u103 Z2066 103) 104)⟩,Z2789,Z3820⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R Z4100 u12 12) u76 76),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1349,(R (R Z5024 u12 12) u76 76),Z1349,Z1349⟩,⟨(R u45 Z2310 45),(R Z7551 u64 64),(R u45 Z2310 45),(R u45 Z2310 45)⟩,Z3042⟩,⟨⟨(R u78 Z290 78),Z4456,(R u78 Z290 78),(R u78 Z290 78)⟩,⟨(R (R (R (R Z1631 u16 16) u24 24) u31 31) u64 64),Z5436,(R (R (R (R Z1631 u16 16) u24 24) u31 31) u64 64),(R (R (R (R Z1631 u16 16) u24 24) u31 31) u64 64)⟩,⟨(R u113 Z2513 113),(R Z7726 u64 64),(R u113 Z2513 113),(R u113 Z2513 113)⟩,Z3318⟩,⟨⟨(R Z560 u76 76),(R (R Z4734 u12 12) u76 76),(R Z560 u76 76),(R Z560 u76 76)⟩,⟨(R u45 Z1879 45),Z5745,(R u45 Z1879 45),(R u45 Z1879 45)⟩,(R u124 Z2672 124),Z3620⟩,⟨⟨Z988,(R (R Z4946 u12 12) u76 76),Z988,Z988⟩,⟨Z2144,Z6863,Z2144,Z2144⟩,(R u103 Z2830 103),Z3868⟩⟩,⟨⟨⟨(R u1 Z99 1),Z4211,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨(R Z1382 u31 31),(R (R Z5052 u12 12) u76 76),(R Z1382 u31 31),(R Z1382 u31 31)⟩,⟨(R u109 Z2356 109),Z7588,(R u109 Z2356 109),(R u109 Z2356 109)⟩,(R u124 Z3094 124)⟩,⟨⟨(R u103 Z336 103),Z4551,(R u103 Z336 103),(R u103 Z336 103)⟩,⟨Z1734,Z5502,Z1734,Z1734⟩,⟨(R u49 Z2530 49),(R Z7786 u64 64),(R u49 Z2530 49),(R u49 Z2530 49)⟩,Z3385⟩,⟨⟨(R u95 (R u80 Z758 80) 95),Z4771,(R u95 (R u80 Z758 80) 95),(R u95 (R u80 Z758 80) 95)⟩,⟨(R u104 Z1951 104),Z5842,(R u104 Z1951 104),(R u104 Z1951 104)⟩,Z2743,Z3677⟩,⟨⟨Z1025,(R (R Z4965 u12 12) u76 76),Z1025,Z1025⟩,⟨Z2186,(R (R Z6979 u24 24) u88 88),Z2186,Z2186⟩,(R u104 Z2883 104),(R (R Z3976 u12 12) u76 76)⟩⟩,⟨⟨⟨Z141,Z4278,Z141,Z141⟩,⟨Z1450,Z5316,Z1450,Z1450⟩,⟨(R u109 Z2409 109),(R (R Z7643 u24 24) u88 88),(R u109 Z2409 109),(R u109 Z2409 109)⟩,(R Z3179 u64 64)⟩,⟨⟨(R u104 (R u80 Z394 80) 104),Z4608,(R u104 (R u80 Z394 80) 104),(R u104 (R u80 Z394 80) 104)⟩,⟨Z1800,Z5570,Z1800,Z1800⟩,(R u49 Z2577 49),Z3488⟩,⟨⟨Z883,Z4850,Z883,Z883⟩,⟨(R u104 (R u103 Z2009 103) 104),(R Z6597 u64 64),(R u104 (R u103 Z2009 103) 104),(R u104 (R u103 Z2009 103) 104)⟩,Z2771,Z3759⟩,⟨⟨(R Z1118 u24 24),(R (R Z4984 u12 12) u76 76),(R Z1118 u24 24),(R Z1118 u24 24)⟩,⟨Z2224,(R (R Z7116 u24 24) u88 88),Z2224,Z2224⟩,(R Z2972 u60 60),(R (R Z4054 u12 12) u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),(R (R Z4062 u12 12) u76 76),(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R (R (R Z1143 u85 85) u88 88) u94 94),(R (R Z4990 u12 12) u76 76),(R (R (R Z1143 u85 85) u88 88) u94 94),(R (R (R Z1143 u85 85) u88 88) u94 94)⟩,⟨Z2236,(R (R (R Z7237 u24 24) u64 64) u88 88),Z2236,Z2236⟩,Z2979⟩,⟨⟨(R Z165 u12 12),Z4310,(R Z165 u12 12),(R Z165 u12 12)⟩,⟨(R u29 Z1469 29),Z5329,(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨(R u109 Z2421 109),(R (R (R Z7651 u24 24) u64 64) u88 88),(R u109 Z2421 109),(R u109 Z2421 109)⟩,Z3195⟩,⟨⟨Z429,Z4620,Z429,Z429⟩,⟨Z1815,Z5583,Z1815,Z1815⟩,(R u49 Z2588 49),Z3506⟩,⟨⟨Z906,Z4869,Z906,Z906⟩,⟨(R u103 Z2021 103),(R (R Z6767 u24 24) u88 88),(R u103 Z2021 103),(R u103 Z2021 103)⟩,Z2777,Z3764⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R Z4083 u12 12) u76 76),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1307,(R (R Z5010 u12 12) u76 76),Z1307,Z1307⟩,⟨(R u124 Z2274 124),(R (R Z7501 u24 24) u88 88),(R u124 Z2274 124),(R u124 Z2274 124)⟩,Z3018⟩,⟨⟨Z251,Z4388,Z251,Z251⟩,⟨(R u95 (R u93 Z1590 93) 95),Z5381,(R u95 (R u93 Z1590 93) 95),(R u95 (R u93 Z1590 93) 95)⟩,⟨(R u49 Z2494 49),(R (R (R Z7677 u24 24) u64 64) u88 88),(R u49 Z2494 49),(R u49 Z2494 49)⟩,(R u124 Z3295 124)⟩,⟨⟨Z512,Z4692,Z512,Z512⟩,⟨(R u104 Z1851 104),Z5654,(R u104 Z1851 104),(R u104 Z1851 104)⟩,(R Z2649 u60 60),Z3582⟩,⟨⟨Z967,(R (R Z4931 u12 12) u76 76),Z967,Z967⟩,⟨(R u104 Z2072 104),Z6830,(R u104 Z2072 104),(R u104 Z2072 104)⟩,(R Z2810 u39 39),Z3829⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z4105 u12 12) u76 76),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R (R Z1358 u89 89) u94 94),(R (R Z5037 u12 12) u76 76),(R (R Z1358 u89 89) u94 94),(R (R Z1358 u89 89) u94 94)⟩,⟨(R u109 Z2318 109),(R (R Z7567 u24 24) u88 88),(R u109 Z2318 109),(R u109 Z2318 109)⟩,(R u124 Z3083 124)⟩,⟨⟨Z300,Z4498,Z300,Z300⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5463,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2518 113),Z7736,(R u113 Z2518 113),(R u113 Z2518 113)⟩,Z3326⟩,⟨⟨(R u80 (R u78 Z710 78) 80),(R (R Z4739 u12 12) u76 76),(R u80 (R u78 Z710 78) 80),(R u80 (R u78 Z710 78) 80)⟩,⟨(R u109 Z1906 109),Z5784,(R u109 Z1906 109),(R u109 Z1906 109)⟩,(R u49 Z2682 49),Z3642⟩,⟨⟨Z997,(R (R Z4952 u12 12) u76 76),Z997,Z997⟩,⟨Z2158,(R Z6873 u64 64),Z2158,Z2158⟩,(R (R Z2861 u40 40) u64 64),Z3878⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4231,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1406,Z5207,Z1406,Z1406⟩,⟨(R u109 (R u78 Z2362 78) 109),(R Z7626 u64 64),(R u109 (R u78 Z2362 78) 109),(R u109 (R u78 Z2362 78) 109)⟩,(R u124 Z3099 124)⟩,⟨⟨(R u103 Z346 103),Z4576,(R u103 Z346 103),(R u103 Z346 103)⟩,⟨Z1759,Z5516,Z1759,Z1759⟩,⟨(R u113 Z2551 113),(R Z7847 u64 64),(R u113 Z2551 113),(R u113 Z2551 113)⟩,Z3405⟩,⟨⟨(R u80 (R u78 Z818 78) 80),Z4783,(R u80 (R u78 Z818 78) 80),(R u80 (R u78 Z818 78) 80)⟩,⟨(R u104 Z1961 104),Z5858,(R u104 Z1961 104),(R u104 Z1961 104)⟩,Z2749,Z3716⟩,⟨⟨(R Z1040 u88 88),(R (R Z4970 u12 12) u76 76),(R Z1040 u88 88),(R Z1040 u88 88)⟩,⟨Z2198,(R (R Z7056 u24 24) u88 88),Z2198,Z2198⟩,(R u113 Z2933 113),Z4006⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R Z4066 u12 12) u76 76),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1148,(R (R Z4995 u12 12) u76 76),Z1148,Z1148⟩,⟨Z2240,(R Z7319 u64 64),Z2240,Z2240⟩,(R u124 Z2986 124)⟩,⟨⟨Z190,Z4343,Z190,Z190⟩,⟨(R u29 Z1477 29),Z5353,(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R (R Z2456 u40 40) u64 64),(R (R Z7657 u24 24) u88 88),(R (R Z2456 u40 40) u64 64),(R (R Z2456 u40 40) u64 64)⟩,(R (R Z3208 u94 94) u125 125)⟩,⟨⟨(R (R Z455 u77 77) u89 89),Z4656,(R (R Z455 u77 77) u89 89),(R (R Z455 u77 77) u89 89)⟩,⟨Z1822,Z5608,Z1822,Z1822⟩,(R u113 Z2602 113),Z3527⟩,⟨⟨Z921,Z4887,Z921,Z921⟩,⟨(R u104 (R u103 Z2059 103) 104),(R Z6817 u64 64),(R u104 (R u103 Z2059 103) 104),(R u104 (R u103 Z2059 103) 104)⟩,Z2781,Z3773⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R Z4087 u12 12) u76 76),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1327,(R (R Z5015 u12 12) u76 76),Z1327,Z1327⟩,⟨(R u45 Z2297 45),(R (R Z7509 u24 24) u88 88),(R u45 Z2297 45),(R u45 Z2297 45)⟩,(R u124 Z3029 124)⟩,⟨⟨Z277,Z4416,Z277,Z277⟩,⟨(R u95 (R u93 Z1594 93) 95),Z5404,(R u95 (R u93 Z1594 93) 95),(R u95 (R u93 Z1594 93) 95)⟩,⟨(R u49 Z2505 49),(R (R (R Z7687 u24 24) u64 64) u88 88),(R u49 Z2505 49),(R u49 Z2505 49)⟩,(R u124 Z3302 124)⟩,⟨⟨Z531,Z4706,Z531,Z531⟩,⟨Z1858,Z5700,Z1858,Z1858⟩,(R u124 Z2662 124),Z3613⟩,⟨⟨Z971,(R (R Z4936 u12 12) u76 76),Z971,Z971⟩,⟨(R u45 Z2084 45),Z6842,(R u45 Z2084 45),(R u45 Z2084 45)⟩,Z2818,Z3848⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z4114 u12 12) u76 76),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1368,(R (R Z5042 u12 12) u76 76),Z1368,Z1368⟩,⟨Z2329,(R (R Z7572 u24 24) u88 88),Z2329,Z2329⟩,(R u124 Z3087 124)⟩,⟨⟨Z314,Z4527,Z314,Z314⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5479,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u49 Z2523 49),Z7748,(R u49 Z2523 49),(R u49 Z2523 49)⟩,Z3335⟩,⟨⟨Z742,(R (R Z4744 u12 12) u76 76),Z742,Z742⟩,⟨Z1924,Z5802,Z1924,Z1924⟩,(R u113 Z2708 113),Z3661⟩,⟨⟨Z1004,(R (R Z4956 u12 12) u76 76),Z1004,Z1004⟩,⟨Z2177,(R Z6958 u64 64),Z2177,Z2177⟩,Z2867,Z3882⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4248,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1418,Z5266,Z1418,Z1418⟩,⟨Z2382,(R (R Z7636 u24 24) u88 88),Z2382,Z2382⟩,(R u124 Z3103 124)⟩,⟨⟨(R (R Z374 u16 16) u24 24),Z4595,(R (R Z374 u16 16) u24 24),(R (R Z374 u16 16) u24 24)⟩,⟨Z1763,Z5535,Z1763,Z1763⟩,(R u113 Z2555 113),Z3430⟩,⟨⟨Z830,Z4802,Z830,Z830⟩,⟨Z1967,Z6001,Z1967,Z1967⟩,Z2754,Z3729⟩,⟨⟨(R u29 Z1056 29),(R (R Z4975 u12 12) u76 76),(R u29 Z1056 29),(R u29 Z1056 29)⟩,⟨Z2210,(R (R Z7107 u24 24) u88 88),Z2210,Z2210⟩,Z2953,Z4024⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R Z4074 u12 12) u76 76),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1167,(R (R Z5000 u12 12) u76 76),Z1167,Z1167⟩,⟨Z2244,(R (R Z7336 u24 24) u88 88),Z2244,Z2244⟩,Z2990⟩,⟨⟨Z194,Z4350,Z194,Z194⟩,⟨(R u29 Z1504 29),Z5368,(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R (R (R Z2460 u16 16) u40 40) u64 64),(R (R Z7669 u24 24) u88 88),(R (R (R Z2460 u16 16) u40 40) u64 64),(R (R (R Z2460 u16 16) u40 40) u64 64)⟩,(R (R Z3233 u31 31) u64 64)⟩,⟨⟨(R (R Z480 u12 12) u14 14),Z4670,(R (R Z480 u12 12) u14 14),(R (R Z480 u12 12) u14 14)⟩,⟨Z1832,Z5615,Z1832,Z1832⟩,(R u113 Z2612 113),Z3534⟩,⟨⟨Z927,(R (R Z4922 u12 12) u76 76),Z927,Z927⟩,⟨(R u104 (R u103 Z2063 103) 104),(R (R Z6822 u24 24) u88 88),(R u104 (R u103 Z2063 103) 104),(R u104 (R u103 Z2063 103) 104)⟩,Z2785,Z3799⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R Z4096 u12 12) u76 76),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1332,(R (R Z5020 u12 12) u76 76),Z1332,Z1332⟩,⟨(R u45 Z2303 45),(R Z7530 u64 64),(R u45 Z2303 45),(R u45 Z2303 45)⟩,(R u124 Z3033 124)⟩,⟨⟨(R u78 Z287 78),Z4450,(R u78 Z287 78),(R u78 Z287 78)⟩,⟨(R (R (R Z1628 u24 24) u31 31) u64 64),Z5430,(R (R (R Z1628 u24 24) u31 31) u64 64),(R (R (R Z1628 u24 24) u31 31) u64 64)⟩,⟨(R u113 Z2510 113),(R Z7704 u64 64),(R u113 Z2510 113),(R u113 Z2510 113)⟩,(R u124 Z3308 124)⟩,⟨⟨Z551,Z4720,Z551,Z551⟩,⟨(R u104 Z1863 104),Z5723,(R u104 Z1863 104),(R u104 Z1863 104)⟩,(R u124 Z2668 124),Z3617⟩,⟨⟨Z984,(R (R Z4942 u12 12) u76 76),Z984,Z984⟩,⟨(R u109 Z2122 109),Z6851,(R u109 Z2122 109),(R u109 Z2122 109)⟩,(R u103 Z2823 103),Z3857⟩⟩,⟨⟨⟨(R u1 Z90 1),(R (R Z4119 u12 12) u76 76),(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z1376,(R (R Z5047 u12 12) u76 76),Z1376,Z1376⟩,⟨(R u45 Z2334 45),(R (R (R Z7577 u24 24) u64 64) u88 88),(R u45 Z2334 45),(R u45 Z2334 45)⟩,(R u124 Z3091 124)⟩,⟨⟨Z329,Z4546,Z329,Z329⟩,⟨Z1727,Z5498,Z1727,Z1727⟩,⟨(R u49 Z2527 49),(R Z7767 u64 64),(R u49 Z2527 49),(R u49 Z2527 49)⟩,Z3357⟩,⟨⟨(R Z750 u31 31),(R (R Z4749 u12 12) u76 76),(R Z750 u31 31),(R Z750 u31 31)⟩,⟨(R Z1947 u40 40),Z5809,(R Z1947 u40 40),(R Z1947 u40 40)⟩,Z2736,Z3672⟩,⟨⟨Z1018,(R (R Z4961 u12 12) u76 76),Z1018,Z1018⟩,⟨Z2183,(R (R Z6975 u24 24) u88 88),Z2183,Z2183⟩,(R u104 Z2874 104),Z3950⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4256,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1441,Z5302,Z1441,Z1441⟩,⟨(R u45 Z2394 45),(R (R Z7640 u24 24) u88 88),(R u45 Z2394 45),(R u45 Z2394 45)⟩,Z3158⟩,⟨⟨(R u104 Z383 104),Z4603,(R u104 Z383 104),(R u104 Z383 104)⟩,⟨(R u103 Z1796 103),Z5557,(R u103 Z1796 103),(R u103 Z1796 103)⟩,Z2574,Z3464⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z4816,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u104 (R u103 Z2006 103) 104),Z6541,(R u104 (R u103 Z2006 103) 104),(R u104 (R u103 Z2006 103) 104)⟩,Z2768,Z3741⟩,⟨⟨Z1114,(R (R Z4980 u12 12) u76 76),Z1114,Z1114⟩,⟨Z2219,(R (R Z7112 u24 24) u88 88),Z2219,Z2219⟩,(R Z2968 u60 60),Z4044⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R (R Z4078 u12 12) u76 76),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R (R Z1173 u24 24) u31 31),(R (R Z5005 u12 12) u76 76),(R (R Z1173 u24 24) u31 31),(R (R Z1173 u24 24) u31 31)⟩,⟨(R (R Z2266 u12 12) u60 60),(R Z7361 u64 64),(R (R Z2266 u12 12) u60 60),(R (R Z2266 u12 12) u60 60)⟩,Z3011⟩,⟨⟨(R u65 Z221 65),Z4368,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u95 (R u93 Z1580 93) 95),Z5376,(R u95 (R u93 Z1580 93) 95),(R u95 (R u93 Z1580 93) 95)⟩,⟨(R u104 (R u80 Z2479 80) 104),(R (R Z7673 u24 24) u88 88),(R u104 (R u80 Z2479 80) 104),(R u104 (R u80 Z2479 80) 104)⟩,(R Z3258 u125 125)⟩,⟨⟨(R u78 Z502 78),Z4676,(R u78 Z502 78),(R u78 Z502 78)⟩,⟨(R u104 Z1845 104),Z5641,(R u104 Z1845 104),(R u104 Z1845 104)⟩,(R u113 Z2617 113),Z3564⟩,⟨⟨Z936,(R (R Z4926 u12 12) u76 76),Z936,Z936⟩,⟨(R u104 Z2068 104),(R (R Z6826 u24 24) u88 88),(R u104 Z2068 104),(R u104 Z2068 104)⟩,Z2791,Z3821⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R Z4101 u12 12) u76 76),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1353,(R (R Z5025 u12 12) u76 76),Z1353,Z1353⟩,⟨(R u45 Z2312 45),(R Z7556 u64 64),(R u45 Z2312 45),(R u45 Z2312 45)⟩,(R u124 Z3079 124)⟩,⟨⟨(R u78 Z291 78),Z4462,(R u78 Z291 78),(R u78 Z291 78)⟩,⟨(R u95 (R u80 Z1638 80) 95),Z5438,(R u95 (R u80 Z1638 80) 95),(R u95 (R u80 Z1638 80) 95)⟩,⟨(R u113 Z2514 113),(R Z7729 u64 64),(R u113 Z2514 113),(R u113 Z2514 113)⟩,Z3320⟩,⟨⟨(R Z563 u76 76),(R (R Z4735 u12 12) u76 76),(R Z563 u76 76),(R Z563 u76 76)⟩,⟨(R u45 Z1880 45),Z5752,(R u45 Z1880 45),(R u45 Z1880 45)⟩,Z2673,Z3632⟩,⟨⟨Z989,(R (R Z4947 u12 12) u76 76),Z989,Z989⟩,⟨Z2150,Z6864,Z2150,Z2150⟩,(R u103 Z2832 103),Z3873⟩⟩,⟨⟨⟨(R u1 Z100 1),Z4216,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R Z1386 u31 31),(R (R Z5053 u12 12) u76 76),(R Z1386 u31 31),(R Z1386 u31 31)⟩,⟨(R u109 Z2358 109),(R Z7596 u64 64),(R u109 Z2358 109),(R u109 Z2358 109)⟩,(R u124 Z3095 124)⟩,⟨⟨(R u103 Z341 103),Z4552,(R u103 Z341 103),(R u103 Z341 103)⟩,⟨Z1735,Z5504,Z1735,Z1735⟩,⟨(R u49 Z2531 49),(R Z7790 u64 64),(R u49 Z2531 49),(R u49 Z2531 49)⟩,Z3392⟩,⟨⟨(R u80 (R u78 Z805 78) 80),Z4773,(R u80 (R u78 Z805 78) 80),(R u80 (R u78 Z805 78) 80)⟩,⟨(R u104 Z1954 104),Z5843,(R u104 Z1954 104),(R u104 Z1954 104)⟩,Z2745,Z3679⟩,⟨⟨Z1031,(R (R Z4966 u12 12) u76 76),Z1031,Z1031⟩,⟨Z2187,(R (R (R Z6981 u24 24) u64 64) u88 88),Z2187,Z2187⟩,(R Z2888 u88 88),Z3983⟩⟩,⟨⟨⟨Z147,Z4280,Z147,Z147⟩,⟨(R u124 Z1452 124),Z5317,(R u124 Z1452 124),(R u124 Z1452 124)⟩,⟨(R u109 (R u103 Z2410 103) 109),(R (R Z7645 u24 24) u88 88),(R u109 (R u103 Z2410 103) 109),(R u109 (R u103 Z2410 103) 109)⟩,(R Z3180 u64 64)⟩,⟨⟨(R u104 (R u80 Z397 80) 104),Z4614,(R u104 (R u80 Z397 80) 104),(R u104 (R u80 Z397 80) 104)⟩,⟨(R u103 Z1808 103),Z5572,(R u103 Z1808 103),(R u103 Z1808 103)⟩,(R u49 Z2578 49),Z3489⟩,⟨⟨Z894,Z4857,Z894,Z894⟩,⟨(R u104 (R u103 Z2010 103) 104),(R Z6649 u64 64),(R u104 (R u103 Z2010 103) 104),(R u104 (R u103 Z2010 103) 104)⟩,Z2773,Z3760⟩,⟨⟨(R Z1119 u24 24),(R (R Z4985 u12 12) u76 76),(R Z1119 u24 24),(R Z1119 u24 24)⟩,⟨Z2229,(R (R (R Z7117 u24 24) u64 64) u88 88),Z2229,Z2229⟩,(R u124 Z2973 124),(R (R Z4055 u12 12) u76 76)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p22231 ok22231)
