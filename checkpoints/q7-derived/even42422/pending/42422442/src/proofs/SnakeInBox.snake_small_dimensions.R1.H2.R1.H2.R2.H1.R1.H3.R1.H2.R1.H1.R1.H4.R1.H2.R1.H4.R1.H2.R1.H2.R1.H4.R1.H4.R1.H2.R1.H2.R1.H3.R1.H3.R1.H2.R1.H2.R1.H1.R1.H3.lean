import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1_H2_R1_H1_R1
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
private def s33070 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 2023647) (lf 8707908114877520871436) (lf 90117)) (node (lf 57727112241189) (lf 109962102112296) (lf 57727112241189) (lf 57727112241189)) (node (lf 12953575607) (lf 138552693194836) (lf 12953575607) (lf 12953575607)) (node (lf 794719) (lf 85221547401228) (lf 794719) (lf 794719))) (node (node (lf 109960357789828) (lf 3375405) (lf 9002749780780306956310) (lf 109960357789828)) (node (lf 26941189316623) (lf 954870336271843392) (lf 26941189316623) (lf 26941189316623)) (node (lf 7047094345) (lf 8265105202209998159902) (lf 7047094345) (lf 7047094345)) (node (lf 66528037642313) (lf 792718756635082774) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 29139004465157) (lf 3514795) (lf 8707800042780114944038) (lf 29139004465157)) (node (lf 93091568025198314593222676) (lf 1135043456478969976) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 62128917192781) (lf 7896107278036934131756) (lf 62128917192781) (lf 62128917192781)) (node (lf 1925295) (lf 1108015258624950299) (lf 1925295) (lf 1925295))) (node (node (lf 103914386137229) (lf 14228414548) (lf 103914386137229) (lf 103914386137229)) (node (lf 66524279119913) (lf 109962840309806) (lf 66524279119913) (lf 66524279119913)) (node (lf 712777) (lf 7896125297933001785398) (lf 712777) (lf 712777)) (node (lf 9150688575524852891828) (lf 1098953083654275080) (lf 9150688575524852891828) (lf 9150688575524852891828)))) (node (node (node (lf 1335443) (lf 3187075) (lf 7674584203072756809742) (lf 1335443)) (node (lf 57728185999369) (lf 918828892922937388) (lf 57728185999369) (lf 57728185999369)) (node (lf 12953559225) (lf 954848888546983964) (lf 12953559225) (lf 12953559225)) (node (lf 1876163) (lf 1044920334828765192) (lf 1876163) (lf 1876163))) (node (node (lf 9887652997285959254020) (lf 3424567) (lf 6494001601647080685604) (lf 9887652997285959254020)) (node (lf 11745452175) (lf 109956397858883) (lf 11745452175) (lf 11745452175)) (node (lf 7181295691) (lf 1080962874132037672) (lf 7181295691) (lf 7181295691)) (node (lf 9150666052579048063176) (lf 936838892849070116) (lf 9150666052579048063176) (lf 9150666052579048063176))) (node (node (lf 2080563219) (lf 3252619) (lf 9076861030542101807152) (lf 2080563219)) (node (lf 9002857885867424759956) (lf 131951865233436) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 5839167571) (lf 7822284274044454305838) (lf 5839167571) (lf 5839167571)) (node (lf 16175145169) (lf 6493893499862860808200) (lf 16175145169) (lf 16175145169))) (node (node (lf 15101075613) (lf 16912449603) (lf 15101075613) (lf 15101075613)) (node (lf 499755) (lf 123157382692916) (lf 499755) (lf 499755)) (node (lf 680011) (lf 9298077853035035983936) (lf 680011) (lf 680011)) (node (lf 16712130743) (lf 6789041407241773760524) (lf 16712130743) (lf 16712130743)))) (node (node (node (lf 11074084997) (lf 3178765) (lf 6493929535256949604372) (lf 11074084997)) (node (lf 33538393350157) (lf 107214061289518) (lf 33538393350157) (lf 33538393350157)) (node (lf 97926681115943859833552900) (lf 7896161312436369653788) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 7047258181) (lf 1062934733606715404) (lf 7047258181) (lf 7047258181))) (node (node (lf 918828892453707908) (lf 3342661) (lf 7674674287159932289060) (lf 918828892453707908)) (node (lf 11216124835161333678120) (lf 123156241842254) (lf 11216124835161333678120) (lf 11216124835161333678120)) (node (lf 114912724082829) (lf 1008916274136809512) (lf 114912724082829) (lf 114912724082829)) (node (lf 59930564993069) (lf 96767425675312) (lf 59930564993069) (lf 59930564993069))) (node (node (lf 118209782145159) (lf 13087506460) (lf 936857579513495620) (lf 118209782145159)) (node (lf 135802102669491) (lf 136350046027806) (lf 135802102669491) (lf 135802102669491)) (node (lf 120960574963860) (lf 8855256909476329340980) (lf 120960574963860) (lf 120960574963860)) (node (lf 16309182643) (lf 6493992579054663139336) (lf 16309182643) (lf 16309182643))) (node (node (lf 88255274378863047984037892) (lf 963856087936163868) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 1466523) (lf 12885540928) (lf 1466523) (lf 1466523)) (node (lf 8389402717) (lf 7896161336625625464904) (lf 8389402717) (lf 8389402717)) (node (lf 8121147497) (lf 6789140486433576091660) (lf 8121147497) (lf 8121147497)))) (node (node (node (lf 9597689991) (lf 3408159) (lf 8707691946493453205524) (lf 9597689991)) (node (lf 130304007577765) (lf 864791194952532022) (lf 130304007577765) (lf 130304007577765)) (node (lf 44535120453701) (lf 8264961087021922041886) (lf 44535120453701) (lf 44535120453701)) (node (lf 7047274567) (lf 1098963530759962638) (lf 7047274567) (lf 7047274567))) (node (node (lf 1204243) (lf 3178833) (lf 9076734923155465437220) (lf 1204243)) (node (lf 12282405043) (lf 1080981569252753494) (lf 12282405043) (lf 12282405043)) (node (lf 52232104501263) (lf 1135039055815114792) (lf 52232104501263) (lf 52232104501263)) (node (lf 132507057627309) (lf 129752774836292) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 1261038683465875464) (lf 12214362166) (lf 1261038683465875464) (lf 1261038683465875464)) (node (lf 9076653868811560468630) (lf 95669054717996) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 135804653068487) (lf 954862082686828596) (lf 135804653068487) (lf 135804653068487)) (node (lf 139104664576213) (lf 792708305771692040) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 88858040197222780681601030) (lf 954852741804097566) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 12953559197) (lf 116561923440716) (lf 12953559197) (lf 12953559197)) (node (lf 14832738461) (lf 9298276018015710412876) (lf 14832738461) (lf 14832738461)) (node (lf 1121531563521933496) (lf 8560081960708442816524) (lf 1121531563521933496) (lf 1121531563521933496))))) (node (node (node (node (lf 1106053) (lf 8389599297) (lf 6051198666989325418510) (lf 1106053)) (node (lf 31338833174537) (lf 13086867496) (lf 31338833174537) (lf 31338833174537)) (node (lf 12819292335) (lf 138552827412566) (lf 12819292335) (lf 12819292335)) (node (lf 123709958095056) (lf 135250333098102) (lf 123709958095056) (lf 123709958095056))) (node (node (lf 1138699) (lf 3408175) (lf 6789194535126662774806) (lf 1138699)) (node (lf 11142112670088899674150) (lf 1008911880586788928) (lf 11142112670088899674150) (lf 11142112670088899674150)) (node (lf 128107132035271) (lf 783720896249823272) (lf 128107132035271) (lf 128107132035271)) (node (lf 108807751488355205487820872) (lf 936833944711200790) (lf 108807751488355205487820872) (lf 108807751488355205487820872))) (node (node (lf 117110136283283) (lf 3178857) (lf 9076861025044543668262) (lf 117110136283283)) (node (lf 99517816152213) (lf 10469310492) (lf 99517816152213) (lf 99517816152213)) (node (lf 12396716473473078771784) (lf 7822338316140471222316) (lf 12396716473473078771784) (lf 12396716473473078771784)) (node (lf 7584194665) (lf 5534653800828964536328) (lf 7584194665) (lf 7584194665))) (node (node (lf 10551816850382935736334) (lf 14362001475) (lf 10551816850382935736334) (lf 10551816850382935736334)) (node (lf 8120639529) (lf 117659421818926) (lf 8120639529) (lf 8120639529)) (node (lf 794709) (lf 8855446061760190873654) (lf 794709) (lf 794709)) (node (lf 66528440148023) (lf 8707754990291166740488) (lf 66528440148023) (lf 66528440148023)))) (node (node (node (lf 872488965) (lf 3318163) (lf 9076536752677232869390) (lf 872488965)) (node (lf 7181033515) (lf 1008900885470511148) (lf 7181033515) (lf 7181033515)) (node (lf 565315) (lf 7822203199355556839452) (lf 565315) (lf 565315)) (node (lf 1892547) (lf 698136016963354636) (lf 1892547) (lf 1892547))) (node (node (lf 95118293049483) (lf 3473723) (lf 7674593222366639472676) (lf 95118293049483)) (node (lf 1450033) (lf 112155421147203) (lf 1450033) (lf 1450033)) (node (lf 1053954476615417994) (lf 918834384642424872) (lf 1053954476615417994) (lf 1053954476615417994)) (node (lf 1117024664621465800) (lf 1107975678689460260) (lf 1117024664621465800) (lf 1117024664621465800))) (node (node (lf 5838921751) (lf 3449251) (lf 1062950674377506872) (lf 5838921751)) (node (lf 1499191) (lf 94568603549726) (lf 1499191) (lf 1499191)) (node (lf 14430134419) (lf 7896107279136445759534) (lf 14430134419) (lf 14430134419)) (node (lf 132507057856689) (lf 8707502788712033533960) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 123158188507292) (lf 85766403588124) (lf 123158188507292) (lf 123158188507292)) (node (lf 1007679) (lf 105565330604086) (lf 1007679) (lf 1007679)) (node (lf 1810635) (lf 1135012667535769664) (lf 1810635) (lf 1810635)) (node (lf 16577880279) (lf 5534689831825006821388) (lf 16577880279) (lf 16577880279)))) (node (node (node (lf 738671712145571973) (lf 3211535) (lf 6789140490831622602772) (lf 738671712145571973)) (node (lf 90671650296583557193433100) (lf 1135002774548742190) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 47834057990151) (lf 774706000279437342) (lf 47834057990151) (lf 47834057990151)) (node (lf 7852564549) (lf 675618017685717006) (lf 7852564549) (lf 7852564549))) (node (node (lf 9961593097067773902854) (lf 3260743) (lf 891802890871013412) (lf 9961593097067773902854)) (node (lf 132504104607917) (lf 138549404860494) (lf 132504104607917) (lf 132504104607917)) (node (lf 1062970472298815690) (lf 1080976068271767592) (lf 1062970472298815690) (lf 1062970472298815690)) (node (lf 68726792233005) (lf 1062946279485440048) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 963870385950048390) (lf 1597480) (lf 1044949469739221060) (lf 963870385950048390)) (node (lf 101717107859607) (lf 12080021544) (lf 101717107859607) (lf 101717107859607)) (node (lf 134155184283796) (lf 7822284277342989189172) (lf 134155184283796) (lf 134155184283796)) (node (lf 68727597867093) (lf 7674584199774221926408) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 125906229502117) (lf 1134996726765027356) (lf 125906229502117) (lf 125906229502117)) (node (lf 4362575925) (lf 131954281152576) (lf 4362575925) (lf 4362575925)) (node (lf 6241820701) (lf 8855401035659521736776) (lf 6241820701) (lf 6241820701)) (node (lf 8121131113) (lf 8560027917512914272268) (lf 8121131113) (lf 8121131113)))) (node (node (node (lf 10134610055) (lf 3522847) (lf 8560226080294565445652) (lf 10134610055)) (node (lf 103915460010125) (lf 963870381587324982) (lf 103915460010125) (lf 103915460010125)) (node (lf 5436416071) (lf 9298023791147809767454) (lf 5436416071) (lf 5436416071)) (node (lf 6912794663) (lf 747682760227078164) (lf 6912794663) (lf 6912794663))) (node (node (lf 12013707411) (lf 3539285) (lf 7305703377987562766374) (lf 12013707411)) (node (lf 16308953267) (lf 1117010368419266646) (lf 16308953267) (lf 16308953267)) (node (lf 12322848423588720623630) (lf 7379508371979579588652) (lf 12322848423588720623630) (lf 12322848423588720623630)) (node (lf 139104127393965) (lf 1044943975603830854) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 1286299) (lf 13087801408) (lf 1286299) (lf 1286299)) (node (lf 3825655861) (lf 109962706092076) (lf 3825655861) (lf 3825655861)) (node (lf 1108007568553951382) (lf 9298113875234985246772) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 139104933028053) (lf 8707655911099364409352) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 88859811120685952352403462) (lf 1008895937332641822) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 16980091061) (lf 136353133035596) (lf 16980091061) (lf 16980091061)) (node (lf 6510338127) (lf 1117010363385823310) (lf 6510338127) (lf 6510338127)) (node (lf 1007731) (lf 7674674273965792755724) (lf 1007731) (lf 1007731))))) (node (node (node (node (lf 1597573) (lf 8121098337) (lf 6124994650483552600078) (lf 1597573)) (node (lf 26940786647049) (lf 123156241842216) (lf 26940786647049) (lf 26940786647049)) (node (lf 1564847) (lf 136355548954736) (lf 1564847) (lf 1564847)) (node (lf 827427) (lf 698140414741495816) (lf 827427) (lf 827427))) (node (node (lf 13624254603) (lf 3244337) (lf 8707655918795945803798) (lf 13624254603)) (node (lf 97318524510375) (lf 1116998268757762112) (lf 97318524510375) (lf 97318524510375)) (node (lf 127557309112518) (lf 954857684640038952) (lf 127557309112518) (lf 127557309112518)) (node (lf 108807751488355205487591464) (lf 1107970730551590934) (lf 108807751488355205487591464) (lf 108807751488355205487591464))) (node (node (lf 117110136283269) (lf 3342697) (lf 8707691961886615994416) (lf 117110136283269)) (node (lf 134702859493557) (lf 100066027552796) (lf 134702859493557) (lf 134702859493557)) (node (lf 132506252353741) (lf 8265096202707324796972) (lf 132506252353741) (lf 132506252353741)) (node (lf 62129722499121) (lf 630578719186059272) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 86441664369572064459407374) (lf 15033983072) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 136902151184565) (lf 138550143057966) (lf 136902151184565) (lf 136902151184565)) (node (lf 991329) (lf 900825483825446976) (lf 991329) (lf 991329)) (node (lf 13798705064518622036022) (lf 8707908112678497615880) (lf 13798705064518622036022) (lf 13798705064518622036022)))) (node (node (node (lf 1409392645) (lf 3482023) (lf 8560081961807954444302) (lf 1409392645)) (node (lf 11745452171) (lf 1135001675037114412) (lf 11745452171) (lf 11745452171)) (node (lf 1630403) (lf 7379562406379015110684) (lf 1630403) (lf 1630403)) (node (lf 1925283) (lf 747682759690207244) (lf 1925283) (lf 1925283))) (node (node (lf 112710479093893) (lf 3375425) (lf 6789194542823244169252) (lf 112710479093893)) (node (lf 35737416622121) (lf 1080976068271767619) (lf 35737416622121) (lf 35737416622121)) (node (lf 59928820162573) (lf 954868679756480552) (lf 59928820162573) (lf 59928820162573)) (node (lf 1941739) (lf 91269867536422) (lf 1941739) (lf 1941739))) (node (node (lf 47832447049751) (lf 3391869) (lf 9002902921859335503928) (lf 47832447049751)) (node (lf 65424633159703) (lf 105563719991326) (lf 65424633159703) (lf 65424633159703)) (node (lf 6241820741) (lf 1116988373153202222) (lf 6241820741) (lf 6241820741)) (node (lf 1990771) (lf 6789068426640514777096) (lf 1990771) (lf 1990771))) (node (node (lf 319523) (lf 819744752848519196) (lf 319523) (lf 319523)) (node (lf 1564861) (lf 116560447045686) (lf 1564861) (lf 1564861)) (node (lf 1826971) (lf 8855446067257749012544) (lf 1826971) (lf 1826971)) (node (lf 16577650871) (lf 7305577262904345001996) (lf 16577650871) (lf 16577650871)))) (node (node (node (lf 2617319431) (lf 3424537) (lf 9076536755975767752724) (lf 2617319431)) (node (lf 90673421238057828838834188) (lf 864790095440904244) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 118210990497927) (lf 9150359766565317345310) (lf 118210990497927) (lf 118210990497927)) (node (lf 16443580645) (lf 747682759824424974) (lf 16443580645) (lf 16443580645))) (node (node (lf 96217938911371) (lf 3391821) (lf 1107975676206022692) (lf 96217938911371)) (node (lf 1080969475564880044) (lf 963886881576763476) (lf 1080969475564880044) (lf 1080969475564880044)) (node (lf 1062970472097464460) (lf 963886874261880872) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 139104127639757) (lf 891813891691561016) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 188437) (lf 11678277678) (lf 8560226107782356140102) (lf 188437)) (node (lf 135801968418983) (lf 13690830888) (lf 135801968418983) (lf 135801968418983)) (node (lf 7986667591) (lf 9298023803242437673012) (lf 7986667591) (lf 7986667591)) (node (lf 68727329169461) (lf 6494001586253917896712) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 1026915284114751620) (lf 878296495940796446) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 4094074925) (lf 13422411848) (lf 4094074925) (lf 4094074925)) (node (lf 15101305045) (lf 9298276015816687157320) (lf 15101305045) (lf 15101305045)) (node (lf 8121032761) (lf 6494001588452941152268) (lf 8121032761) (lf 8121032761)))) (node (node (node (lf 13355901063) (lf 3260709) (lf 6125057705276382412822) (lf 13355901063)) (node (lf 8707655931444491223180) (lf 1135007169977540662) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 4899528713) (lf 7896107270340352737310) (lf 4899528713) (lf 4899528713)) (node (lf 15638257831) (lf 891797948303196180) (lf 15638257831) (lf 15638257831))) (node (node (lf 14161436819) (lf 3277145) (lf 9002803832771928522790) (lf 14161436819)) (node (lf 31339638464533) (lf 1117015863829921888) (lf 31339638464533) (lf 31339638464533)) (node (lf 44535523156041) (lf 7379562415175108132908) (lf 44535523156041) (lf 44535523156041)) (node (lf 9298240007368015970476) (lf 1044949473161969744) (lf 9298240007368015970476) (lf 9298240007368015970476))) (node (node (lf 1286173) (lf 13423370312) (lf 1286173) (lf 1286173)) (node (lf 66524816023607) (lf 117659287601196) (lf 66524816023607) (lf 66524816023607)) (node (lf 6510272597) (lf 9298239976024551850036) (lf 6510272597) (lf 6510272597)) (node (lf 136905641074869) (lf 7674674271766769500168) (lf 136905641074869) (lf 136905641074869))) (node (node (lf 819750800901554310) (lf 1134993975838007326) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 9298023808193998979228) (lf 15033172046) (lf 9298023808193998979228) (lf 9298023808193998979228)) (node (lf 6375989279) (lf 9150548947436481200212) (lf 6375989279) (lf 6375989279)) (node (lf 8389566557) (lf 891789696731480076) (lf 8389566557) (lf 8389566557))))) (node (node (node (node (lf 1597575) (lf 1729450434685173856) (lf 6493992582353198022670) (lf 1597575)) (node (lf 57727112224777) (lf 878297596391964716) (lf 57727112224777) (lf 57727112224777)) (node (lf 11806208975238779568176) (lf 774704900767809564) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 106994141370981130044981282) (lf 828747552714588168) (lf 106994141370981130044981282) (lf 106994141370981130044981282))) (node (node (lf 1155085) (lf 3424565) (lf 9002839852772854530070) (lf 1155085)) (node (lf 97318524477583) (lf 918844280247222307) (lf 97318524477583) (lf 97318524477583)) (node (lf 1044949476249747592) (lf 1080959575597105192) (lf 1044949476249747592) (lf 1044949476249747592)) (node (lf 136905372803301) (lf 90170355908644) (lf 136905372803301) (lf 136905372803301))) (node (node (lf 954862087049461892) (lf 3195253) (lf 1044931877553078320) (lf 954862087049461892)) (node (lf 103915996881045) (lf 10469621788) (lf 103915996881045) (lf 103915996881045)) (node (lf 131956429430988) (lf 9298239971626505338924) (lf 131956429430988) (lf 131956429430988)) (node (lf 7583965233) (lf 8707493781512778776584) (lf 7583965233) (lf 7583965233))) (node (node (lf 8191210140077751713934) (lf 16644333688) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 136351858475188) (lf 112162266251316) (lf 136351858475188) (lf 136351858475188)) (node (lf 761931) (lf 7822338327135587500096) (lf 761931) (lf 761931)) (node (lf 136905775538391) (lf 5460875833932270125068) (lf 136905775538391) (lf 136905775538391)))) (node (node (node (lf 4630683653) (lf 3211529) (lf 9003056021156922195982) (lf 4630683653)) (node (lf 26941055131685) (lf 864786796906020910) (lf 26941055131685) (lf 26941055131685)) (node (lf 97926681115943860034904130) (lf 7822320292945868685340) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (node (lf 8929278100447367282850) (lf 891797947766325260) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 918820095354028164) (lf 3178821) (lf 8707655926492527198244) (lf 918820095354028164)) (node (lf 62125695672361) (lf 116553870327875) (lf 62125695672361) (lf 62125695672361)) (node (lf 100344827885064449117683724) (lf 918844280247222312) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 1925291) (lf 1062940781927301158) (lf 1925291) (lf 1925291))) (node (node (lf 118209782145171) (lf 3383707) (lf 8707908139066776682552) (lf 118209782145171)) (node (lf 93696104703966975552176150) (lf 116558836432926) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 64327135043605) (lf 9150666020136072118318) (lf 64327135043605) (lf 64327135043605)) (node (lf 16443662547) (lf 8559964864919107715080) (lf 16443662547) (lf 16443662547))) (node (node (lf 1466531) (lf 918820090991370268) (lf 1466531) (lf 1466531)) (node (lf 1564851) (lf 136351656640566) (lf 1564851) (lf 1564851)) (node (lf 999920077649821850) (lf 9298239982621621616704) (lf 999920077649821850) (lf 999920077649821850)) (node (lf 66528440393833) (lf 6124994649384040972300) (lf 66528440393833) (lf 66528440393833)))) (node (node (node (lf 4764852231) (lf 3473693) (lf 7305703368091958116372) (lf 4764852231)) (node (lf 130304007577771) (lf 1080962877555081268) (lf 130304007577771) (lf 130304007577771)) (node (lf 1035937878814244998) (lf 9297969747952281223198) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 16443547813) (lf 891797947900542990) (lf 16443547813) (lf 16443547813))) (node (node (lf 95667109314694) (lf 3539277) (lf 9076689887159191650340) (lf 95667109314694)) (node (lf 3691421747) (lf 1117009268907638868) (lf 3691421747) (lf 3691421747)) (node (lf 52232238784583) (lf 1008923970718318632) (lf 52232238784583) (lf 52232238784583)) (node (lf 132507057823949) (lf 108862053597252) (lf 132507057823949) (lf 132507057823949))) (node (node (lf 3825377289) (lf 12080144436) (lf 9076861048134287851600) (lf 3825377289)) (node (lf 9076653869361651925158) (lf 15033172008) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 65426780905495) (lf 8855337974269622157364) (lf 65426780905495) (lf 65426780905495)) (node (lf 112434676557187076642734132) (lf 8560036922513145774088) (lf 112434676557187076642734132) (lf 112434676557187076642734132))) (node (node (lf 25841275035655) (lf 819744752982736926) (lf 25841275035655) (lf 25841275035655)) (node (lf 8389107757) (lf 131954818023496) (lf 8389107757) (lf 8389107757)) (node (lf 14832804045) (lf 9150539935839179931724) (lf 14832804045) (lf 14832804045)) (node (lf 136905641238713) (lf 8707610877302113878028) (lf 136905641238713) (lf 136905641238713)))) (node (node (node (lf 4899282953) (lf 3211559) (lf 7305649325995941199894) (lf 4899282953)) (node (lf 1433647) (lf 105564055650368) (lf 1433647) (lf 1433647)) (node (lf 44535120437257) (lf 9150503881753393463326) (lf 44535120437257) (lf 44535120437257)) (node (lf 16577781959) (lf 1098963531162615828) (lf 16577781959) (lf 16577781959))) (node (node (lf 46731190509587) (lf 3473755) (lf 8707691956389057855526) (lf 46731190509587)) (node (lf 93089501971846011145191444) (lf 1117024659922944112) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 62127843434569) (lf 9150449846254446313516) (lf 62127843434569) (lf 62127843434569)) (node (lf 16175161519) (lf 1062977065811017832) (lf 16175161519) (lf 16175161519))) (node (node (lf 85837127663780156267462668) (lf 13691805772) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 35737953542185) (lf 138550008840236) (lf 35737953542185) (lf 35737953542185)) (node (lf 6510272585) (lf 9298023804341949300790) (lf 6510272585) (lf 6510272585)) (node (lf 134705544077493) (lf 891787497708224520) (lf 134705544077493) (lf 134705544077493))) (node (node (lf 8486322024707295297670) (lf 98966985670696) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 4362592287) (lf 117661971955796) (lf 4362592287) (lf 4362592287)) (node (lf 1827031) (lf 9150666047623862812768) (lf 1827031) (lf 1827031)) (node (lf 139104597409980) (lf 8560181039900245147660) (lf 139104597409980) (lf 139104597409980)))))) (node (node (node (node (node (lf 155653) (lf 16510599358) (lf 9003056020057410568204) (lf 155653)) (node (lf 31339370061863) (lf 109964249595944) (lf 31339370061863) (lf 31339370061863)) (node (lf 12953575599) (lf 123159664394326) (lf 12953575599) (lf 12953575599)) (node (lf 794705) (lf 90170356359204) (lf 794705) (lf 794705))) (node (node (lf 109960357789828) (lf 3391789) (lf 6494001593950499291158) (lf 109960357789828)) (node (lf 25841409253391) (lf 963875884313002048) (lf 25841409253391) (lf 25841409253391)) (node (lf 5436416009) (lf 9150666011339979096094) (lf 5436416009) (lf 5436416009)) (node (lf 66528037642281) (lf 828747553654112278) (lf 66528037642281) (lf 66528037642281))) (node (node (lf 46732801187861) (lf 3162467) (lf 8707908129171172032550) (lf 46732801187861)) (node (lf 101716973740197) (lf 1135043453861691459) (lf 101716973740197) (lf 101716973740197)) (node (lf 62128917192777) (lf 8265042159511796252716) (lf 62128917192777) (lf 62128917192777)) (node (lf 1892527) (lf 1108015261108060268) (lf 1892527) (lf 1892527))) (node (node (lf 121506572181645) (lf 14227767363) (lf 121506572181645) (lf 121506572181645)) (node (lf 8120639541) (lf 112161863598126) (lf 8120639541) (lf 8120639541)) (node (lf 991319) (lf 954863182198456374) (lf 991319) (lf 991319)) (node (lf 9298262528114529304756) (lf 1107960283043233800) (lf 9298262528114529304756) (lf 9298262528114529304756)))) (node (node (node (lf 1597587) (lf 3195139) (lf 8560027918612425900046) (lf 1597587)) (node (lf 1400875) (lf 918841537910636588) (lf 1400875) (lf 1400875)) (node (lf 12953559217) (lf 7379472334386467536924) (lf 12953559217) (lf 12953559217)) (node (lf 1876131) (lf 1062934733338279944) (lf 1876131) (lf 1876131))) (node (node (lf 9887797112474035109892) (lf 3473719) (lf 6789149506826970382372) (lf 9887797112474035109892)) (node (lf 12819226791) (lf 954873077803057219) (lf 12819226791) (lf 12819226791)) (node (lf 5302214667) (lf 1116991671687872552) (lf 5302214667) (lf 5302214667)) (node (lf 1117024664621465828) (lf 1044925283906158628) (lf 1117024664621465828) (lf 1117024664621465828))) (node (node (lf 5838659603) (lf 3277175) (lf 891813885987291192) (lf 5838659603)) (node (lf 9002839869819446395028) (lf 136349911810076) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 14430150867) (lf 8855301942174068244526) (lf 14430150867) (lf 14430150867)) (node (lf 16175145137) (lf 6789041405042750504968) (lf 16175145137) (lf 16175145137))) (node (node (lf 12886196380) (lf 16913031292) (lf 12886196380) (lf 12886196380)) (node (lf 1007677) (lf 131953475846196) (lf 1007677) (lf 1007677)) (node (lf 104576584825608356753915930) (lf 954868679756595264) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 136905775440087) (lf 639588117464072204) (lf 136905775440087) (lf 136905775440087)))) (node (node (node (lf 10000375941) (lf 3195149) (lf 6789077440436839301140) (lf 10000375941)) (node (lf 59926672416781) (lf 954858784151855150) (lf 59926672416781) (lf 59926672416781)) (node (lf 1630279) (lf 8855392004271011168284) (lf 1630279) (lf 1630279)) (node (lf 7047258149) (lf 1107970729880502284) (lf 7047258149) (lf 7047258149))) (node (node (lf 1171471) (lf 3162439) (lf 8560118002699601379364) (lf 1171471)) (node (lf 106114751783085) (lf 123158389325902) (lf 106114751783085) (lf 106114751783085)) (node (lf 130305886871693) (lf 1080973869248479272) (lf 130305886871693) (lf 130305886871693)) (node (lf 68727060930637) (lf 891809493645049904) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 819742003734659206) (lf 10940039198) (lf 1044943972181000260) (lf 819742003734659206)) (node (lf 105015777091751) (lf 138549069316126) (lf 105015777091751) (lf 105015777091751)) (node (lf 1098999269653364884) (lf 9150404814656219037748) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 1108019665060905138) (lf 6789140484234552836104) (lf 1108019665060905138) (lf 1108019665060905138))) (node (node (lf 88255274414891845003001860) (lf 1080953531236483100) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 1400987) (lf 116561118134336) (lf 1400987) (lf 1400987)) (node (lf 6510321693) (lf 8265096218100487585864) (lf 6510321693) (lf 6510321693)) (node (lf 8121131113) (lf 738667309266403340) (lf 8121131113) (lf 8121131113)))) (node (node (node (lf 10134560903) (lf 3440927) (lf 9002839851673342902292) (lf 10134560903)) (node (lf 103915728511117) (lf 864791188510081078) (lf 103915728511117) (lf 103915728511117)) (node (lf 4899528773) (lf 7379562407478526738462) (lf 4899528773) (lf 4899528773)) (node (lf 7047274535) (lf 1107970730014720014) (lf 7047274535) (lf 7047274535))) (node (node (lf 1543675923) (lf 3211601) (lf 9076843009546522525732) (lf 1543675923)) (node (lf 12148170899) (lf 1080981565829988419) (lf 12148170899) (lf 12148170899)) (node (lf 12322848423588720623686) (lf 1135043453861691432) (lf 12322848423588720623686) (lf 12322848423588720623686)) (node (lf 139104127590605) (lf 134150821412932) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 1269787) (lf 13087719478) (lf 1269787) (lf 1269787)) (node (lf 1515577) (lf 98967589650476) (lf 1515577) (lf 1515577)) (node (lf 135804116066455) (lf 7896161325630509187124) (lf 135804116066455) (lf 135804116066455)) (node (lf 139104664576181) (lf 7305703361494888349704) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 88859811120685952419553314) (lf 954849988058832926) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 16980123837) (lf 117661435084876) (lf 16980123837) (lf 16980123837)) (node (lf 16980353181) (lf 1080980466318344270) (lf 16980353181) (lf 16980353181)) (node (lf 136905708339384) (lf 8707655913298387664908) (lf 136905708339384) (lf 136905708339384))))) (node (node (node (node (lf 1138821) (lf 8389533793) (lf 6789068429939049660430) (lf 1138821)) (node (lf 57728185999399) (lf 116559171977256) (lf 57728185999399) (lf 57728185999399)) (node (lf 12819292319) (lf 131956428636256) (lf 12819292319) (lf 12819292319)) (node (lf 843877) (lf 698134917183275016) (lf 843877) (lf 843877))) (node (node (lf 1006739467) (lf 3457327) (lf 792716002353086486) (lf 1006739467)) (node (lf 11142049619144025096206) (lf 1080969474624847936) (lf 11142049619144025096206) (lf 11142049619144025096206)) (node (lf 114912455614601) (lf 864785690750451752) (lf 114912455614601) (lf 114912455614601)) (node (lf 108807751488355205487820840) (lf 1044920335768289302) (lf 108807751488355205487820840) (lf 108807751488355205487820840))) (node (node (lf 99516339626117) (lf 3211625) (lf 828759093023277104) (lf 99516339626117)) (node (lf 134702322573477) (lf 94568469331996) (lf 134702322573477) (lf 134702322573477)) (node (lf 12396716473473078755400) (lf 8265060173910305767468) (lf 12396716473473078755400) (lf 12396716473473078755400)) (node (lf 62129722695729) (lf 6124949611188743929864) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 10551960965571011592206) (lf 14362894422) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 106115288719541) (lf 123156980039726) (lf 106115288719541) (lf 106115288719541)) (node (lf 696393) (lf 9150666024534118629430) (lf 696393) (lf 696393)) (node (lf 65428660084791) (lf 9002902895471056437256) (lf 65428660084791) (lf 65428660084791)))) (node (node (node (lf 1409359877) (lf 3326211) (lf 6494001589552452780046) (lf 1409359877)) (node (lf 11745468587) (lf 1080958479508570156) (lf 11745468587) (lf 11745468587)) (node (lf 581699) (lf 9150368772665060474908) (lf 581699) (lf 581699)) (node (lf 1892515) (lf 698139315498287116) (lf 1892515) (lf 1892515))) (node (node (lf 112710479093899) (lf 3506491) (lf 8560036937906308562980) (lf 112710479093899)) (node (lf 26941189365801) (lf 954875276826345539) (lf 26941189365801) (lf 26941189365801)) (node (lf 1679437) (lf 1080963973643681832) (lf 1679437) (lf 1679437)) (node (lf 1117024664621449416) (lf 792724804284579878) (lf 1117024664621449416) (lf 1117024664621449416))) (node (node (lf 30238650327059) (lf 3187075) (lf 1098979471933341752) (lf 30238650327059)) (node (lf 31339772796967) (lf 95668115193886) (lf 31339772796967) (lf 31339772796967)) (node (lf 8929188018558074372242) (lf 7822338317239982850094) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 132507057660081) (lf 9002650693891923230728) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 15033958558) (lf 774708756574732316) (lf 15033958558) (lf 15033958558)) (node (lf 417835) (lf 109963377180726) (lf 417835) (lf 417835)) (node (lf 1810587) (lf 8855392024062220468288) (lf 1810587) (lf 1810587)) (node (lf 16577880247) (lf 6051198665889813790732) (lf 16577880247) (lf 16577880247)))) (node (node (node (lf 1105927) (lf 3244303) (lf 7305649324896429572116) (lf 1105927)) (node (lf 90673421238059478307651620) (lf 1135002771931029550) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 98530627489893313900199942) (lf 1080950779504033822) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 7852564517) (lf 738668406630473742) (lf 7852564517) (lf 7852564517))) (node (node (lf 9961593105863866925062) (lf 3293511) (lf 936838887815807012) (lf 9961593105863866925062)) (node (lf 105564995961004) (lf 138546787237955) (lf 105564995961004) (lf 105564995961004)) (node (lf 990906280989769868) (lf 1135019264605519912) (lf 990906280989769868) (lf 990906280989769868)) (node (lf 139104396091627) (lf 1098975076504469552) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 963870386419851398) (lf 11544059948) (lf 1062963868517138500) (lf 963870386419851398)) (node (lf 135802102669479) (lf 12214255656) (lf 135802102669479) (lf 135802102669479)) (node (lf 1761367) (lf 8265006135112823734324) (lf 1761367) (lf 1761367)) (node (lf 68727597867061) (lf 8560027915313891016712) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 125905692565637) (lf 1134992876326379548) (lf 125905692565637) (lf 125905692565637)) (node (lf 4362575917) (lf 136352327729216) (lf 4362575917) (lf 4362575917)) (node (lf 8389369933) (lf 9298122893429356281928) (lf 8389369933) (lf 8389369933)) (node (lf 991337) (lf 8707601870102859120652) (lf 991337) (lf 991337)))) (node (node (node (lf 11208351879) (lf 3178789) (lf 8707800032884510294036) (lf 11208351879)) (node (lf 130303739076749) (lf 1008906383028650038) (lf 130303739076749) (lf 130303739076749)) (node (lf 57729796874311) (lf 7527172388865490616350) (lf 57729796874311) (lf 57729796874311)) (node (lf 1908967) (lf 792718756500865044) (lf 1908967) (lf 1908967))) (node (node (lf 14161191059) (lf 3408215) (lf 7674638259462424887334) (lf 14161191059)) (node (lf 8929043885775664726162) (lf 1135024764781297750) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 12322848423588720590862) (lf 7527082324569524437036) (lf 12322848423588720590862) (lf 12322848423588720590862)) (node (lf 9298240007368016167116) (lf 1062958374113345606) (lf 9298240007368016167116) (lf 9298240007368016167116))) (node (node (lf 1302683) (lf 13422362659) (lf 1302683) (lf 1302683)) (node (lf 66524279136309) (lf 112161729380396) (lf 66524279136309) (lf 66524279136309)) (node (lf 1108003719927611542) (lf 8855401024664405458996) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 139104933028021) (lf 9002803816279254106120) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 100617059360903) (lf 1080950779504255006) (lf 100617059360903) (lf 100617059360903)) (node (lf 12684992669) (lf 138552156323916) (lf 12684992669) (lf 12684992669)) (node (lf 6510338079) (lf 1117024657037197390) (lf 6510338079) (lf 6510338079)) (node (lf 1007723) (lf 8560117989505461846028) (lf 1007723) (lf 1007723))))) (node (node (node (node (lf 1138823) (lf 8121098305) (lf 6493929531958414721038) (lf 1138823)) (node (lf 57727649128485) (lf 131952334995496) (lf 57727649128485) (lf 57727649128485)) (node (lf 1564831) (lf 138554572243056) (lf 1564831) (lf 1564831)) (node (lf 942183) (lf 738675560167014408) (lf 942183) (lf 942183))) (node (node (lf 11476787339) (lf 3309873) (lf 9002803823975835500566) (lf 11476787339)) (node (lf 97318524510351) (lf 1116999922857476160) (lf 97318524510351) (lf 97318524510351)) (node (lf 114362699792520) (lf 1080958476085461032) (lf 114362699792520) (lf 114362699792520)) (node (lf 108807751488355205353373736) (lf 747687708499165220) (lf 108807751488355205353373736) (lf 108807751488355205353373736))) (node (node (lf 810733704834072708) (lf 3506539) (lf 9002839867066505691184) (lf 810733704834072708)) (node (lf 101716973625493) (lf 105563585773596) (lf 101716973625493) (lf 101716973625493)) (node (lf 132506252353737) (lf 8855392013067104190508) (lf 132506252353737) (lf 132506252353737)) (node (lf 7584161873) (lf 7305541231908302716936) (lf 7584161873) (lf 7584161873))) (node (node (lf 10671546511) (lf 16107462768) (lf 10671546511) (lf 10671546511)) (node (lf 105565532897460) (lf 100067638165556) (lf 105565532897460) (lf 105565532897460)) (node (lf 991305) (lf 7822320312737077985344) (lf 991305) (lf 991305)) (node (lf 113038991888536552793096246) (lf 9076842994153359736840) (lf 113038991888536552793096246) (lf 113038991888536552793096246)))) (node (node (node (lf 2483134469) (lf 3514795) (lf 8560117990604973473806) (lf 2483134469)) (node (lf 15772016811) (lf 810743601377476654) (lf 15772016811) (lf 15772016811)) (node (lf 1663171) (lf 7822284264148849655836) (lf 1663171) (lf 1663171)) (node (lf 1990851) (lf 792718755963994124) (lf 1990851) (lf 1990851))) (node (node (lf 112711552835717) (lf 3408193) (lf 7305703376888051138596) (lf 112711552835717)) (node (lf 62125695688745) (lf 1080976073842098252) (lf 62125695688745) (lf 62125695688745)) (node (lf 59928551661581) (lf 1080969471201902632) (lf 59928551661581) (lf 59928551661581)) (node (lf 15906726091) (lf 891803996086911014) (lf 15906726091) (lf 15906726091))) (node (node (lf 84023517546408279781031942) (lf 3416479) (lf 8560226100085774745656) (lf 84023517546408279781031942)) (node (lf 93694038668630720082395158) (lf 109961766567966) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 7852433477) (lf 8855392014166615818286) (lf 7852433477) (lf 7852433477)) (node (lf 7986913395) (lf 6493929528659879837704) (lf 7986913395) (lf 7986913395))) (node (node (lf 1351843) (lf 819740898585133084) (lf 1351843) (lf 1351843)) (node (lf 1548467) (lf 117659958689846) (lf 1548467) (lf 1548467)) (node (lf 1728715) (lf 9150593972437638709312) (lf 1728715) (lf 1728715)) (node (lf 9150697582724241866934) (lf 7674512144379207122956) (lf 9150697582724241866934) (lf 9150697582724241866934)))) (node (node (node (lf 4764803079) (lf 3375389) (lf 6494001592850987663380) (lf 4764803079)) (node (lf 90673421238059478307602444) (lf 918833285130903604) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 127008023044231) (lf 7822203200455068467230) (lf 127008023044231) (lf 127008023044231)) (node (lf 15638241445) (lf 792718756098211854) (lf 15638241445) (lf 15638241445))) (node (node (lf 96217938911367) (lf 3440973) (lf 7674737337554715590692) (lf 96217938911367)) (node (lf 131954281685166) (lf 1080980466318344259) (lf 131954281685166) (lf 131954281685166)) (node (lf 1062970472298815628) (lf 1080980466318344232) (lf 1062970472298815628) (lf 1062970472298815628)) (node (lf 139104127639725) (lf 936849887965347896) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 3825393673) (lf 11677491246) (lf 8707800060372300988486) (lf 3825393673)) (node (lf 135801968418967) (lf 639016) (lf 135801968418967) (lf 135801968418967)) (node (lf 5839052823) (lf 7527172400960118521908) (lf 5839052823) (lf 5839052823)) (node (lf 112434676557187077582389332) (lf 6789149491433807593480) (lf 112434676557187077582389332) (lf 112434676557187077582389332))) (node (node (lf 1026919682161262724) (lf 783713201077731358) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 4094074909) (lf 116561655005256) (lf 4094074909) (lf 4094074909)) (node (lf 15101305037) (lf 1080976068271784012) (lf 15101305037) (lf 15101305037)) (node (lf 136905775554793) (lf 7305658327697637818380) (lf 136905775554793) (lf 136905775554793)))) (node (node (node (lf 13356032135) (lf 3309861) (lf 6493992586751244533782) (lf 13356032135)) (node (lf 8707709976289488486540) (lf 900825489529700416) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 57729259986953) (lf 8855337962174994251806) (lf 57729259986953) (lf 57729259986953)) (node (lf 2023655) (lf 936833944576983060) (lf 2023655) (lf 2023655))) (node (node (lf 7748434236364146507923) (lf 3359067) (lf 7305739406784581795878) (lf 7748434236364146507923)) (node (lf 64325255864357) (lf 1117015865977405536) (lf 64325255864357) (lf 64325255864357)) (node (lf 53331750412365) (lf 7822284272944942678060) (lf 53331750412365) (lf 53331750412365)) (node (lf 9298226494919463764140) (lf 1062963871671484496) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 10478020865789331144716) (lf 13690830883) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 3825655849) (lf 123156845821996) (lf 3825655849) (lf 3825655849)) (node (lf 5839167561) (lf 9298276004821570879540) (lf 5839167561) (lf 5839167561)) (node (lf 139104664461525) (lf 8560117987306438590472) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 1035927981531652258) (lf 94568939094056) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 1564735) (lf 16107044942) (lf 1564735) (lf 1564735)) (node (lf 15101321431) (lf 9150666041026793046100) (lf 15101321431) (lf 15101321431)) (node (lf 8389566525) (lf 1044912086343778316) (lf 8389566525) (lf 8389566525))))) (node (node (node (node (lf 1204363) (lf 1729450434685173824) (lf 6789140487533087719438) (lf 1204363)) (node (lf 31339370061833) (lf 810742501865848876) (lf 31339370061833) (lf 31339370061833)) (node (lf 12953575609) (lf 810733698323644444) (lf 12953575609) (lf 12953575609)) (node (lf 1892581) (lf 85221278515208) (lf 1892581) (lf 1892581))) (node (node (lf 24740957888523) (lf 3506485) (lf 1062931982679834646) (lf 24740957888523)) (node (lf 11879702695) (lf 918844280247222339) (lf 11879702695) (lf 11879702695)) (node (lf 127557309112456) (lf 864790088797028392) (lf 127557309112456) (lf 127557309112456)) (node (lf 132506789388489) (lf 891802890870751259) (lf 132506789388489) (lf 132506789388489))) (node (node (lf 7822230220957683957892) (lf 3277173) (lf 1062946276330995760) (lf 7822230220957683957892)) (node (lf 134702322458773) (lf 116558702215196) (lf 134702322458773) (lf 134702322458773)) (node (lf 131956429430984) (lf 7822230230848925761582) (lf 131956429430984) (lf 131956429430984)) (node (lf 16175177961) (lf 9076428662987640897544) (lf 16175177961) (lf 16175177961))) (node (node (lf 12953313437) (lf 16643981379) (lf 12953313437) (lf 12953313437)) (node (lf 136352328261814) (lf 12080234548) (lf 136352328261814) (lf 136352328261814)) (node (lf 1007709) (lf 8265060184905422045248) (lf 1007709) (lf 1007709)) (node (lf 136905775538359) (lf 5534662810227242549260) (lf 136905775538359) (lf 136905775538359)))) (node (node (node (lf 4630814725) (lf 3227913) (lf 9076861011850404134926) (lf 4630814725)) (node (lf 24741897609229) (lf 864786790463569966) (lf 24741897609229) (lf 24741897609229)) (node (lf 97926090784102505085681668) (lf 8855337961075482624028) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 1876069) (lf 936833944040112140) (lf 1876069) (lf 1876069))) (node (node (lf 918828891447050372) (lf 3195205) (lf 9002803831672416895012) (lf 918828891447050372)) (node (lf 62126769446957) (lf 117653516173347) (lf 62126769446957) (lf 62126769446957)) (node (lf 100344827939109294114947084) (lf 109956397858856) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 1941613) (lf 1098969578946330662) (lf 1941613) (lf 1941613))) (node (node (lf 100615985488007) (lf 3244417) (lf 9003056044246666379320) (lf 100615985488007)) (node (lf 93696104730989123407757334) (lf 117658348077086) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 102762974726246480931749908) (lf 9298239972726016966702) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 16443662515) (lf 8707538817509052563464) (lf 16443662515) (lf 16443662515))) (node (node (lf 1351717) (lf 85767142006812) (lf 1351717) (lf 1351717)) (node (lf 1564843) (lf 138550679928886) (lf 1564843) (lf 1564843)) (node (lf 1810525) (lf 9298276011418640646208) (lf 1810525) (lf 1810525)) (node (lf 8121147509) (lf 6789077436038792790028) (lf 8121147509) (lf 8121147509)))) (node (node (node (lf 2617434119) (lf 3490077) (lf 8560081965106489327636) (lf 2617434119)) (node (lf 95119232770189) (lf 1116991674574110772) (lf 95119232770189) (lf 95119232770189)) (node (lf 8486466154191170060422) (lf 7084369466302363254814) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 1099008067021611172) (lf 936833944174329870) (lf 1099008067021611172) (lf 1099008067021611172))) (node (node (lf 95668115988618) (lf 3408207) (lf 8560226089090658467876) (lf 95668115988618)) (node (lf 3557187603) (lf 1135023665269669972) (lf 3557187603) (lf 3557187603)) (node (lf 44535523106831) (lf 1080981565829988392) (lf 44535523106831) (lf 44535523106831)) (node (lf 132507057823917) (lf 108859906113604) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 172041) (lf 13087703092) (lf 9076861061328427384936) (lf 172041)) (node (lf 9076653869361651925142) (lf 16107044904) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 103367511432038389123694614) (lf 9298059832039456702516) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 139104933028083) (lf 8707610875103090622472) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 56628003282983) (lf 864780749256523806) (lf 56628003282983) (lf 56628003282983)) (node (lf 8389107741) (lf 136352864600136) (lf 8389107741) (lf 8389107741)) (node (lf 16980353237) (lf 9298113888429124780108) (lf 16980353237) (lf 16980353237)) (node (lf 136905708437736) (lf 6789194529629104635916) (lf 136905708437736) (lf 136905708437736)))) (node (node (node (lf 9740205152082650513412) (lf 3227943) (lf 7674584207470803320854) (lf 9740205152082650513412)) (node (lf 26941189349415) (lf 105558351306816) (lf 26941189349415) (lf 26941189349415)) (node (lf 7047028805) (lf 963857187447881758) (lf 7047028805) (lf 7047028805)) (node (lf 16577781927) (lf 1107970730417373204) (lf 16577781927) (lf 16577781927))) (node (node (lf 3557007381) (lf 3490139) (lf 9002839861568947552294) (lf 3557007381)) (node (lf 93091568025198314593337380) (lf 1117024657037197379) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 62128917192783) (lf 7527172396562072010796) (lf 62128917192783) (lf 62128917192783)) (node (lf 1974503) (lf 1099005862830047336) (lf 1974503) (lf 1974503))) (node (node (lf 10537312397) (lf 1335374) (lf 10537312397) (lf 10537312397)) (node (lf 4362543157) (lf 98967723868206) (lf 4362543157) (lf 4362543157)) (node (lf 8120967255) (lf 7896107283534492270646) (lf 8120967255) (lf 8120967255)) (node (lf 9298276040563618513108) (lf 936823494653018120) (lf 9298276040563618513108) (lf 9298276040563618513108))) (node (node (lf 26940786663461) (lf 100059182333987) (lf 26940786663461) (lf 26940786663461)) (node (lf 4228309039) (lf 123159530176596) (lf 4228309039) (lf 4228309039)) (node (lf 14967038111) (lf 9298240000213807661152) (lf 14967038111) (lf 14967038111)) (node (lf 139104597278908) (lf 8707754992490189996044) (lf 139104597278908) (lf 139104597278908)))))) (node (node (node (node (node (lf 90119) (lf 8389599345) (lf 9076861010750892507148) (lf 90119)) (node (lf 26940786663433) (lf 112161125400616) (lf 26940786663433) (lf 26940786663433)) (node (lf 12953575583) (lf 131955757547606) (lf 12953575583) (lf 12953575583)) (node (lf 15101321425) (lf 96767426125872) (lf 15101321425) (lf 15101321425))) (node (node (lf 13422895238) (lf 3457325) (lf 6789149499130388987926) (lf 13422895238)) (node (lf 34637770711055) (lf 963875879145463872) (lf 34637770711055) (lf 34637770711055)) (node (lf 57729796874249) (lf 9298239963929923944478) (lf 57729796874249) (lf 57729796874249)) (node (lf 62129453998121) (lf 85222218039318) (lf 62129453998121) (lf 62129453998121))) (node (node (lf 99516339626131) (lf 3195235) (lf 9003056034351061729318) (lf 99516339626131)) (node (lf 101716973740181) (lf 1135043458626453624) (lf 101716973740181) (lf 101716973740181)) (node (lf 12396644407632502292552) (lf 8855337969871575646252) (lf 12396644407632502292552) (lf 12396644407632502292552)) (node (lf 131957100691630) (lf 1108015258960576620) (lf 131957100691630) (lf 131957100691630))) (node (node (lf 8117414155484147122316) (lf 14228676692) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 4362543145) (lf 11677581358) (lf 4362543145) (lf 4362543145)) (node (lf 6510256201) (lf 8855392018564662329398) (lf 6510256201) (lf 6510256201)) (node (lf 9298276040562678857908) (lf 7674737322161552801800) (lf 9298276040562678857908) (lf 9298276040562678857908)))) (node (node (node (lf 7158066364012550996100) (lf 3219847) (lf 8707601871202370748430) (lf 7158066364012550996100)) (node (lf 3154485291) (lf 94568939372588) (lf 3154485291) (lf 3154485291)) (node (lf 12953526449) (lf 7527046286976412385308) (lf 12953526449) (lf 12953526449)) (node (lf 1925351) (lf 1098963530357309448) (lf 1925351) (lf 1925351))) (node (node (lf 9887797121270128132100) (lf 3359035) (lf 747687702660694052) (lf 9887797121270128132100)) (node (lf 11745419407) (lf 1080973869248479299) (lf 11745419407) (lf 11745419407)) (node (lf 15772262603) (lf 1135006070465789992) (lf 15772262603) (lf 15772262603)) (node (lf 1080992019110461640) (lf 1062939682415673380) (lf 1080992019110461640) (lf 1080992019110461640))) (node (node (lf 3691241495) (lf 3309943) (lf 936849882932084792) (lf 3691241495)) (node (lf 9002857884217955877012) (lf 138548935098396) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 14295916691) (lf 9150449847353957941294) (lf 14295916691) (lf 14295916691)) (node (lf 16174948529) (lf 7674485120582419595272) (lf 16174948529) (lf 16174948529))) (node (node (lf 15033680028) (lf 734173611149213724) (lf 15033680028) (lf 15033680028)) (node (lf 516147) (lf 136351522422836) (lf 516147) (lf 516147)) (node (lf 1827037) (lf 1080969471202017344) (lf 1827037) (lf 1827037)) (node (lf 136905775440055) (lf 7305550241306580729868) (lf 136905775440055) (lf 136905775440055)))) (node (node (node (lf 11074117765) (lf 3244301) (lf 6125057704176870785044) (lf 11074117765)) (node (lf 33538124849165) (lf 1008901984982138926) (lf 33538124849165) (lf 33538124849165)) (node (lf 47834058006599) (lf 9298113862040845713436) (lf 47834058006599) (lf 47834058006599)) (node (lf 7315693637) (lf 698139315632504846) (lf 7315693637) (lf 7315693637))) (node (node (lf 43433863667727) (lf 3211591) (lf 8707691955289546227748) (lf 43433863667727)) (node (lf 132503030849709) (lf 131948912164931) (lf 132503030849709) (lf 132503030849709)) (node (lf 130306960662733) (lf 1135017065582231592) (lf 130306960662733) (lf 130306960662733)) (node (lf 68727060930605) (lf 936845489918836784) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 963857191810515078) (lf 10603749406) (lf 1062958370958917700) (lf 963857191810515078)) (node (lf 105015777091735) (lf 11543085096) (lf 105015777091735) (lf 105015777091735)) (node (lf 134154714497172) (lf 7379562419573154644020) (lf 134154714497172) (lf 134154714497172)) (node (lf 2007157) (lf 738665110243147784) (lf 2007157) (lf 2007157))) (node (node (lf 88255274414894044026257412) (lf 1116982328255512604) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 855787295240175770) (lf 117660629778496) (lf 855787295240175770) (lf 855787295240175770)) (node (lf 6241820749) (lf 8855392028460266979400) (lf 6241820749) (lf 6241820749)) (node (lf 991349) (lf 7305649320498383061004) (lf 991349) (lf 991349)))) (node (node (node (lf 11208302727) (lf 3473695) (lf 9076626827968315326484) (lf 11208302727)) (node (lf 130304812916909) (lf 954863182198366262) (lf 130304812916909) (lf 130304812916909)) (node (lf 57729259987013) (lf 8855301933377975222302) (lf 57729259987013) (lf 57729259987013)) (node (lf 7986798663) (lf 698140415546802196) (lf 7986798663) (lf 7986798663))) (node (node (lf 5570224147) (lf 3244369) (lf 9076861023945032040484) (lf 5570224147)) (node (lf 16308936883) (lf 1080981571400237142) (lf 16308936883) (lf 16308936883)) (node (lf 100948774286038799349235726) (lf 783720898397323308) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 139104127590573) (lf 135250333057092) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 237595) (lf 12886237248) (lf 237595) (lf 237595)) (node (lf 35737953558581) (lf 100067101294636) (lf 35737953558581) (lf 35737953558581)) (node (lf 1108007568553951430) (lf 8265096207105371308084) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 134706483601589) (lf 7674638242969750470664) (lf 134706483601589) (lf 134706483601589))) (node (node (lf 88859811084653856798556166) (lf 963859941058854942) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 12685058221) (lf 123158993305676) (lf 12685058221) (lf 12685058221)) (node (lf 1826911) (lf 1117009263874179150) (lf 1826911) (lf 1826911)) (node (lf 136905574121656) (lf 9002803818478277361676) (lf 136905574121656) (lf 136905574121656))))) (node (node (node (node (lf 1204357) (lf 8389533761) (lf 9002677718788222386190) (lf 1204357)) (node (lf 57727112241161) (lf 116561319460904) (lf 57727112241161) (lf 57727112241161)) (node (lf 1564855) (lf 136354475212896) (lf 1564855) (lf 1564855)) (node (lf 942181) (lf 698136016694919176) (lf 942181) (lf 942181))) (node (node (lf 9597722763) (lf 3506479) (lf 7305703369191469744150) (lf 9597722763)) (node (lf 11142112670088899674126) (lf 1080969471201927232) (lf 11142112670088899674126) (lf 11142112670088899674126)) (node (lf 128106595147913) (lf 900814488306286632) (lf 128106595147913) (lf 128106595147913)) (node (lf 108807456308923179341512744) (lf 1062934734277804054) (lf 108807456308923179341512744) (lf 108807456308923179341512744))) (node (node (lf 117108525670533) (lf 3228009) (lf 7305739412282139934768) (lf 117108525670533)) (node (lf 103916265447589) (lf 95667980976156) (lf 103916265447589) (lf 103916265447589)) (node (lf 123709085556937) (lf 9298077842039919706156) (lf 123709085556937) (lf 123709085556937)) (node (lf 7584194641) (lf 6493884492663606050824) (lf 7584194641) (lf 7584194641))) (node (node (lf 10551960982613777399830) (lf 15033720928) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 136901614297269) (lf 131953073193006) (lf 136901614297269) (lf 136901614297269)) (node (lf 991317) (lf 9298276005921082507318) (lf 991317) (lf 991317)) (node (lf 13798705064518622167126) (lf 8560226073697495678984) (lf 13798705064518622167126) (lf 13798705064518622167126)))) (node (node (node (lf 2483101701) (lf 3350935) (lf 6789149494732342476814) (lf 2483101701)) (node (lf 11611234443) (lf 1116987276527599660) (lf 11611234443) (lf 11611234443)) (node (lf 614467) (lf 7379508363183486566428) (lf 614467) (lf 614467)) (node (lf 1990891) (lf 698140415009931276) (lf 1990891) (lf 1990891))) (node (node (lf 112711552835723) (lf 3522875) (lf 8707610890496253411364) (lf 112711552835723)) (node (lf 35737416622125) (lf 1008918479804039244) (lf 35737416622125) (lf 35737416622125)) (node (lf 59928820162629) (lf 1116992771199516712) (lf 59928820162629) (lf 59928820162629)) (node (lf 1925227) (lf 828753601303609382) (lf 1925227) (lf 1925227))) (node (node (lf 47830836371475) (lf 3219847) (lf 8560181064089500958776) (lf 47830836371475)) (node (lf 31339772698647) (lf 98966650126366) (lf 31339772698647) (lf 31339772698647)) (node (lf 1744981) (lf 9150503890549486485550) (lf 1744981) (lf 1744981)) (node (lf 132506789224625) (lf 5534689829625983565832) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 15033958556) (lf 783715955829489692) (lf 15033958556) (lf 15033958556)) (node (lf 1007667) (lf 112162400469046) (lf 1007667) (lf 1007667)) (node (lf 1827027) (lf 9150539929242110165056) (lf 1827027) (lf 1827027)) (node (lf 16577781975) (lf 6789068428839538032652) (lf 16577781975) (lf 16577781975)))) (node (node (node (lf 1006706695) (lf 3277079) (lf 7674584206371291693076) (lf 1006706695)) (node (lf 90673421184014633310388236) (lf 1135014320159031342) (lf 90673421184014633310388236) (lf 90673421184014633310388236)) (node (lf 98531217785703672605851654) (lf 7379472335485979164702) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 6778560549) (lf 738675560569667598) (lf 6778560549) (lf 6778560549))) (node (node (lf 9961593105864873598986) (lf 3342663) (lf 1062939679261229092) (lf 9961593105864873598986)) (node (lf 1080969475564880044) (lf 963886879429279828) (lf 1080969475564880044) (lf 1080969475564880044)) (node (lf 1062963875027697804) (lf 123151745400872) (lf 1062963875027697804) (lf 1062963875027697804)) (node (lf 132507057873101) (lf 1107982275759226928) (lf 132507057873101) (lf 132507057873101))) (node (node (lf 7896026205551422750854) (lf 11543273516) (lf 1062977062656868420) (lf 7896026205551422750854)) (node (lf 135802102669463) (lf 12885426216) (lf 135802102669463) (lf 135802102669463)) (node (lf 5839151175) (lf 8855301945472603127860) (lf 5839151175) (lf 5839151175)) (node (lf 66528305913909) (lf 8707601867903835865096) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 810742502000967812) (lf 89620801191966) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 4362575901) (lf 138551351017536) (lf 4362575901) (lf 4362575901)) (node (lf 6241755165) (lf 9150666034429723279432) (lf 6241755165) (lf 6241755165)) (node (lf 8121032761) (lf 9002749775282748817420) (lf 8121032761) (lf 8121032761)))) (node (node (node (lf 13355835527) (lf 3195173) (lf 9003056024455457079316) (lf 13355835527)) (node (lf 6936768500368374268044) (lf 1080963977066709046) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 44535120453641) (lf 900806792127774750) (lf 44535120453641) (lf 44535120453641)) (node (lf 16577798375) (lf 828747553519894548) (lf 16577798375) (lf 16577798375))) (node (node (lf 12013723795) (lf 3424599) (lf 8560081975002093977638) (lf 12013723795)) (node (lf 1482805) (lf 1135024762163740739) (lf 1482805) (lf 1482805)) (node (lf 12322848423038629232654) (lf 7822230229749414133804) (lf 12322848423038629232654) (lf 12322848423038629232654)) (node (lf 9298240007368016167084) (lf 1098987171132375110) (lf 9298240007368016167084) (lf 9298240007368016167084))) (node (node (lf 1269907) (lf 13423108168) (lf 1269907) (lf 1269907)) (node (lf 35737953558569) (lf 11543363628) (lf 35737953558569) (lf 35737953558569)) (node (lf 1108007568553853078) (lf 8855446060660679245876) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 136905641205973) (lf 828737102790721544) (lf 136905641205973) (lf 136905641205973))) (node (node (lf 127005875364007) (lf 1116979577060089886) (lf 127005875364007) (lf 127005875364007)) (node (lf 16980091053) (lf 14227767374) (lf 16980091053) (lf 16980091053)) (node (lf 6376054863) (lf 1135039055815114830) (lf 6376054863) (lf 6376054863)) (node (lf 2072701) (lf 8707691942095406694412) (lf 2072701) (lf 2072701))))) (node (node (node (node (lf 1204359) (lf 8120967233) (lf 6789077437138304417806) (lf 1204359)) (node (lf 31338833158153) (lf 138549404860456) (lf 31338833158153) (lf 31338833158153)) (node (lf 1581121) (lf 138555109113976) (lf 1581121) (lf 1581121)) (node (lf 843843) (lf 747682759421771784) (lf 843843) (lf 843843))) (node (node (lf 13624500363) (lf 3375413) (lf 8560117995003019984918) (lf 13624500363)) (node (lf 11879702699) (lf 1135012670153392192) (lf 11879702699) (lf 11879702699)) (node (lf 1044949476249747592) (lf 1135001672419213352) (lf 1044949476249747592) (lf 1044949476249747592)) (node (lf 136905372803303) (lf 792723704772952100) (lf 136905372803303) (lf 136905372803303))) (node (node (lf 954848892909928580) (lf 3285391) (lf 891809487940780080) (lf 954848892909928580)) (node (lf 134702591025317) (lf 109961632350236) (lf 134702591025317) (lf 134702591025317)) (node (lf 1080987069898653896) (lf 8855446056262632734764) (lf 1080987069898653896) (lf 1080987069898653896)) (node (lf 7584161841) (lf 7674476113383164837896) (lf 7584161841) (lf 7584161841))) (node (node (lf 12819095703) (lf 16107044931) (lf 12819095703) (lf 12819095703)) (node (lf 1116998273120780468) (lf 105565196386356) (lf 1116998273120780468) (lf 1116998273120780468)) (node (lf 12691900407449786155080) (lf 8855337980866691924032) (lf 12691900407449786155080) (lf 12691900407449786155080)) (node (lf 13798705064517816729654) (lf 9003074032256896827400) (lf 13798705064517816729654) (lf 13798705064517816729654)))) (node (node (node (lf 4630618117) (lf 3547567) (lf 9002839848374808018958) (lf 4630618117)) (node (lf 8633859947400709554314) (lf 810743594935025710) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 1728707) (lf 9150449837458353291292) (lf 1728707) (lf 1728707)) (node (lf 1990819) (lf 828747552983023628) (lf 1990819) (lf 1990819))) (node (node (lf 112711552966797) (lf 3440961) (lf 7674638258362913259556) (lf 112711552966797)) (node (lf 62126769446959) (lf 1117004865827602499) (lf 62126769446959) (lf 62126769446959)) (node (lf 100344827939109294114947140) (lf 1116998268757737512) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 15906726059) (lf 936839992360697894) (lf 15906726059) (lf 15906726059))) (node (node (lf 100615985488019) (lf 3506557) (lf 8707800052675719594040) (lf 100615985488019)) (node (lf 93696104730989123407855654) (lf 112160789856286) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 5704818709) (lf 9150539919346505515054) (lf 5704818709) (lf 5704818709)) (node (lf 7852679251) (lf 6789077433839769534472) (lf 7852679251) (lf 7852679251))) (node (node (lf 1368227) (lf 864780749122306076) (lf 1368227) (lf 1368227)) (node (lf 1548459) (lf 123157516910646) (lf 1548459) (lf 1548459)) (node (lf 1728667) (lf 9298167925027583557696) (lf 1728667) (lf 1728667)) (node (lf 2039929) (lf 8707529812508821061644) (lf 2039929) (lf 2039929)))) (node (node (node (lf 1543626759) (lf 3391773) (lf 6789149498030877360148) (lf 1543626759)) (node (lf 97318390292645) (lf 98961281540148) (lf 97318390292645) (lf 97318390292645)) (node (lf 1035945575462789314) (lf 7084360459103108497438) (lf 1035945575462789314) (lf 1035945575462789314)) (node (lf 16443613413) (lf 828747553117241358) (lf 16443613413) (lf 16443613413))) (node (node (lf 783713206178758790) (lf 3457357) (lf 8707755005684329529380) (lf 783713206178758790)) (node (lf 131954281685164) (lf 1117009266760155220) (lf 131954281685164) (lf 131954281685164)) (node (lf 44535523139655) (lf 1117009263874179112) (lf 44535523139655) (lf 44535523139655)) (node (lf 130307900154029) (lf 1044936279022436408) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 188425) (lf 13087653934) (lf 9076861042636729712710) (lf 188425)) (node (lf 135801968320663) (lf 14227767336) (lf 135801968320663) (lf 135801968320663)) (node (lf 7986667543) (lf 7822320306140008218676) (lf 7986667543) (lf 7986667543)) (node (lf 112434676557187077582258228) (lf 747672309497905160) (lf 112434676557187077582258228) (lf 112434676557187077582258228))) (node (node (lf 1368103) (lf 810737553727979550) (lf 1368103) (lf 1368103)) (node (lf 8389107765) (lf 117661166649416) (lf 8389107765) (lf 8389107765)) (node (lf 16980386013) (lf 8265096220299510841420) (lf 16980386013) (lf 16980386013)) (node (lf 136905775554745) (lf 7674593209172499939340) (lf 136905775554745) (lf 136905775554745)))) (node (node (node (lf 7305658333200028598407) (lf 3326245) (lf 6789140491931134230550) (lf 7305658333200028598407)) (node (lf 8707709974640019669132) (lf 918839888039215168) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 5436416069) (lf 9298059819944828796958) (lf 5436416069) (lf 5436416069)) (node (lf 1892551) (lf 1044920335634071572) (lf 1892551) (lf 1892551))) (node (node (lf 1220629) (lf 3391835) (lf 7674674288259443916838) (lf 1220629)) (node (lf 64325255864341) (lf 1135030262339436640) (lf 64325255864341) (lf 64325255864341)) (node (lf 62127843434573) (lf 8265006130714777223212) (lf 62127843434573) (lf 62127843434573)) (node (lf 9298240007367613317292) (lf 1098992668690514000) (lf 9298240007367613317292) (lf 9298240007367613317292))) (node (node (lf 10478164998020038606868) (lf 13691543628) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 66524279136297) (lf 131952938975276) (lf 66524279136297) (lf 66524279136297)) (node (lf 8120885333) (lf 8855301946572114755638) (lf 8120885333) (lf 8120885333)) (node (lf 139104664461493) (lf 8707691939896383438856) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 1035923583015338118) (lf 94562496643112) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 4362592311) (lf 16643981390) (lf 4362592311) (lf 4362592311)) (node (lf 1843423) (lf 9298239993616737894484) (lf 1843423) (lf 1843423)) (node (lf 114852565098911132447113276) (lf 1062926485121695756) (lf 114852565098911132447113276) (lf 114852565098911132447113276))))) (node (node (node (node (lf 1335435) (lf 1729448235124916288) (lf 738668408778031118) (lf 1335435)) (node (lf 57728186064937) (lf 864785697394393132) (lf 57728186064937) (lf 57728186064937)) (node (lf 12953575601) (lf 900805692213231644) (lf 12953575601) (lf 12953575601)) (node (lf 1925349) (lf 891797947497889800) (lf 1925349) (lf 1925349))) (node (node (lf 24740957888517) (lf 3359031) (lf 8707908120375079010326) (lf 24740957888517)) (node (lf 11879702671) (lf 918844288233209928) (lf 11879702671) (lf 11879702671)) (node (lf 1663051) (lf 918833285130780712) (lf 1663051) (lf 1663051)) (node (lf 136904835899593) (lf 891802896575283236) (lf 136904835899593) (lf 136904835899593))) (node (node (lf 954862087519248516) (lf 3309941) (lf 8560226095687728234544) (lf 954862087519248516)) (node (lf 6936804533563976614036) (lf 117658213859356) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 1080987069898653896) (lf 7379517380278345973806) (lf 1080987069898653896) (lf 1080987069898653896)) (node (lf 16175177937) (lf 6051171642093026263048) (lf 16175177937) (lf 16175177937))) (node (node (lf 15100797085) (lf 16644595832) (lf 15100797085) (lf 15100797085)) (node (lf 136352328261812) (lf 116560312827956) (lf 136352328261812) (lf 136352328261812)) (node (lf 778315) (lf 8855355995265201438784) (lf 778315) (lf 778315)) (node (lf 16712130791) (lf 6051171644292049518604) (lf 16712130791) (lf 16712130791)))) (node (node (node (lf 9463472261) (lf 3293449) (lf 6051207677487115059220) (lf 9463472261)) (node (lf 26941055082509) (lf 900815587818102830) (lf 26941055082509) (lf 26941055082509)) (node (lf 97926681079912863791333380) (lf 7822338307344378200092) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 7315726437) (lf 1044920335097200652) (lf 7315726437) (lf 7315726437))) (node (node (lf 918828892453707914) (lf 3227973) (lf 828752495953510436) (lf 918828892453707914)) (node (lf 62126769446953) (lf 117658683621454) (lf 62126769446953) (lf 62126769446953)) (node (lf 100344827939109294114897932) (lf 954873077803057192) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 62129722712141) (lf 1107976778201088038) (lf 62129722712141) (lf 62129722712141))) (node (node (lf 118208171532423) (lf 10940022812) (lf 9003074058645175894072) (lf 118208171532423)) (node (lf 101717107957927) (lf 123155906297886) (lf 101717107957927) (lf 101717107957927)) (node (lf 134704470319253) (lf 9298276001523035996206) (lf 134704470319253) (lf 134704470319253)) (node (lf 16577880275) (lf 9002686722688942260232) (lf 16577880275) (lf 16577880275))) (node (node (lf 29140078370853) (lf 954852741669879836) (lf 29140078370853) (lf 29140078370853)) (node (lf 1564827) (lf 109964048269376) (lf 1564827) (lf 1564827)) (node (lf 6510321749) (lf 7822338331533634011208) (lf 6510321749) (lf 6510321749)) (node (lf 8121147497) (lf 6125057699778824273932) (lf 8121147497) (lf 8121147497)))) (node (node (node (lf 4764917767) (lf 3522845) (lf 8707655917696434176020) (lf 4764917767)) (node (lf 103915728511141) (lf 1116991671687995444) (lf 103915728511141) (lf 103915728511141)) (node (lf 1035945575395639430) (lf 7379517371482252951582) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 1892455) (lf 1044920335231418382) (lf 1892455) (lf 1892455))) (node (node (lf 95668115988614) (lf 3457359) (lf 8707800041680603316260) (lf 95668115988614)) (node (lf 7717953587) (lf 1135023662652096579) (lf 7717953587) (lf 7717953587)) (node (lf 52232238784527) (lf 1080987063388209192) (lf 52232238784527) (lf 52232238784527)) (node (lf 139104396091597) (lf 114359611818052) (lf 139104396091597) (lf 139104396091597))) (node (node (lf 466965) (lf 12214255651) (lf 9076897092324469669996) (lf 466965)) (node (lf 9076626847213796245654) (lf 16643981352) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 135804116164807) (lf 7822338320538517733428) (lf 135804116164807) (lf 135804116164807)) (node (lf 136905641320661) (lf 9002758780282980319240) (lf 136905641320661) (lf 136905641320661))) (node (node (lf 30239724199943) (lf 864777994370547742) (lf 30239724199943) (lf 30239724199943)) (node (lf 12953559221) (lf 138551887888456) (lf 12953559221) (lf 12953559221)) (node (lf 14832803997) (lf 9150666036628746534988) (lf 14832803997) (lf 14832803997)) (node (lf 1121531563521933496) (lf 792710504794947596) (lf 1121531563521933496) (lf 1121531563521933496)))) (node (node (node (lf 9195012228) (lf 3309863) (lf 8560027923010472411158) (lf 9195012228)) (node (lf 26941189349391) (lf 954868685058244672) (lf 26941189349391) (lf 26941189349391)) (node (lf 4899512329) (lf 8855392005370522796062) (lf 4899512329) (lf 4899512329)) (node (lf 15503777959) (lf 738675561106538518) (lf 15503777959) (lf 15503777959))) (node (node (lf 5704491029) (lf 3539291) (lf 8560181054193896308774) (lf 5704491029)) (node (lf 93091568025198314593337364) (lf 1135039058432458864) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 53331750395977) (lf 900814488709169196) (lf 53331750395977) (lf 53331750395977)) (node (lf 16175128751) (lf 1108013062084804712) (lf 16175128751) (lf 16175128751))) (node (node (lf 12684861589) (lf 639043) (lf 12684861589) (lf 12684861589)) (node (lf 66524816023605) (lf 100067235512366) (lf 66524816023605) (lf 66524816023605)) (node (lf 794711) (lf 8855337975369133785142) (lf 794711) (lf 794711)) (node (lf 9298276040563618513076) (lf 1044909887320522760) (lf 9298276040563618513076) (lf 9298276040563618513076))) (node (node (lf 31338833174565) (lf 100066497314856) (lf 31338833174565) (lf 31338833174565)) (node (lf 4228309023) (lf 131955623329876) (lf 4228309023) (lf 4228309023)) (node (lf 1826975) (lf 9298276029010826690656) (lf 1826975) (lf 1826975)) (node (lf 139104060407996) (lf 8560226075896518934540) (lf 139104060407996) (lf 139104060407996)))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 8389599329) (lf 5534689832924518449166) (lf 77978150488493595035746308)) (node (lf 57727649128487) (lf 112163272884264) (lf 57727649128487) (lf 57727649128487)) (node (lf 1581247) (lf 136353804124246) (lf 1581247) (lf 1581247)) (node (lf 15101305041) (lf 129752774959212) (lf 15101305041) (lf 15101305041))) (node (node (lf 13422895236) (lf 3506477) (lf 8560036930209727168534) (lf 13422895236)) (node (lf 91276186993368266130636814) (lf 963877535526600768) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 7047028745) (lf 9298275992726942973982) (lf 7047028745) (lf 7047028745)) (node (lf 66527500509225) (lf 891797948437413910) (lf 66527500509225) (lf 66527500509225))) (node (node (lf 117108525670547) (lf 3309923) (lf 9076843010646034153510) (lf 117108525670547)) (node (lf 134702591025331) (lf 86871887822876) (lf 134702591025331) (lf 134702591025331)) (node (lf 12396716465226540220488) (lf 9298059827641410191404) (lf 12396716465226540220488) (lf 12396716465226540220488)) (node (lf 1974385) (lf 5239505895649074839560) (lf 1974385) (lf 1974385))) (node (node (lf 1302559) (lf 14362632278) (lf 1302559) (lf 1302559)) (node (lf 8120705081) (lf 116559910174766) (lf 8120705081) (lf 8120705081)) (node (lf 8120967253) (lf 8265105215404137693238) (lf 8120967253) (lf 8120967253)) (node (lf 2023543) (lf 8560181037701221892104) (lf 2023543) (lf 2023543)))) (node (node (node (lf 1089541) (lf 3293443) (lf 9002749776382260445198) (lf 1089541)) (node (lf 3154468875) (lf 107213927071788) (lf 3154468875) (lf 3154468875)) (node (lf 869299194305118384) (lf 783712102304301084) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 1990887) (lf 1107970729612066824) (lf 1990887) (lf 1990887))) (node (node (lf 9887797121271134789636) (lf 3391803) (lf 7305658340891777351716) (lf 9887797121271134789636)) (node (lf 7010555477762724118670) (lf 1117002666804314179) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 13758980235) (lf 864791188308672552) (lf 13758980235) (lf 13758980235)) (node (lf 1117020816129425608) (lf 1098968479434702884) (lf 1117020816129425608) (lf 1117020816129425608))) (node (node (lf 5838725143) (lf 3342711) (lf 1044936275599589432) (lf 5838725143)) (node (lf 9002857885867424645268) (lf 10603528222) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 16309215443) (lf 9298023799943902789678) (lf 16309215443) (lf 16309215443)) (node (lf 132507057856721) (lf 8559928836122088685576) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 123158188507292) (lf 89620666974236) (lf 123158188507292) (lf 123158188507292)) (node (lf 516139) (lf 138550545711156) (lf 516139) (lf 516139)) (node (lf 1810643) (lf 1116998268757852224) (lf 1810643) (lf 1810643)) (node (lf 136905775308983) (lf 8707502790911056789516) (lf 136905775308983) (lf 136905775308983)))) (node (node (node (lf 11074183301) (lf 3162383) (lf 6493992585651732906004) (lf 11074183301)) (node (lf 59926403915789) (lf 1080959575597277230) (lf 59926403915789) (lf 59926403915789)) (node (lf 56630687948871) (lf 9150666010240467468316) (lf 56630687948871) (lf 56630687948871)) (node (lf 7315693605) (lf 698140415144149006) (lf 7315693605) (lf 7315693605))) (node (node (lf 9961448981879698046982) (lf 3227975) (lf 9002839860469435924516) (lf 9961448981879698046982)) (node (lf 132504104607919) (lf 136347495546947) (lf 132504104607919) (lf 132504104607919)) (node (lf 130306155323533) (lf 1008918473160097832) (lf 130306155323533) (lf 130306155323533)) (node (lf 62129722466349) (lf 1044931880975925296) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 963870386419851410) (lf 1335336) (lf 1098987168514752580) (lf 963870386419851410)) (node (lf 135802505339063) (lf 11677319208) (lf 135802505339063) (lf 135802505339063)) (node (lf 1098999269653364884) (lf 7527136372163099492404) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 68727329415221) (lf 7305649318299359805448) (lf 68727329415221) (lf 68727329415221))) (node (node (lf 99517413499013) (lf 1116978477548462108) (lf 99517413499013) (lf 99517413499013)) (node (lf 1548349) (lf 123158187999296) (lf 1548349) (lf 1548349)) (node (lf 8389369941) (lf 9298113886230101524552) (lf 8389369941) (lf 8389369941)) (node (lf 8121131065) (lf 7674584201973245181964) (lf 8121131065) (lf 8121131065)))) (node (node (node (lf 13355786375) (lf 3490079) (lf 936830091722784788) (lf 13355786375)) (node (lf 130304007577741) (lf 963870386754863158) (lf 130304007577741) (lf 130304007577741)) (node (lf 40136939708425) (lf 9150449838557864919070) (lf 40136939708425) (lf 40136939708425)) (node (lf 7986798631) (lf 738675560972320788) (lf 7986798631) (lf 7986798631))) (node (node (lf 10134659219) (lf 3424597) (lf 6789194543922755797030) (lf 10134659219)) (node (lf 12282388627) (lf 1117010363385823299) (lf 12282388627) (lf 12282388627)) (node (lf 12322785372643846045710) (lf 9150368781461153497132) (lf 12322785372643846045710) (lf 12322785372643846045710)) (node (lf 130307497500845) (lf 936857584546742342) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 253979) (lf 12885450816) (lf 253979) (lf 253979)) (node (lf 31339772813353) (lf 105564659515436) (lf 31339772813353) (lf 31339772813353)) (node (lf 999917328870719638) (lf 8855392017465150701620) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 139104933028069) (lf 8560081958509419560968) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 88859811120682653817520134) (lf 963857187447791646) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 12685058205) (lf 131955086458956) (lf 12685058205) (lf 12685058205)) (node (lf 6510338135) (lf 1135023662652096590) (lf 6510338135) (lf 6510338135)) (node (lf 1024123) (lf 828739301813977100) (lf 1024123) (lf 1024123))))) (node (node (node (node (lf 1335429) (lf 8389402689) (lf 6051207674188580175886) (lf 1335429)) (node (lf 31339370061861) (lf 117660831105064) (lf 31339370061861) (lf 31339370061861)) (node (lf 12819226783) (lf 138553498501216) (lf 12819226783) (lf 12819226783)) (node (lf 827459) (lf 698139315229851656) (lf 827459) (lf 827459))) (node (node (lf 11476770955) (lf 3522863) (lf 8560081966206000955414) (lf 11476770955)) (node (lf 11142112670088899641358) (lf 1116998271643877440) (lf 11142112670088899641358) (lf 11142112670088899641358)) (node (lf 128107132035209) (lf 918828887084204072) (lf 128107132035209) (lf 128107132035209)) (node (lf 108807751456828358694338600) (lf 1098963531296833558) (lf 108807751456828358694338600) (lf 108807751456828358694338600))) (node (node (lf 117110136348821) (lf 3309929) (lf 8560118009296671146032) (lf 117110136348821)) (node (lf 103916265447573) (lf 98966515908636) (lf 103916265447573) (lf 103916265447573)) (node (lf 132505178579145) (lf 963864884029276204) (lf 132505178579145) (lf 132505178579145)) (node (lf 7584194609) (lf 6789032397843495747592) (lf 7584194609) (lf 7584194609))) (node (node (lf 10551960982613777399822) (lf 15033172035) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 136902151184567) (lf 136351119769646) (lf 136902151184567) (lf 136902151184567)) (node (lf 794697) (lf 7527172407557188288576) (lf 794697) (lf 794697)) (node (lf 13798705064518622167094) (lf 8707800026287440527368) (lf 13798705064518622167094) (lf 13798705064518622167094)))) (node (node (node (lf 4630585349) (lf 3449251) (lf 8560036925811680657422) (lf 4630585349)) (node (lf 15772000427) (lf 1116987273641484332) (lf 15772000427) (lf 15772000427)) (node (lf 680003) (lf 9297969746852769595420) (lf 680003) (lf 680003)) (node (lf 1925315) (lf 738675560435449868) (lf 1925315) (lf 1925315))) (node (node (lf 95118293049477) (lf 3350935) (lf 9002758795676143108132) (lf 95118293049477)) (node (lf 62125695688749) (lf 1080976071694614604) (lf 62125695688749) (lf 62125695688749)) (node (lf 44535388872717) (lf 900825483422728232) (lf 44535388872717) (lf 44535388872717)) (node (lf 13355992207901063725098) (lf 828753599156125734) (lf 13355992207901063725098) (lf 13355992207901063725098))) (node (node (lf 47832446984211) (lf 3375485) (lf 8707755016679445807160) (lf 47832446984211)) (node (lf 65424767508519) (lf 100066161770526) (lf 65424767508519) (lf 65424767508519)) (node (lf 5704933445) (lf 954858784151945262) (lf 5704933445) (lf 5704933445)) (node (lf 1085497268139327664) (lf 6493920521460625080328) (lf 1085497268139327664) (lf 1085497268139327664))) (node (node (lf 303139) (lf 810737553593761820) (lf 303139) (lf 303139)) (node (lf 94905178124558540946620442) (lf 12214452278) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 1827019) (lf 8855401031261475225664) (lf 1827019) (lf 1827019)) (node (lf 16577781943) (lf 666609715228344332) (lf 16577781943) (lf 16577781943)))) (node (node (node (lf 1543577607) (lf 3408153) (lf 8707601874500905631764) (lf 1543577607)) (node (lf 90673421238059478307651596) (lf 819754099167117364) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 98531217821732469624815622) (lf 7895981169550786134046) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 15906709733) (lf 738668412469018638) (lf 15906709733) (lf 15906709733))) (node (node (lf 9961593105864873598982) (lf 3375437) (lf 1098968476817063972) (lf 9961593105864873598982)) (node (lf 131953275027628) (lf 963886874261880899) (lf 131953275027628) (lf 131953275027628)) (node (lf 8707854109071898132620) (lf 131948912164904) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 132507057873069) (lf 101165472186424) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 1543675913) (lf 13087637548) (lf 1108015258624950340) (lf 1543675913)) (node (lf 100617327796375) (lf 13422362664) (lf 100617327796375) (lf 100617327796375)) (node (lf 7986667603) (lf 9150449850652492824628) (lf 7986667603) (lf 7986667603)) (node (lf 68727329300533) (lf 9002749773083725561864) (lf 68727329300533) (lf 68727329300533))) (node (node (lf 1026919682631049378) (lf 774708756708950046) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 8389140541) (lf 112163608428616) (lf 8389140541) (lf 8389140541)) (node (lf 8389369885) (lf 9298239987019668127816) (lf 8389369885) (lf 8389369885)) (node (lf 991289) (lf 9076536751577721241612) (lf 991289) (lf 991289)))) (node (node (node (lf 11208417415) (lf 3227941) (lf 9076861015148939018260) (lf 11208417415)) (node (lf 8707709976289488486564) (lf 1135007172595253302) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 7047028807) (lf 7822320294045380313118) (lf 7047028807) (lf 7047028807)) (node (lf 15638257863) (lf 85222083821588) (lf 15638257863) (lf 15638257863))) (node (node (lf 14161207443) (lf 3473751) (lf 8707655927592038826022) (lf 14161207443)) (node (lf 64324987412517) (lf 1080987066810892384) (lf 64324987412517) (lf 64324987412517)) (node (lf 1712209) (lf 8264952087519248678956) (lf 1712209) (lf 1712209)) (node (lf 8855504637150434525356) (lf 1107994370387132486) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 1269899) (lf 13422362691) (lf 1269899) (lf 1269899)) (node (lf 4362543159) (lf 116559775957036) (lf 4362543159) (lf 4362543159)) (node (lf 9076798001593970114710) (lf 9150666023434607001652) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 136905641205941) (lf 7305739390291907379208) (lf 136905641205941) (lf 136905641205941))) (node (node (lf 127005338427527) (lf 1134996726899245086) (lf 127005338427527) (lf 127005338427527)) (node (lf 16980091037) (lf 14362001486) (lf 16980091037) (lf 16980091037)) (node (lf 6376054815) (lf 1135043453861691470) (lf 6376054815) (lf 6376054815)) (node (lf 8389566573) (lf 9002839847275296391180) (lf 8389566573) (lf 8389566573))))) (node (node (node (node (lf 1335431) (lf 7584096321) (lf 6125057700878335901710) (lf 1335431)) (node (lf 57728185999397) (lf 783720904101576748) (lf 57728185999397) (lf 57728185999397)) (node (lf 4362543153) (lf 9150296715071022415900) (lf 4362543153) (lf 4362543153)) (node (lf 843811) (lf 792718755695558664) (lf 843811) (lf 843811))) (node (node (lf 7453250302387237781643) (lf 3391797) (lf 8707691947592964833302) (lf 7453250302387237781643)) (node (lf 105015240155303) (lf 1135012667535679552) (lf 105015240155303) (lf 105015240155303)) (node (lf 127556839325832) (lf 819750793317302312) (lf 127556839325832) (lf 127556839325832)) (node (lf 136904835915977) (lf 828752501791981604) (lf 136904835915977) (lf 136904835915977))) (node (node (lf 954862087519248530) (lf 3482023) (lf 936845484885573680) (lf 954862087519248530)) (node (lf 134702591025301) (lf 112160655638556) (lf 134702591025301) (lf 134702591025301)) (node (lf 131955422757064) (lf 9150666019036560490540) (lf 131955422757064) (lf 131955422757064)) (node (lf 62129454063665) (lf 8559919828922833928200) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 14966579351) (lf 16107724912) (lf 14966579351) (lf 14966579351)) (node (lf 1116998273120780468) (lf 109963242962996) (lf 1116998273120780468) (lf 1116998273120780468)) (node (lf 778333) (lf 9298059838636526469184) (lf 778333) (lf 778333)) (node (lf 16712130803) (lf 9076861008551869251592) (lf 16712130803) (lf 16712130803)))) (node (node (node (lf 2483200005) (lf 3178761) (lf 936826793187901454) (lf 2483200005)) (node (lf 1417261) (lf 819750800632234030) (lf 1417261) (lf 1417261)) (node (lf 46734412161093) (lf 7527172387765978988572) (lf 46734412161093) (lf 46734412161093)) (node (lf 1597603) (lf 85221546950668) (lf 1597603) (lf 1597603))) (node (node (lf 774704907278172292) (lf 3547567) (lf 8560081973902582349860) (lf 774704907278172292)) (node (lf 35737416605737) (lf 1135019267223158860) (lf 35737416605737) (lf 35737416605737)) (node (lf 100344237589254090412032012) (lf 1135012667535654952) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 1925323) (lf 1044926383417786406) (lf 1925323) (lf 1925323))) (node (node (lf 118208171532435) (lf 3539325) (lf 9002947957855609290808) (lf 118208171532435)) (node (lf 93696104730989123407855638) (lf 10603839518) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 7852433429) (lf 9298113871936450363438) (lf 7852433429) (lf 7852433429)) (node (lf 16577896691) (lf 675614715459846152) (lf 16577896691) (lf 16577896691))) (node (node (lf 1400995) (lf 864776894858919964) (lf 1400995) (lf 1400995)) (node (lf 1548443) (lf 131953610063926) (lf 1548443) (lf 1548443)) (node (lf 1663131) (lf 9150666030031676768320) (lf 1663131) (lf 1663131)) (node (lf 8121147509) (lf 6051207673089068548108) (lf 8121147509) (lf 8121147509)))) (node (node (node (lf 2617368583) (lf 3440925) (lf 6789194534027151147028) (lf 2617368583)) (node (lf 97318390292621) (lf 954862087988478004) (lf 97318390292621) (lf 97318390292621)) (node (lf 963880284776317062) (lf 8855247890182446678046) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 15906676901) (lf 85221681168398) (lf 15906676901) (lf 15906676901))) (node (node (lf 86871016292486) (lf 3490125) (lf 9002902910864219226148) (lf 86871016292486)) (node (lf 1466419) (lf 1117009263874179139) (lf 1466419) (lf 1466419)) (node (lf 44535523139599) (lf 1135023662652096552) (lf 44535523139599) (lf 44535523139599)) (node (lf 139104396091621) (lf 1062950677531951160) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 466967) (lf 12080930868) (lf 9003074071839315427408) (lf 466967)) (node (lf 7010591510958326464662) (lf 14362001448) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 47834326425623) (lf 8265042163909842763828) (lf 47834326425623) (lf 47834326425623)) (node (lf 112434528969722038816768052) (lf 7674593206973476683784) (lf 112434528969722038816768052) (lf 112434528969722038816768052))) (node (node (lf 30239724216359) (lf 810734798842003486) (lf 30239724216359) (lf 30239724216359)) (node (lf 4094009373) (lf 123158724870216) (lf 4094009373) (lf 4094009373)) (node (lf 15101304989) (lf 8855392030659290234956) (lf 15101304989) (lf 15101304989)) (node (lf 136905775456441) (lf 8560036924712169029644) (lf 136905775456441) (lf 136905775456441)))) (node (node (node (lf 1122313) (lf 3162407) (lf 738672806824542230) (lf 1122313)) (node (lf 8707709976289488437388) (lf 918839882200670272) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 57729796874309) (lf 7896125284738862252062) (lf 57729796874309) (lf 57729796874309)) (node (lf 1892519) (lf 1062934734143586324) (lf 1892519) (lf 1892519))) (node (node (lf 29139004465171) (lf 3440987) (lf 8560118003799113007142) (lf 29139004465171)) (node (lf 64324987297813) (lf 1135030259721961539) (lf 64324987297813) (lf 64324987297813)) (node (lf 53331750412361) (lf 8855301941074556616748) (lf 53331750412361) (lf 53331750412361)) (node (lf 1974507) (lf 1107999867945271376) (lf 1974507) (lf 1974507))) (node (node (lf 10478164998020038606860) (lf 13690830915) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 8120639543) (lf 136350985551916) (lf 8120639543) (lf 8120639543)) (node (lf 712789) (lf 9150449851752004452406) (lf 712789) (lf 712789)) (node (lf 139104664330421) (lf 9002839845076273135624) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 1035927981061849222) (lf 107213926793256) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 4362592303) (lf 16912449614) (lf 4362592303) (lf 4362592303)) (node (lf 15101321375) (lf 9298239994716249522262) (lf 15101321375) (lf 15101321375)) (node (lf 139104597410012) (lf 7674737324360576057356) (lf 139104597410012) (lf 139104597410012))))) (node (node (node (node (lf 1597579) (lf 3162371) (lf 7305649321597894688782) (lf 1597579)) (node (lf 57727649128457) (lf 864785690951942188) (lf 57727649128457) (lf 57727649128457)) (node (lf 106115557171377) (lf 918820090991149084) (lf 106115557171377) (lf 106115557171377)) (node (lf 1990885) (lf 936833943771676680) (lf 1990885) (lf 1990885))) (node (node (lf 42334217805837) (lf 3408183) (lf 9076861016248450646038) (lf 42334217805837)) (node (lf 11745452199) (lf 109962102161480) (lf 11745452199) (lf 11745452199)) (node (lf 5302231115) (lf 954862082686615592) (lf 5302231115) (lf 5302231115)) (node (lf 136905372803273) (lf 891802894427799588) (lf 136905372803273) (lf 136905372803273))) (node (node (lf 1237015) (lf 3211639) (lf 8707908134668730171440) (lf 1237015)) (node (lf 9002857885867424759972) (lf 123155772080156) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 1728595) (lf 7822239238048180518958) (lf 1728595) (lf 1728595)) (node (lf 16175177905) (lf 6124958618387998687240) (lf 16175177905) (lf 16175177905))) (node (node (lf 15101075615) (lf 16912769148) (lf 15101075615) (lf 15101075615)) (node (lf 499763) (lf 117659824472116) (lf 499763) (lf 499763)) (node (lf 1007711) (lf 9150503900445091135552) (lf 1007711) (lf 1007711)) (node (lf 16712130775) (lf 6124958620587021942796) (lf 16712130775) (lf 16712130775)))) (node (node (node (lf 10000343173) (lf 3326217) (lf 6124994653782087483412) (lf 10000343173)) (node (lf 59926672416805) (lf 918841538044854318) (lf 59926672416805) (lf 59926672416805)) (node (lf 97926681115941660810297348) (lf 954848888547295260) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 7852597349) (lf 1062926485121359884) (lf 7852597349) (lf 7852597349))) (node (node (lf 7527046286980775231620) (lf 3293509) (lf 7305739405685070168100) (lf 7527046286980775231620)) (node (lf 11216124826914795126824) (lf 117653516173379) (lf 11216124826914795126824) (lf 11216124826914795126824)) (node (lf 130306155323595) (lf 963880277192015912) (lf 130306155323595) (lf 130306155323595)) (node (lf 68726792478797) (lf 828759098861748272) (lf 68726792478797) (lf 68726792478797))) (node (node (lf 118209782210711) (lf 10469531676) (lf 9076861034940148318264) (lf 118209782210711)) (node (lf 101717107957911) (lf 131951999451166) (lf 101717107957911) (lf 101717107957911)) (node (lf 134155184283858) (lf 7084369478396991160372) (lf 134155184283858) (lf 134155184283858)) (node (lf 16577880243) (lf 6125057697579801018376) (lf 16577880243) (lf 16577880243))) (node (node (lf 88255274414894044227608610) (lf 954848888547205148) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 1466539) (lf 112163071557696) (lf 1466539) (lf 1466539)) (node (lf 6510321741) (lf 8855355999663247949896) (lf 6510321741) (lf 6510321741)) (node (lf 991351) (lf 6493992581253686394892) (lf 991351) (lf 991351)))) (node (node (node (lf 4765048839) (lf 3359007) (lf 9002803822876323872788) (lf 4765048839)) (node (lf 97318390243469) (lf 1135006073083625524) (lf 97318390243469) (lf 97318390243469)) (node (lf 1646665) (lf 7527091324072197799966) (lf 1646665) (lf 1646665)) (node (lf 7986815079) (lf 1062934733740933134) (lf 7986815079) (lf 7986815079))) (node (node (lf 783713206178758790) (lf 3539279) (lf 9002947946860493013028) (lf 783713206178758790)) (node (lf 7717969971) (lf 1008923977362178134) (lf 7717969971) (lf 7717969971)) (node (lf 43435743043599) (lf 1117024657037197352) (lf 43435743043599) (lf 43435743043599)) (node (lf 139104396091565) (lf 127553751547972) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 466953) (lf 12215148598) (lf 466953) (lf 466953)) (node (lf 9076653869361651826838) (lf 16912449576) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 118211661586583) (lf 8265060178308352278580) (lf 118211661586583) (lf 118211661586583)) (node (lf 136905641320629) (lf 6789194527430081380360) (lf 136905641320629) (lf 136905641320629))) (node (node (lf 56628540203047) (lf 900806791725080606) (lf 56628540203047) (lf 56628540203047)) (node (lf 12953559213) (lf 13690847308) (lf 12953559213) (lf 12953559213)) (node (lf 16980353229) (lf 9298239989218691383372) (lf 16980353229) (lf 16980353229)) (node (lf 136905708437688) (lf 7305703363693911605260) (lf 136905708437688) (lf 136905708437688)))) (node (node (node (lf 109960357789828) (lf 3326247) (lf 8707601875600417259542) (lf 109960357789828)) (node (lf 34637904994343) (lf 954868679756505152) (lf 34637904994343) (lf 34637904994343)) (node (lf 57729259970569) (lf 9150539910550412492830) (lf 57729259970569) (lf 57729259970569)) (node (lf 1908841) (lf 747682760361295894) (lf 1908841) (lf 1908841))) (node (node (lf 5704687637) (lf 3318163) (lf 8560226090190170095654) (lf 5704687637)) (node (lf 93091568025196665124454420) (lf 1135039055815114819) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 62127843418185) (lf 7822320301741961707564) (lf 62127843418185) (lf 62127843418185)) (node (lf 1974447) (lf 1099008061853302892) (lf 1974447) (lf 1974447))) (node (node (lf 14832345229) (lf 1597518) (lf 14832345229) (lf 14832345229)) (node (lf 3825639465) (lf 105564793733166) (lf 3825639465) (lf 3825639465)) (node (lf 8120885321) (lf 9298059833138968330294) (lf 8120885321) (lf 8120885321)) (node (lf 9298276040563618382004) (lf 1062924286098440200) (lf 9298276040563618382004) (lf 9298276040563618382004))) (node (node (lf 22542605918217) (lf 105564055535656) (lf 22542605918217) (lf 22542605918217)) (node (lf 4228243487) (lf 136353669906516) (lf 4228243487) (lf 4228243487)) (node (lf 1843297) (lf 9298276037806919712880) (lf 1843297) (lf 1843297)) (node (lf 1139544861982818492) (lf 8707800028486463782924) (lf 1139544861982818492) (lf 1139544861982818492)))))))
set_option maxRecDepth 524288 in
private def p33070 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x246495e92b30fae1f6487090df0e661fbc95fc7530a66432a959c839125a22ec95952bd907224b445d87b525674af48658429005e10fc21e856d0a6a4acc29684b321be41348708fc7062e0cc4021923320f54ace21492b2a57b01440d88839107a24b447f88bb10fa079c30a866721c2432c959c02f087e15b429a92b321be0c5c82652bb8cde4ae60af92b7a5224302907c85510c108ce11983c48f2b483c45d47918302046a309c7950c261e4295ac02f0ad94ace017843f0ada14b486f865124594a5694a90daa56306c433481e68113022481052af8ce24752956c52d087e432a954d2a921514aae20b90b4a55319c4953c1b503ed4a9620985fd10054a860f39297a52e21da94ad2950f9e430495090a9254719c494852a1a1a64a6494787cf21821ed41a692a124f242d2950c7cf21820d3433481b100a610ac0ad8583209a113c8d288cb032623fc810887d253f0a040f2529d885606c433481e7089e0ca42a587b2a52b4a3494a9298a53709e406f5299a1a6014c870928911864a5e495883724dd4a563eb8b5ca52718b43825291a3aa4a3e0aa907aa51b057c860528b82f6010c0605289885619942a8844ea50f0a6c8e752858e661e4a941c7cb0d1d4a0646588ff121e1f2c344527f82b64132131c26304ae0f1293ec129089d49ee18b8118a4f310941cd52778ce61eca93ac8ff10f949ce2d784c8a4e323fc43e890f03d21a2413c870705a549be935807aa4db18f4347526b805e432a934c34d21c1499e316877a8adb10a43248533087d15ae2b585ad0ad9499603991aaa4c7148c2b452618a6a10fa92fc33100b5497621281a2a4b700b40148fc6a4b319942ac844e86bf23fc41e435d86ba0ee41af52578ca21f64353525580aa022c00351f1835e47c202dc1b100b5494e492860d0f1949460d8828103ca031c927c87b249b2484425524b801a00240a1405b8cc6016c0f352498e6e1f543d9445588621152426c9151099491e0368458864f1e7c3d0814686470c9c1d9832291bb01cc46e52458b4a490e2068802829700f403e80130175051e0a58015028d49060d9804503991e161c483851a9d1dfe07381128deb1e1430f877e8de31bd430e86f0a47f14342e984d2910b245c442523d8cc21a3a91dc34706820f1291cc40906ad48de0738144a46b22bc48841c1835e00cc12381c0a467039c08c52318d621bca917d187078a1cfc175522d8e6e1e02456c3af116e22b2450c929114148ae04680b8a45305bc0b480b8a44f023406b5225860a044a911c1b7045a0092905c05324154886334844d88561132044c08901b1487e438891b922a246a90ec2e10789486e1db83c304d948660da86770c7143f6028805321f9485e06e8836a40711b490152158cee01940fa521385022e12908d211174e1d245ce52118e961d34600486d80f621b4907c92d107122464908890a40f03744845203a406481c03d520da3fa2382905c42b089a482603d88c3240f24ac41b520584560a9a473c92911cd480e21581b110ee230c0f38789089d480633586a2a3ff10a421e51fd9256230a8fdc5ab0b6e132a8fcc1af038147de031807ea3eb0a9c38251f38852190423b843c8e731ce42dc51f185e2190c01b81c2a3df190423d868ea3db1ddc3fd40c181ce045205ec0bd001603028f5c5f90f62200a8f4c16707fa04940c651e782ce0ffc062818ea3cb101c3b0c797100516663b987610c7112f620385f5100619cc1f185d50ffa1ac48f044b98972166425e51e38bbe1ff28f0c7fb0ffa1cdc32a8638822f045c006811c810f06cc0208659062a074a042c08700120212412c007104a208a8efc6b70951476e03891daa3bb1e5c40185ad0e8521464948850a3b710c42b1867908b9476632986a4a3af190c0e051d5836a0d240fb51d382fa044a8e8c5ff0351473e0da867103e947363c9860d0d1d472e0d585d70345472617483c4a38f0b841ac51c581ce05228e1c4230789470629185b8905320a448e51bf91fe22fa8dec92d10d946ee0c980daa37312248dbc66f236921d607483c4905b20b443a409782de025a14bc29705220f12478c91511e1115e2188456a36b10c422c51ab886246aa8d9c30b0cb21cec3c151b18806109a8d7c4e5235b20c443251ab8cfa11628d4c67b03ed469e0768142a34b039c0a151a38bb215028d0c43108b9467e218867d08b907e60da867d03f146762e9850d0995466e45e8845924221128ccc7370ef524ee490893aa32f24b445d48dd8cfa07da418c83111b9220e4998882905f20bc4765195917e23fc439519387be46128c8c8991252215a8c7c8bb125a242a8c6c16b02de035a8c5c6b10dd9462641788a1066d1aae2c68dc48d531aa430d86aa926b20cc49a5187836e06e41e25185845609ca8b4d16917b1460e25385b8a3030af45ec517f8016035a8bec06901ad45ee1fa8902a2f322cc42ac93310a9225e4998896a2ef10cc21a85b8a2eb25c44b68024a2e710c433a917180e211628b7c2e122db08ac1f283c4a2d705942e78174a2d30aec5b4516797a203145994d1d87ee0fd468e490385b20cda447c86b01bb24ac43b40db81b6004c06e4835906a223a410c82112061862445c917111545962918542926324cc49851639162217e49c885e90cf2404433516187ca09ba419c83310b5457e5bb809f17d1) (ReplayFast.packedGroup 6 0x18c83d8669036210ac00480130aa6113c46288cb125a23fc45d887d03d20ca41cc90cb02a2413418b90df0ada14cc324803508723f1c2558904867f1fbc6864293a1b6022493490d31e924aa4854866905261ed43eb87d921c2437c35685510e661d4a149d0db1e9249ac0449269255242a4869866905264a5c85a804b1d4210941ce839b05c20ca41a2833f061e0f14391829505a50cfe33481b10856413496281e910f224b445d866b0e461a8c31d90cb067e10fa962c2790cd61c8c35182cd0ca24afe1f28324a52f01a4810804b040a4a5c94fc1b1040a4a7a149cf4920f649a40a7904d24d64aa403a90d3215219a40d8842b00964b0410290b5084a0e741cd830506520a4c22788cb11fe21f41a3c1e904f24afa149d269084a0e6c1ce90d31d421564870834705254b0603d8669085620fc41e88af11fe233443e844f02524ac2149d2bf01a60a4c0d183e707894afe39182d2867f194419f90caa5533d24037928ea4d32494860806302ae41ea492d0c102be3d222a4c64f0d621c6c377408981123d2486d85490f2710c4337848d08b118460da88dc8a9302247a490db21a618443da92bd0fae1f6487090df0cca1544399854920f64abc854805f0ea64a222a4c6650856017492c88cb11fe24943c9832906624aa22a2c5450b4e1522425c03f00fd1846869842b01123d2486d92bd257e41ec95790a900be19a4865807d001a009c01f803d24d241347e3844f0a6a231446588c7125a23fc49088bb124a212c21f860d0c22492c1cd81870326109481090b501160a04063461186520d3430890e0a57f05449505255a4aa231a934c54b0aa249a40a452559242212c06348238cd2017c0d8842b01160a0492a882b104e208c45788ff125a233443e8849089e07a409880c6a57b43040ae92a0a573113495bc0cb255b493446352ab8c3a1c12951c66d0d454a86826929d807e01f2948c6a30df218e2946c03d00f949e601e807e8683232c1a0879284af109412b817b03460e741cd840b24eb0c3c18283c4a4df17440cb860892330c5c08b490582f602e2414c17b0345035e0c980d68f7f0a648e747b78c5218ac012478f88560cc492c92b124ea232a3c5c55d0b71183e13c80d8867f14e486f4089a1b60224307833f25221e2a19fc6bd067d18463df87928c1f1844305860f0f1e438495c90a90f6e1e2e86087d90f151ede028832f25411e3e962860e8d831e5c31c46ad80a64a22307c33f259619ac86986c100a60cfc935807b0c1e1e3c854460fa1c2014c307926b00f620fc45788cd24b241ec41e88ff11260cfc31d81b523aa1ab486046c18d82434a3c7c6110c1620f447f887d03ca09e43c6c71b25751b06029833f24d601ec41f883d115e23fc466887d11261b04854929d0e6e1e2e86f864921951b060da92c1036a18ec356c6a303ea1c1c39492ab04f20b0485a433fa1ba1914865425980f6057c0aa815b004e496c860907b209a05ec18b877e8113436c3c580890c9e1b043da92c521c24a4486087d921be1ccc95190a90362199c10290b50e52432c7508429005e15b429986bf02aa22fc3f6907b11fe241c48e86190eae1ab417686ed04ca09642128393067e0d141e24753919623fc492878c8d83022435ec66b257910f649689050c310d0647f89248113437404483410f6a1af4870843d2152082486087d921be1ccc3f790cb0d7f00bc299856d0ea620a445f46bd8cde10c43eb90c1041242a40da81f70f4e11721a0c0890cde432c0178341087a42a410290b50d7a081485a820924f2430235ed0e10cce0ca439186a30ca2437c3dd87330ada22fc47f89250f1d10f6044866f087a4ada1a0c3412152082410290c1216a055483d834d24f10d0633781b5068207da21ec21b24dd0d061a5928c8113437486980890f6a014c0af90c10fae1f6487090df25121ccc3f788c5125a246495f4089a1a64a44860866b21ba4ab48548205216a49e486e926b255a42a433481b100a60ca404483410c3a1944865843d117e23fc43e86be887b438486f8733065242a433481b1085610f435e8619120a24b443c86bf83d209e439187048d7b437c87090dd0d7a1b0435f87230f6e37fc68b83ed0ff10d0639186a28247023406c4089865249ac33481b100a610ac750834d06820d1c83d814f209a10941ce830f078a095c7e390cb096610f445f88b911fe24ac43e881f118607a422782790246001c92a808884af010c0bd808f04ae02da956c053085606d433891d503ee07d483d834b0686438492c88c5125a22ec215926b029e413495690cb1d4210f425584b31f8e010c0bd811d022a45bc94ac01b017d4a46104821b215249be94390b48f17436c94a878b2596057c86087d721c24a4485481b100a2199c937883d11fe21f40f3815502b60ca483d904d234a06540cb8802a52319bc94852cb8e3619bc964c64f0d454b1e35886eea583430494cc34b03ed1e2e94a90db258242a43c59299258b1f5c94652bb8d621c123c5d0d324d619a40d88053085601ec41c883f107a24b445788ff120a233443e844f2562079413c92bb21c21e2c30c86ad25871c6c3358704a57719a40d881e504f24aea960d0db257319c495c52bd8c9e1c6c35152ab8e524aaa95dc66d253a18b4959c71b0e094a5686d90dd252a4aec854805102be43049378839125a)) (q (ReplayFast.packedGroup 6 0x245c46a489992522262454c9331151207e499881e91a324cc46848f3927223ca44ec939113923e648a892291cb24844724843925a210a003c92b000d1abe48986ae8c33241c30c45a391fa168a47ac8f90b4523ce47985a2915723ec2d148a991ea168a1d7c8ab075d229e45483ae903f229c1d74007903e001a413c827000d20ae4158006a3bf19a402f84db0899475633a8454a1c3018c94650df80be4ac2356c4710d5943762189246a1a706d490a41c18c8e0702865c05f2441430621991dea16b17c48f350a9842e47c2826c06f23a9408633891d881e705b40794235836e08d20fac1b503e907ce0da81f2895310cc254418582d206120e9c1b303a5073e0d981ce83a306cc0e841f1836a07c222dc43108b50bae0dc82ea8a5710d429541cd836607320ccc16b03313d260378f489d4319e494b491d80de4aba3dfc06b0f7d22fe20691ea83f301cc0fc475780b2017c80b4499877e0eec1ac434587320f741cd408981124b620cac5230ac902268698499209a018c04488dd2579022624c904d00c60224810834500f9022682691db21c242a404490dd040e42d410590c109324b44865845f00c6015c0ca92a08e67211c45c4195811219043318499209a018c75092e70a6a49c445f832900fa109447f924b0726243c48e819505da1a2438388c3060e437c3998756a4e30224320866303624b9c45f842524e14376044849925a2432c22f90a90cc6413403190dd254149ee23d90dca1a7413404487d10f821f2486090e121be158c33c907b869a492213bc52d24f5079e33181b121a6079a138c271076a09da826d07b02a2413496c8499007e019c03e52cf8b460ebc96788fa84b311ec12c52ef8cf246d2976c06700fd4bae03391b4a5d3022c06552e780720962972c17b0226006c05b52e380ce4b8633a91b4a5bf1ac437552dd830e06aa96dc03f25ad4b6604484990cfe49f6248808491870b4c8b682d490ef06c4330842b247a24244958877118649f40f352d780c601f28b7c40922dd4b46042849890b7216c1d792cf920222aa0fbc065036a485433b829f054607da962c03f2533019403e527f81ce49fa947c065107921fe457887ea4ff0d540a4526d88160e6a0fbc1f7067a0f12930c2072589496e030807d246b002c06c5225a40e1a328f7c7150d1946a60318149001a01f28bfc6730d6218e286ec03923de463c12c50d3a40e1a3a7a4c1b506aa46a2492c1b5053619dc0fa4911a2fe01f247bc825118912660448f490932083485482212182055447b434b836a0d2c33d81f2917706d40fb81f5067a0a5a08ec30f02fa047241ec1b5253112667a4808925a2064a21fc0732369064e7a481932152014404481932152198c7a492d925b64134936907b219602242148641005e47bc485890f125a23fc45d883d087e14b492d4193832624949478f4884b310a432092608327064c2a58f49011209648694263830e06a20c9cf490112249496c92d70326438432f8263093201c446e91c521520ca40d8805103ce21fc4578911259d1266044819321c219fc86984990aa232fa131d27f1e91064e96b92d9124a064c85a8f491d420d3496d904d01ce47140a380130012012c038806f032a434c85490dd246a05ec9128263016d4b6e0ad8f48a5af49b483d52d3a2f21062936c1551e91494e21592d281df1ce42dc80ef0a5543760d880890cc220fc41e88af11fe244443e926d0d22079486e870704f21172493c65f124d4946214843ea39b06c40f348f7a0f601bc33b91d488bb19cc95d41939e92022410f848708ba152c96b90d3124a23dc94790a90cc6055483d80710ac643843e0925302b641348e68329234a061c0c9902124a2000403d51cd8cc606c40f3887f115e249e48889272399494e0448663043e20fc41e88af11fe2444929868ea51f237494752d98f96022296bc089090e087c12cc42b0cc2014c22788cb118623fc495890f106e49bc12c90dea4df18fc3e4923c88bb02247a4821f24de249447b815520f601c446e90a90cc6117443f88af1222056c82691c5069a43843e092cfa3de432a46ec1b511b9117621892cf08b949be0448f490cfe434c24c89250112087c2438cbf0aa243842a9907b069a051c2be8577198249bc65e52d58ba21822969c553089d117633a845ca5a311fc86552cf811201cc03690a9259a408247bc051259e06d485448ed8b4623b449488f6a59f014402790a920f623761a488dca59b198c94f52cb80da4682962c7150d214a6633d9298a4b74a2c91ad25b00f545c635985b8a1b701cc8cf478b8fde37fa22cc83f246a1a321a3c0671095022686d83470cde10c4044845f22e211647a445618ac21e2a954c83d057e23fc449526b8cde10c49355171a1b60d1c33784310112117c0aa917120f54a5e21880710ac6116a22cc06708b149ae22f8458a4d31c8c3524fc7a5561a92686c41503450d1e1a38f490112229622f808490f3061c0a248479256211a3a9c5ff082a06aa1a3d0d30112119c86543458016035a1a0c45f0d4d0a4e49c88a5075d0226044829300ce3d24038928e8527022402590db21a610ac934829300c6019483d90a90cd20d041a28553089e232c47f887d036210941cd8329068d0d0633487b50fae1f6487090df0aa64a24399833106810d1603290a900c2408485a82810096) (ReplayFast.packedGroup 6 0x2248ef88cd10fe19a440c828109b6231c92680cb000209dc12b88c5232e032449c90770ada42043ec8bf49033052c0648089010a117c40c90730aa623e626d8bee84af021412b814a9033477c46281b100b2136c215806321c24a7c7df8187011648dc0a2904701c2479a13bc277019d052e40c814a90f319140458035048602948cd91fe9033022404280c910324324859828100ae06c422f8879002600540048063262641e438c81510c06412c47c8fc502f62414089811509560c5c296850b21ae238c3249197087123e6214808b006a12bc47c4d7b96ba1a7c5ad48799032432421490b30502015c0d8845f251a3f140458035095e21e483c87190c06142c47188e1232e209442380dd23fe031c305812b03d123e628588e311c220944238d7a90f33f142578035011610a447c904b0a6a10ec45c8847000e21e406348f9a46e039c0c39221029109de0c3892b03d1095e22184908297206485340c9810a117c044927d091a03247269017203e40743ab86690296403c2a9844f118a23248cb88f902a2402401f807d002a055c80d82771f3a095c94287d9204d09de01a84af0ada10ec13b9026829719a403190e125ae3e740068027007e12bc0a49009065214d421d88b901ba07a413c866b0e461c1495d82d3059e1ae421182748193021493e848d08be02240a590a7214a136c02c8c7120e2154c22588c5118e210c92688e501923ef401e928d0026055c0a890a3208a10940bd81ad03464c5405c4c7180c6438496b800d004e05140c3927e829749f49888089010a117c98191df118e239492688c51086465c26d805724de052a133c7232401052e04484db010a117c064814b007e01f4009826702f602e42558c7084cf4bc45f7414b810a117c0448e4f240e40f401c8535087612ac256814b04ce41fa727ce4f23d549be46388e5249a2314421919700ae438496b8027007e15b40648fab1f9a14d43288723240210ec3ec815d24dd47ae7db91eb20794c0e042845f0112477c463924d00ae022426d9303240e41da981c06321c24b5c7e1800d01164c0c0a253198ca219b498bc7d30d454c46042927d091a4c4401e90e120f24a34009801502ae42fc2128151209605ec08a80b9035a068c2ec85f70c114c562fb85d30c114c46042927d091a432421480570362117c0448fc5011600d4257931120f24c4c212872305aa0b4c11b8279014a21044238d7b000d4c4e83c8157217d4c4625780350116015c03192d7001a00fc0a2904b030e14d421d88b9117a211c4228723018e029413c8237059d141620683c48193022c01a84af0192028c2828187261f05c4986c5ff034949f640c927ca61717543fb53098c7e1a22983c063246d481e2a98beea3af242c8cb9215251a3e72727c1511f55392e18b853e915723cc429487981c221e240cc06726011fce2e885408d5f015c8eb454d9212493a21ed2590e2e481a16fc329089e10ac7258e4f2512153481486732492409c31f860310321fbc3f987f111560ebc35782df08794c160ae9008a607061c06453018cea4682399c0cb0e6610ea958d07920ee3edc26d8059011612bc95880caa42b00d490a52858f6a1f5c814833125094bfe32492509af704840634c718c06141262ecc5d18e204946bd4c5d8252049c62e52fd8502079297dc73f064945ee140917a9273016483a907120e6080c49c52f985c603ca499c9332186428c10390b0a5ef182c8ff52f580ca2492979c5530aaa4362349c6930c161a42978c5531f6d4b9e0338456a5cb019c49452d98bfa0662968c5f50c114b36253809690933a742dc466589b6016494f927f1e9219c40fa8279019e21249269197118e1134305866521a23f3c95ec4af23fd49fe02c84db1f7a429493f808b01924ac6424924d232e231c957d1ff0c16113294bc71b0d494886859901f1f8a022c1949221214e4abc02b8281069a031c86c924d0cce4a5a910d01f1f8a42cc91090a6a55f429c85f820321654886045805705024882950c00711714a7e02c91df118e493406480cf01160a047df529790f607a293fcfbd095e4292938d18f249d481e903924ea4df42f42578fc0a41b493c32080391216465c92850cba41a432a930c6610899496602b82810cc60792927c6410d19491e3308717089a48369068508a443031c92781e0a42b12bc8f952038fca1cdc3f151f182ba412a8f5c0310a6a12bc21d49398cd20a0449c90caa3cf00c441251d7a3be19a41408938a2f7032c92781e49273233443f81e4926724cc85b8203215524ce105821d214124b633b81f492570ca40a3445b8cfa116a494c66f08b5248e333920281df45dc07746bf88fa1afa490c04325c9245e3319260922b018403e491380de49fa483c46f24dd240602692cc91ff014494f478f80be1e3a47ec42b24b123ee0d791d682eb05940ba418982ce06220c7c167031d1fd63f387f4837f06bc0df41c5835e07120e1c1af038505de0b2817682f305940bc417382ca05ca21cc429087110ee214843a888310a422048d786ca45ea0c8c167032106360b3818c8317059c0c541e9836207a20f0c1b103c1113e215844e83cb06c40f241e38362078a225c42b089522de23d92e690d322dc434485d916e2172455c901115522be48088d6905722bc415483f915e20fa413c8ff104d232e47f88ca91ab))) (q (q (ReplayFast.packedGroup 6 0x10496b44d9842607ec107915b2212247489f426980aa018c001912104ae009c020803f007a453c872906f200a14d411e8269047a13648db915a89b3084c23d852e84d3000c890845f091a14bc109915a84af4b5c02a41f784d2073202ac05522aa019c0fb825680ab1364221856b010a427c2a9903b00aa000c890845f0b2a456c330844f119a21fc3079109040e4bf2307c45f213e154c81d80550b2a456c330844f118a465c032914f116e4a748374595a13e154c81d848f11f2456226cc1f7200a133601e891483ef427c0fb903b09b213322a6c04100fd133603084cc8a5f19348fc919524a113660fb903b00c2026400191210a5e4554246848b229e456c8ac80cf095e13645a8452fa13e07dc81d84430aa615ac5ab854d0a5e456a2a6c099091e453c8ac80cf095e2f8a297c0610006448426cc207019644220fbd09f0116021422f84d9030e07dc94e805500064484033806522aa44242a986690502495422741f783ee427a26ec6710ca64a9c0fa81d322de074226cc08508be000c890808b213e015426c91550ad6154c59d8151024241bc26e8823258a442226ec035229d136604c848d0916453c8ad9159019e10a401a84af242a25cc59a88b90242001a26bcbd5024e2cca266c07f007e07de0a8906e8007000c97a910880072294001906f099a40ec0fb915b229e00e429a8085091e12348ac915523be23148cb9251087618ec32684af21ca4014020825f03a1134e033879283ef000c83781f70402439402092d702a2427a018c0e3011600c421588f700b907de331800320de07dc89f87d109a507de266903b000641bc45281f721ca198c043915d0f92134e93d914e83ef198c02b80370c8607dc85488fb227e08dc941890901ba079413c8425059507de33191bd12164a0a0f4c1c321c904ce02081cc800700fc00192d7213d000e01f92992212000c8aa806700fe123424581f722b5000e01f9299221219a426b808508be0174466887f119223c403e8015084a047c221856b0aa6133481d8055000604cc8e681e904f20b4c289872322b2456c26d82010f9637a487280870fb504ce2ff808508be00fc194839b0f6a16542968125022a02860ce8b3a800700fc94c91090cd2135c042845f00ba232c48788cd10fe232442688c5108610942a984cd207606ac0d6818709a605c40bd8707200a000c194839b07261ed434f831722b64c248ae40038116015409981e9000609e416582370141135e0ab913e89a7047c2668157227e1094169840f25b11336030807d00c2002c16f443d8036046216fc29d01b107de8ac914f03ee01f401e9005019e098e2578b5084af4a3480242418cc610f20fbc20121ca0476020807c81c3198c10681e4819f13342d484d2819b19a402f80dd0c1e0792065c2a512590326938921480bb017492940a38eb618e2000c0010192021422f8257203e028c807805d0aa6032c947902911fa232442688f11c9a019433b81f7254e0ca40a89009007e0c3c210811d02fa0e7429681130f6a165407085ff04c604ca065c0010146403c0ab901a81470004064806505be247480d929d2609000606482df010a123422f808901460334032867103ea09e494684db019e016412092f11f6e38bc22588c5118e465c92680cb02a200047d5856d1f9a055c7e087d9062e07dc210839c8483016426d808b006a032c958924d0aa6231c22540cf80b2153406792ad08950336051808901920b7c032928d0ce207d413c808508be24747a4928700b2136c26b8241246e061c0668665249a00d446392891f9d0906120805909b6022c01a80cb09b2493429a88c72512414226bc0591f86434404592b7251109067e0815d1f55028e06482df00ca4a3433892a7065207d4042848d08be022474d8e9f21923f1404584af006a1ccc26b84dd250e0a7c859887921aa1c6c35886bd0f6a1e8486c881920f24bcc0a88613123e465c421843b014a028c298852f048222ac0ba48198c9e019474e867103ea4a9c204891d069e42fc1e291f102fa00fc3bf916f07d21bb2399c48d2192117c032928d1f8a00d4044867103ea09e4399907900aa136429a92c520951cce032891d217e4a748f846918aa641d22a6c55320ed136604584af0e65135601a84af0a0e238c470919723fa4aba21cc2e106390d162be8c06819f41dc7e1805525d10336067800501990b7e0428257092109fe8fe854c84ef18943754257819201948cf408f8d72023c11a414ba31e1a22064c14b202e022404280c904ae407c33487572032117c38c827720464074301827f0f6a1af481284ad0c8a142c47188e1232e47f421c8575089d09fe22f871904ee408c80e86030cd619a46bd8203203609fc22788c711922394478850b0b2a12b42999025204e1f6435e427f8aa61544807902900c61f5c1a6834507321ecc92491c525f509de22f871904ee135426c86030f96081c33481b10d22242c484890d01ba47f449d91cd03ca09ec13f82df2036105c40e42778c06432a12bd01908be12340339023203a198c103871723ae493a0a5c08904ae052c26d808504ee481c83845098ee214fa13bc45f18e1095e0a5808508be02248ef8819118e239412b84db0b221c64284425782960164042845f0112477c466887f0cd2206414081e909b6231c92680cf024a052c02c808508be) (ReplayFast.packedGroup 6 0x40ec026914f005e01ec1af890f106e03740719109083e4bf48e69121065222048ad86410d1e1ed40f48425072d07a6426879100063e5c81d804d229e00bc03d8839237a0a5c176831303d12206071910900063e5c81d804d0f22453c017807b106e037420f91cd0652213441c91bd232e0a5c26e888121ca0e6432682ed0385107e426879100063e5c81d804d229e00bc03d8839237a465c14b80e32212182c331915b09ba43940e182ed083e0e64440c0031f2e00bc3ec856d22b9107e30580031f2e453c01787912076013403d8839237a213414b80e32212198c8ad84dd21ca47e411b865d106e037419481e104f20a048908723059a107c1c786a2909b402489f479180063e5c23e914e850b190c0168663009a20e441b91bd01ba23ec0e1890101c2473416c83d105060a141498881049d1dfe14b80e32212000c7cb81ff04120834872913f203a456a325c6272525185e39086a4867b00ac23e860e852f000c4708f9681c7000c7cb833d22b6402489f891d213e213419e915b201244fc14b912100063e5c26e90e50422038c8a744dd808e4072071c33d22b6402489f901f00063e5c81d804d01c621cc1af847d00f5038e071833d22b6402489f844b22ba192c14b912110322484802444b8ca21f64900434f8e760baa19ec0e3052e0cf21a1c0430f210cf60018f972242087c38a8b5a86331c5492742a38e2a1a4a12dc643103105f604890c081c740ec14b91210cee038c8ad872122b205f437f81f483ef08f45a2417da01244fc48e909f00063e5c026800900e6455426d817d04221374872417d80063e5c236901f00f620dc8fe85530895038e38380031f2e19dc026821f01c6096c0fa827902fa43940168643087e45548da845f00f620e441d835f237a224448781c305820df4349417d80063e5c0be8047123d05f633b81f505464a9c1b180031f2e07dc1d9835b02b241bc0be83190efd096e0018f9700de3a7a0fbc67700063e5c78182a3053e0f140a9909f00de0d3c95340e380063e5c10f87070cee0134781913f01c607cc30892a705460a7c8aa8015001210fc87288c7078a0c0c175861f03a5038e89f80031f2e087c3838677009a3c0c1a48343067a427c12d8279053e07ac1e281f7004e412c8728045008e40148a7906f011610a423f864101c601ec41c835f104a243c30b868ca097009c0018f97043e190c21f9155236a117c82541f7a27e000c7cb821f009a231c8aa91b508be07dc872802d0c86412e03d883910760d7c8de8891121e070c160869305da10543da839c83ef000c7cb81f7061a40140e69079046e4aa2463c0031f2e013421f90e503ee231c802443f8cc211cc21f425b867a0d0c33b80031f2e01340fa8013001201cc8aa84730cc2096c872843f805a190c838425b9e0610fc463900503ee096a463c66100063e5c239904b20f110fe0e681d1061a187411a83c4852f19dc0018f971e060a6c14b81f503e6004c004843f0e46456c1108219227e43941a1833d118e0f1412a88ab8d7208d221fc29b0cee4aac14d867703ea00240f980031f2e3c0c21f915b0442086489f90e506860cf4455443f80063e5c7819201087e44fc10a90e503a2074c12e82550a0b0b84282443f871e0b4a14bc0031f2e0a5c8ad928700de055484f441f8e464aaa14bc6772076000c7cb841f052e117c239843f22a90a5e0018f97009a41e4802829721ca00b403d4297853619dc0018f971e0601140fa829700de3a7c89f441f853619dc0018f9720760134781883723fa107c87281f503e60024039915508e6198422684db22b21c94382840d0c3a1ae40e881d304ba487220fc29b0cee190c20f913f20fe45540fc8073117e468283fc35f121e000c7cb84730fa248f220fc839237a000c7cb802d11f608dc321835f121e0a6c33b8f0303ea07cc0398343067a455423986610d1a1c1c38282cd0d72107c1e250798052013403d5077808e0c6c3325075862a074a838c45900f5414625591fe80ab010c0bd928b0efe14b4176805524a1412e1af890f249e453a12dc25b078941161898112a07b1904814d25123fe409e2e28521204b12ec46a88f49243407c478906f00864074872914f11e241bc32681c323f20bb411b8920a03f000c7cb8027005a00ac872906f203b194c807c31303a537a61798de8a013000c0af8f969d3f054c84f4e9b80e246da727c64d23fd23de33788f69bd3192c0e14d7ba29e31c632692bc927303748fe81e500ba09e48dd909e925b19bc352491f82b241ba48ac07b242e0792482c72d05a923de24490dc91e3000c0ad8f9691c7057c89f44dd80063e5c781865303a6232484f84dd22120824471913e89bb01bc26e48e380063e5c18988e182b641ba464c0031f2e054c0a7913f062641ba463c25d061a073245dc67d03e922ae0e981d1061a09541e248a58bfe06b2426c14f20dd0a5e0fb825f03a2490430d861d060622ec14b801303e608d41a183c483ef0c340fb4823a46a01fa40ec71708d61a3240cc033047a47e2399c64d229d199632c81d28c2716942b445958ca6074226cd1bd12161a32134c4db248d095e01d864d0c1e0bc402ac8c1105a070a001c00322420154134915509b216548728257004e00fc01e914f20de40142318535047a14ba307c53524a11656020825689b3000c89084d921ca)) (q (ReplayFast.packedGroup 6 0x10474c52b789662daa958c349249529362598c8e944b289495b8e40944b08f41218ea4942f05bc0b580de939f0edc1e182730b6e16ac4e78ec91c6628942688e95048e285c2598ec0944b38cc76485b702da16ac0b781b3004a134476084b312f1288675882811cad28660b6816f1441273e96283b7078609cc50c816d02de273c11f82431c5e06cc5128024944f136c9584a25848616ac2db84d11c620f0c1de918d054e38a451282810d9228fa512ce3107860edc1de85ab054e38a414087fd1499288e90b807a944307440d986210049273e1db83c304e6286496285ab0b6e13448c689ce942f05b40b78a21144600924e8c9d1096212b471b49d19c7612cc76e49cf878605b41de816f02d60a9c50b89d1004a28944e792f1144127460b58a2714462744978c0c51cae12cc71452e9a5d207ec1088e14a5d33a4c1028e12a5cb4b9410982071d254b9675181fb1d6d4b3e38292c7a31a0a9a962c3b7078609cc50c816d02de390475c92c5004a06cc752823d03f627ca962c3b7078609cc50c8eb91c8205bc0b584311dc23bac01a866900be4b1c752823d0c9a07ec8fc92c510d54b1e31081d0a58b037497e81e52536397a50cc16d02de06d401286211432390496281d11d494b1611e894e9433286411f894e9433188450c8243129d28660e88e2e942f05b40b78a19142e009295bc23f1c5d4ac68c68e288317049c0c551ed8bb60fa48f652af821e0e4a956c315039d4aa604f8176a53f1bf48da46cd8d9a1b6431c527189e616fc04f817711e249c2949c6550a7d4a3e1f785e324821ff43ad926e916b228445a528b8d6e16e2943c1b7036a0a9a942c5c31d3d4a0e088927f8ee2151209ec137027a009293ec5230a8149c62df9108a4df1b5c3658638a4ab1d8c3ba863891df126c249866f2341094e41888ee816302c40c2424d84a60e8412652538a36033a8a8d1491f1a119c8a8524d8e3a4b1a923c5dd0ed249061f787fa82fb05f42dc51218bc644828f8c3cb055a47c291bc62d0f050bfe1d582fea46b1044910c79f240f17e440151f1844a093a8f5c52111e5479e2ea87fca3af19ec0f951c58ea20bf2079c52901e546ee1f187fc8703027c127430187a206f41c08300923f195c0e8428d851a247c274519f869201bc8d2519b8e7e03a28acd1590519463e32b81cea2bb1e84401515b903e227c199515990ce223289fd13f126a05e217dc3ab05f54556443883302f1453e11282af049d44fe36485cb0fe944861f787fc84730eac11c82faa213127c25d50e58ed61fea870c655258d43664138618a1af1ac432a86eaa1ab0ca40eb8375210243da83fc5d507da17d420687fd10061b4c83f509f87da427a868c5af099d432e1f685d50ff542a624f84b4a14f147c29f50a59142218a84fc5d51f2d420633b81f2a0ff19cc8f0506f83fe43b2825c5f1018a064281dc26d0cae074a80fc5230acd40760eb8334a0130ee41905005893e13a2451c88b11453e5e36f87fc9e0b46b42744f018cf2115274fc0fb02e937ce19283bf04dd3736291853e9af71aec25a46ab8d5637342c58df2999f04a419b425185de094264cc89905f924e64788178924319ac352491f906a237a427c84f02c123c646a885891c719640e748e1895216e2427c855109d1aae2c986aa919319543be862d0dd5231e32981ce9103333c0628c9888af01c422b47918c9a2062399c48d25c9060e021811b02d2060c2dc441f8cd2079214bc86d103103a607482ea848b22ac1e241e98c8600b441c8837237a037447d81c301c20f44112808c824700b4436825a811b198c02880e111924732001c29703d2030c0018f971e023c14065910900a2107c872802d0f222204036807b107220dc8de80dd011a1ccc0919005118e456c331864311f603848e681c3048a08ec464c2d907f60a34453c88b114d231e0f48881011a01b409190050f22000c7cb80cb2212014414b841f21ca00b403d8839232e185c2448d7b22b11cce3c880031f2e07a4065910900a20a5c20f90e5005a01ec41c91bd118e40143998818918f02340f4888100da048a05dc6630c861c5c346408d8f22000c7cb81e9019644240288297083e4394016807b106e037441c91bd232e09e414e81e52242182c40c91f9200a453c11b808d067a47fc83784ab008602ea298c669005a0144905807b107220dc8cb91bd01ba47f48ff925123f2070c86f81e5089e127c290853107a20b641fd82250bda4b3a440d15503d2032c88486690f22000c7cb841f21ca00b4028829700f624e441b48778bea200a30bc06d25c1107e0018f97083e21dc22f92e122aa11cc236915b22b219ac329861690ef23c4837907722ba000c7cb81e90196442443b915b0c7e198c14b87c90d1e242c8cb92b5229d21de02380031f2e4074471484d8a724bfa20fc0031f2e07a4065910900a20a5c004806d00d2455484f841f22b611cc0a788c920de074c83b863b22ba1f0c43b44a3a32e01440d8802f0c82209492891ff094617143bfc4e9106223d220fc1e900d2427c00486531192074a14bc1e900063e5c065910903fe0a5c87240cb80d6032a14bc1e900063e5c104820d040a44fc8ad91210ca60a743919201052e074c1c882d2852f07a4005800905bd07a60018f9701c6442414b81e903fe1dfc02390e483d321343c880031f2e) (q (ReplayFast.packedGroup 6 0x3b0435f8ec5099612bc76285b10b5618243018aac8d7f05bc0b6833d0066009422080050c9e1c9c35286a3091e385c322815f1d7d19162188ec31d8216c42d585b50fb21f5c765853f1d9a1594299855115a109663b487fa8067191470b80330f263b0a019c33d08820014327803308be11a412c40338c8a385c71981b31d2a00cc0da8eab076e0f0c136833d08821afc45c871103fa3afc7608c710ada3b14765848f24ad1c462db81690b5627cc4d38a01013e123c2658a048d7f06d4755805f0cd206cc74a816d02d603748fe805d2512113c7408ecd0a9605341a683291d7e07f486f464583663a540da8eab03fe251a220c16d02de1eda19ec0050022003c19e87270c9e16c41de866b0d461ac43b08638867b3b0419e8e17001e0044002864f23f619ac38d86b10d7a18e437587b50e621fb43ad8ecb0c921afa19ec33d00090cfe31286f2867b3b0401f8e6b1c6616ac2da85350a820cf476291fb095e2f8219ec64f0b6216d4393848f0d4a19bc3368ec31d9a159423185511b81096676287270d4901260b58144800b001476080051c663b244e78049048e3a5402080471c2e056c73540498b5616dc26880051c663b2425989cf076e0f0c13980490082011c70b8e6b04b2056475f425984b239ac18a8a4d19d5096673585ab0b6a3b2c2a39310809316ac2db84d1000a38cc76484b30c8a273c01383b7078609cc74a82591c2e0124220833d062e1ffc19f8eca8883385c74a84b31d7e0854647433d896605ac3228169022e14b422088c1105a07040ff8eab233e055474042599d2a05a46128027007e39ac07d8169038a21cc8df92b7088100164e78027076e0f0c13985b70b56001472084d11dc20cf47118041007e28947528e770e2223dc4e88ef3091e096477c49d1895e2daa47bceeb08c62da2388c005076e0f0c13989cf1dc20cf47118041144a16ac2db84d11c824b842458b6b095e3bca323d18d1cbd0cf600289cf1dc2009c720833d1d4a1166023834182b639da19ec2110f2221cc1af83411df20cf4775805308ce01ea1a0c2110f2221cc1af847f20f201ec72f8051142e0a9475c433d84221e4443991bf06be49ac83c8c711cbe23dc7794005939e0edc1e182730b6e16ac002833d04861c4426889d108b24b141a0848f09163b7c3238ed893a316d42d5803f0a8216dc268833d04864a442598d0925e627449708e70a5e705a495bc0fd18494a4612192c506824b8476c86471dbe224e39085168c8f191c38582130cc211bc4494d19811602924e8c5b70b56118c2688cfa8e23273c00283b7078609cc19e85b70b56386c25984d10e21224e26c81c08e23273c00283b7078609cc19e824316d5116612192b6867b009c2db85ab1c16010401f84d11c6e28947178e2b04b238f419e89d11c5638dc2d585b50a8214d4684433d9c5638dc2d585b5091e1c848dc8e390a821c3c23185351b89096610988fb10e646fc12c4005939e009c002833d1c7219d43888e3d0e1618f410f8893144a38bc22c91bd236a242c22f86931c6e16342974893808e056c7154711800a0cf471c89cf004e46e471d87111c6e2744322847923fe22f447286030a150cf600289cf004e346471e866b11260cf42338e36867b009c029807b1072465c8de833d1c5e191c22c433d808e38dc71586450679224e71e89cf001e00441db83c304e60814108821b1c6238bc9798e3503ea4a9c32981cf0c5a0e349484459944a47e47174005939e009c1db83c304e6001444984591a3241c68c68e5c9a33014c385863d043e11cc330907088b3116476f846710f11166385863d043e11cc330845920f1224e44982430b6e16ac26892b71db1224e2db85ab0cea46d422f84d11126463497f4893848621e468c8edf04f21c2c10f82bf20f20d7c44952ff84864adc72b4d19809a21e476f8d19043e0a04070921720f134660fa8eb09033117c24286171dd1001600285b70b56133c12183b7078609cc1a0c9d116d500161a082110c8e2064439835f139e009c0b7816b2372001414b907900a6014467bce5925fe3aca002c3b7000a090c1e1827310de119c77187210b560edc3ff870f0fde3462437c47d1db100161088647103221bc422866b0486009c3288cf7014a0014045829708be4c1439086a10fb211c40af8ed10c2e3952982c243076e0f0c13985b70b56133c5b54cf7804e0edc1e1827309661944323866b04860edc1de89d10e424c1435087d9084e3b3c387841719ed4c16108845f09120a5c0298ed8949b05a407d8c248f2b1e5403d43418682090c03b83b7078609cc2db85ab149a4ba43878c930e42133c04484b1191d293612189cf076e0f0c13985b70b5616d4023865309a24c1452692ad0ffe151c98482051d6239a475d84b3262314e46845309991e32544e886c30e42324a526c2431d5a3b3c1028a4ca60b090c1db83bd06c6086c213841719150d0612183b7078609cc1a0821b16894c0e0b7816b25ff0a9406f43418cd6273c0078011076e0f0c13980cb03ea4a9c97f8653118e0d0431686f9252240841c6845f1caa3b3c43cc4b310f14bfe74b92fb923a055473e4341819619ac00883b70782011c32988c724324bc472a8ecf064212cc3af834110f14bc61e085b5107a4bc2979c3c10b6a38bc71e8e350ca619c441e863925e34ab43a152c59c36) (ReplayFast.packedGroup 6 0x32c72a4c3782de05b476781b302d201ec6478c1f140e20e40129197008e071c21d8e6d0206327254eced1123a1374743814f1ce12a6601982371233035c2a888dd01f20014477c5b70b56132c2a440f98b6e05b40b485ab02de05ac71e8e211de23ba4014846d0856014c4778919047a3a8c0d984cb092a3b7c61b8a99153a026c01280471cea03e441c807b040a086c0a78eb715263b5207cd197104a03e421d49199c7a38847788ee911de11b42db816d02d216ac0b789191d4606cc2658495186e33ec54e8025008e071c73a80fb1aa52466477805308da00a4108807b1072210c68c907091df12bc76f48dd8066035c2a888ef1de2388471e816f02da10c448c81b5004a009c76f856d1d46011c73a8c2502de05b421881b5004a009c71e8ef10ada3a8c0238e7511ba056476a4c25829e3a2a2b6c479184a15b26b1c75b0e8524a60da8cea91df24642a885b10b6a358c46e883d0ad223bc4944d638aa20edc1de84270b5616c43048d0982d205ac0d34ceb8c9e0f042da86b10d7a18e43ec87d70e8532c673981591da524662a889190cde001432784310b6e0f0c1db85ab09961ac438d86ef0dd609b40d986390d7a31063ad87fa984b46546384ae59d6a3ac474984af047a33ea48cc55101ae00cc71e8e211de23adc48c8ede95a309b40fb8ea2923301441028029095e11e403d8839106e465c06e91ff0c1623fc0f289191cb92ab610d8ed495274ac47454a8788ce3b7a540c029005e38da506ca0d141e2d9c1578bc8941f0ab415a8b74941b2d845c682bb16fd1e46108821b1d2d154600286b10e3a15443278791141d21be238886e940300b40148e2e8f2319ac2d883bd0d464574953456d84221e422a8c0050aa2035c0198e3d1c423b7c014856d14023a8c3c8864d10e60d7c506829720f2014472e93031d6d283622f846725c23ba2500ce210ada1c7432b8a01141a197433a867721fa3adc03d8837231a2862506c6b10e3a195c50686ec9433037447f8e5c941b06cc1db85ab1432073c0088a03a4aa1fea2b6c6b1040a084410d8eb71d463b540da86770cae286497880110c71154600280d700660f0c1db826d0aa2283471e856d040a086c75b8ed50cee41340aa8e8a8adb1ac438e865714023b7c01481b3054619cc5408ee9092e014c03d8839232e15b477d8737140618e2540c673086246843d486388d5b014c90486ac949b1c7495d4a0d854619ac002871d076e0f0c1368657141a1a8a507c66b07860ef49674a0d8cd60014358871d076e0f0c13686570b6e05a41de85ab02d61f5c3e984270ff61bac352919d0351154601980d7000a1ac438e83b7078609b432b816f02da06cc1de85ab0b6a386c710866b237228340128639008e071c70785410d4614d45078e150aa21f5c2138e19082e080c65845519c3a05a42d885b50aa1283e70e81690b6216d4953879b0aa3389c2b285511ac603ec6204a0da37219ac70d86570e3a0edc1de85ab0b6a00445068e15254e074c351838d1c32283c3e984270a7e389420b85331501283e0b685b1077a0f042da816b0aca05141ad4a0d8022387433586570e3a16c42da86a303a6283471385650aa22b9450782bd04062a1c1c88e18941b386c2d585b50fae1f4c70c853f1c4a080c2998a0c942f1f3c20b8a929403117c9708a0112423882500c45f1402119c4908ee89403117c4908ede81af035c4e7c45f25c2121c70e84651c35249e04f8b60923309e450b48f79db210fc74c487f89b6463472b47bd8f7a1f0c77287371dc51f067178e39087f014c21f42a38b620ef4401425b8426096a06bc0d71c3600cc10f87cb1c6e0a8c014821f121e0d7c03d815f02aa014c0288ecf1d0a3b6446e8eb081af00cc3e580d68f2719dc3398ebc8237014c22740d78236087c06b835f121e0a8a06bc11b043e1e4c06b91970f81035e10f802f0c8205bc45b92510ada14b443f8e3520f2055472a80d71d0521fe03d887f00a205a475d89191cd121fe0b4816b00f60554029887f233e045c18b8e8e90ff39c446e8e648d1f05b40b480470229046e3c98e0b1c3200d408d8213040e384c70a868f116e15b470790771c491a3e41e8e270cbe16c42da88b923fa19dc8268e110ad201748d08e1c8237046c32f86631c4e20f470a411b806a19040b681690d1e49ec4858e0f232e46f4928856d0f2214b47128e13062e011c08d47938c8205b40b4821d0f261a3c93d890b232e46f40af8e0b1c1e00d43c892510ada384c2968e25008e0c6c08d4793843a1e4c3e0c90b05451e4e3318661043a05b40b79197237a22dc0af8e0b1c3a38547078791036a384c023843100491cc63589218806700cc1a4c3b702d20ef40b584270345079e1008e9483c710c424b403380663b1c0b6816b0f2605140a1832906920d347558ecd03c628044e787110f82079c3db80511216385c8cb873083c716d42d8856508623b343e086630a9605b40b7816b140200940d98e950c8608040f3892700ae21fc729929b03c51e4e740879311ee28160b681690b5616d408a8e4b0225280623d8ec0939f08041068e950082385a3c9ce810f2600fc47bc1511cd51e4e3c98e808f6f197c3e0868e8f27055470b4731807e3b0445b8e6a8e23190476046bf8442086475f900f1d290cf603e8494806738cc2db816d0b5605bc19e8033004a))))) (q (q (q (ReplayFast.packedGroup 6 0x142c22792890a96389c33984d51c42241c712907b1c321f3448b44d58ce61352285c4631c35141e3cf856489ab1c8470d92bb10f2388a21dc1551c5900ae0b68169005628048228e2a84b71c8449041f784f2036a07cc1511cd103268b38b80814f032423d80a681933b642378ede814f118c774403384b60edc1e180a701f2010413680c9006610ec01f84d503ee38aa26ac5b50b5600fc2a086430082009c0b4850709aa22dc29a88c1184220b407d81c28a0f05a464880fd183110ee01f804100ee16ac2da92c51cce150429a8b5484b7029c07c803f0082032412d803302d6087410992e51d2e399c95881511cf903e603e80a68193032412d8e3d00660f0c1db81b3001e06d41368ea325ca08f407c40c984b63b7c21d8033014e0324002871d078605b41db85ab0b6a05bc94e85411cea14d45fe8985057200945b7804104d910ee12d8e3d014e00cc1e1816d076e05bc4a4802500822b4212dc0c9014e00143278727091e2482064c005019219dc12d843b1de221fc953443b814e03240da825b1dba19dc019800502da16c42d585b502de4a9c21d86570082074c01284311dce252410e8ed3107a41340438313071a3bdc744856f1dea39cc2a385590f7214e46f8443b84b638ec01985b70b56132c1e183b702d209b404482130aa1096e4e8850b04b611ac23b8ed884b7142c4e880c90cee07d413c887303aa096c76c8ecb0cc2016404584db2571096e0b7816d019206d412d802510e616dc2d584cb0875096e285803313a21c5c00280c90b6e16ac05384cb0cee4a9c43f80cb10e60f0c1db804104da1d5c2579215117a2304472882d0a0e096c72684db1d39142e01989d10e2e001406485b70b56029c0da84cb0cee4a9c43f81f510e60f0c0b683b702d205bc0b58431004a010413689f70eae12bc90a88bd11ca4c342854757808205a43ab855093ef1c5c22f8477253e13543ab8c9293a3001406485b70b56029c0da84cb0cee4a9c43f80cb006621cc1e1816d076e05bc76f84af13a210c4012804104da3a8c11e8b6a93a3397477484db17bd21fe2d883bd10fd21ce0648677000a16c41de92a710e638f443fd15d0d7921ce01980c9019638a405381b502da05bc4398041004a10c471c84db12fd21ce0da8e3708ee1c5c714816d02de38bc1098873004a10c471c84db141121ce71782131c6e00fc7158873107a390c32f8535241921ce01f8e2b1c5e0edc1e08e35063a0bc45a447579dbe084c74c44d589aa38da064d18d0191035e2db85b10b5616d471c823d109103261e180c901ae00cc00283bd054e21fc3ab88dd11de246412d8873237e485451049199cba0a0475b48ef9d260a0472648dd8d624b0a3abc0d7006621fc1de83c3054e1d5c1db80c904da23bc22f88dd16c208f474c84771d4523762db85b10b5616d45a391b711b923be019887f07861d5c1db80c904da029c2db81690b6216ac2da84cb0aa24b94477848d11bb237475948efa5ca16dc2d885ab0b6a46dc57288dd83f6212243fc3bd07860a9c06480331c6238a471781fb05022d1a3abc0d700660f0c1de918d054e1d5c7188e2909b6484a3abc3bd0786463415385b7076e032413680d7006616ac46e84cb10fe1d5c11e89d08eaf3a4c3ab8e4d0cd2136c045828125712376230887f9d32395c758823d09b60a046724719979e2c5404f8b688aa32c245a8809f1689135611e8e988193035c0538033000a16dc1e1816d077a16ac0b781b30082132c22080250aa24634153871910fe4aec383871b01923adc7288eb108d6136c02c84d4819319a41408e5708c2397410380c890ff28fc52084af09b6395a38cce311c52136c1408a408aa310c471c8ed9087712bc4bc40f982da05bc4f989f70049035e8c68eb51c76029c01983c302da0edc1de816f054e396c140895512a20094020826d011208f45b040a78aa2029c70f80050066035c46e80f90e3610ec10282111d6a3704044443b800a1ac401980d70aa2237407c871b0cd61c141e183bd258e001401980d70aa2237407c80a707860edc477826d129219ac494816f02da06d40128e1f008e32c2053c0a711ba10ec38c84af144e38e238cc87f1db110ee01980d70aa2237407c843b000a1c6c5f9443b8e3200ca053c0050066035c2a888dd01f216dc2d580a70876384c265866b0e361ac40d98e1d0e0a246426d8e0d054a385438c8ab3199233ac1018e1892331c6c38c8dd288770edc1e181bb04da246401940a791ba029c23684791db1029e0198551000a035c46e80f9014e38e421d8205042238c47258e2e8877014c5408e3700f620e48cb91ff0c16289c90540a78066154406b88dd01f200141e183b7014e09b447740a7953200cc2a880d711ba03e42db85ab0996029c0b7816d036605a421d8c8f183e281c0128047038e39c407d8c9c8877081410d8a9d1d65029e54c80290066014c61b88c5119a465c421883f1a32029c03d82051d9610ec29680fd0d1e3b3a765cecb1cad3b3e73480cb1c8930de2db85510b56132c54c803301ae237407c8005186e086c2db85510b56132c5a84ecb81963ac261bcc370b620ef435e8e858fae200a72ac8fd1dc9392e38d8dc18926408261bc053005230dc1028ead1c9622f44228dc09c9705b4767816b23fe10ec305852d02361a3c2a58e6d028a053c7414dc19a32) (ReplayFast.packedGroup 6 0x3a9401d8e4f118220b48fc82190531191e0b4816f0172185601e804306830d04711456d88ca3b820f4c1211df23b8423282631dc212ac76481211df207a414cd2791c4507a6320821f005e07a48ff426387860edc0b4816f017202f4022826e83d300bc02987948243035477981211c4646e477585b1077a16ac2da8ee108ce19ac39086a90d4a194432988031dfe3a9429f87d70a663b5c10a8cbc824316dc2d59279000a1cb4268851681c705b40b781b500e6009206ac0e301aa390427783c3076e098c27785ab0b6e132406a8e4102d205bc090803d017104860b4816b1c46048492e8ed682430a6472f8ee102423bac230805901c63a9427785ab0b6e132406a8e4102d205bc10a81590aa239dc11b8043017d048627785ab0b6e132477082991cbe038c75280d51c8207a49148237007a388c23c804d0aa207fc10c82151d723be40908ed68aa3193401d886d23f10a6614c8ec902d6133e14e80da8533038c06a8e4109de0f0c1db82a904c709bc0f4c5b702d216ac26480bc825713740a78e7681c70354720804509de16ac2db84c92451035604c80e31cbe04ac06a8eb8825704ac71181d503d2038c72f82630412241c76b84dd1cee0a64034814f1d190a66071864684c713bc2db85ab0132133c1318ee083d304ac711802901c6381c0b18ea50aa23be4242821905323ae4028807b024607a214cc0e31cbe026406ac16f02d601ac002829901a915467528ee10256388c01480e31cbe11e42b68c711d9223043df883f1d7201440ff807a8257038c4728e5e81c713bc2db85ab0132133c0b6816f0116038c711812b1d72185426d8eeb086219d403391b51dc2123401a84af1df2485445e8845014a08dc2a88975004915460b48041122e154230ac4ef0b6e16ac04c84cf1dc215662578bde8257038c711809900ca4bd400240e389de16dc2d58099099e0f0c1db81690256038c019827300e621fc77541e182aa3a32071c0e31dae04ac492806f02a63a32090c91d0ce216c42da8073107a15a48d040e3811604ac0148919009a030c2d885b502d6185433b829b209a22dc1a58e8d0ade3bac07184db11fa15644668c7b15760484415412b9d720784095491988523b82095c61520f2485c095461588f23b82095c08b009a3ae430a8e8d005213bc2db85ab0132133c1de83c120f220e441b919723fa04ac8ef82811dd63b244e891cd00b6199c77c800312320d5c65484af1dc12746014832d06623b5c00189191df2485477049198cea1c8c3eb86a31dc218ec95e46159d7200a40268615090641e441c8837232e274406e91cd065224624e8c60b257a3b8248cc83723fa05b40b591df1dd601c40a146159d720786104890703fe3b5c75284dd068104ae0d8884701ba07940f080c70c2a04ac003487f89b621fa48bc2011d49241e75c820d1df12066236881891f318f4106868c91cb01848c648bb9d8e11cc76148b780e622ea43fcb1916da027c5ef4879a2be2c8a134c2691d66081c77448739cba081c728426984d23bc426d887284d3081c1348eb490e705a448c8e75184e03f4697426988d609a2435c16902d6068a420c8411d56087c75b4841840a083476345958b2a13523e0c80716bd16562d585b10c1113560b4816b034907be3e08e3c838300cc0048e1703de383403584d5076e0f0c420827310e6388c705824300da387470a80691c2205ac62485951c26070443580dd024a437a439c59525d1210626a803303de38340358e151c2e210426a803303de38343ab80691c2201ac70a83bd078238641ab832d169521061018e190eaf005c00c866b19d51c2e327866b252d135601981ef1c1a382c26a82790ead13567068e171c4201ac70a8207009601b470e866903ca21ec448870b1c46002426a87b98e2a0afa3abc16b01b507be7058e17006600241e183bd018607bc70e80731c2a0a9c14087b91c42081c92c887b11221c2c71184d50eae0afa3dcce17006607bc70e807300e20ef406183c3054e385414088791c22382c00483b7108213543dc887304d921e67088e15077a0f0470c835704060cb464b487389ba054470747b98b2a1ee2420ce17006607bc70e80731c2a0a041de80c307860a9c7058009076e09cc711859504861ee69748c888eaf1c1c33a92ba8e17090c38582be89ab08dc3ab41ef888600cc2d885b509aa38540378e110ace154c0f788f91c3d07be01984d51c2a01bc70885530b6216d422185671c16385c1e183b702d607bc13c853904e6388c1218c4f018a343a29cc6771499142e3588677077a0f0432789290d7a48643cd835a83df00cc26a8e1500de38442d885b50886159c28581ef0aa6382c70b83c3076e09cc711824316e107be019806f1c16385c025800903de14e43abc23d123e384a29cce1b08c638442a985b10b6a110c2b38d010a72152424b41ef87861c74358803303de01bc70885531c16012c00b800900320edc2d5823704da195c0e9853914061baa29cc4ab1c3600d42318d19108221148fe88bd25ee113a285c03300de38442a985b10b6a110c2b38b8889ab030c70b803300120f0c1de85ab0b6a075414082a709aa4ba410382031c42386432984dd03a6383c18a8e250a8614dc5c344d58886030c01981d500ea0ef41e182a71c2e19a4705808b00964bf48bd887d01ba136c46589091c3e)) (q (ReplayFast.packedGroup 6 0x1ec83c802a86830ef4019806d078601cc15380050d6219d4382814f8e3a165206ac00501aa00c61a080310a16195c0f4803300120d240e98313108201bc0a7821f184a39d20a7c3410062210428581e9006601bc0a7450b8a163b1c10c8e948a17087c1088ea280630d0401881c11c2e38840f482131c25053e1a08e811d8e086474a865703d200cc00486bf029e39aa1a4c3490442087c75f4349955a3b1a1a0c349068207a43ab803289bb0e340a341e9808a07a21a0c0310682385c70986bd0062083c70c85b1077a3a121a0c03104d20d0474a92fb0f210d0610a82111d7e19c40da86bd0c8a33aa134d2e91d563a540ff8e1681ab00141a082a30a161ca432780310cda09a435186470fa6035402384dc8a1719c4492829b003201bc28581f28ab301c42b244dd80620edc1e08647064209844634341800a15b40188341091313747108e15041638621a0c34101aa002449243418ada00c432383411c3212242ac8e20868300c42b68647068215643474341806215b432383410ab31ca42ac46478d5a384c70a81fd1c3114c632385311c411e563d883608ab319dc14d92ba89bb13742ac46ad8d5a08541048e928d5b3ab40ff8e968d1f3b5410c8e96868308841a046478c8e3adc0ff8ea28c8f083410c8e928ab33b541068eac8a6338541008e1289bb08841048eb68913085c1108e128683388410a8ea283d3195c13581d0806300c40b485b10b5605ac04281a5091e1822018c03103d201041a084891daa3a8c0fe8eb68913122410b820b1d25122674b82011d590d06004803d25ea00ca0f4c03109123b541a081e91d4607f494c8eb6868300c476a83411d8e080c75b4489806212241a084dd1d56082c75f44dd843a081c756434180ca0d02244c03103d2122410b820125323ab2244ce9704164a647494459898e48a2018c0310ada116403280631cfe3a0410387571d1511662b68341a51a00ca134c7d7254507a602080d483cf1ca4327892c806300c401e800910d6109401941e1876e16ac37886ef0caa1fea043c16d02de18bc3188024806315b4018807d00ca1d5c9728ec703ce3aaa018c0310cae074c06a808703a1048640180f98ce61c12043c26b00660c4c04385ab0b6a151c3ab81210066018403383bd07860194153804b02d205ac43980f9034904862db85ab099600cc03080671d8a394c7198ec11d86136c2ac40f98bfe09a2018c08500fa117c247848b009601840328a0501f2048432b80d503a209ac01881511ce900c60d88663040e394c7198ec3006239aa090c1511cea080473340d584c2247a002c16b01aa3bcc090845f1dc207a4752803b0c9a0014711848f09163be4775866103c2080410b8eb91dae0d04746805d118a465c3078e77007e28121a0d2b125ad078609080d51de60014711848b1dd6123c77c86611dc207a4752864d08be05b40b581e11172465c8fe890b00ba1edc91e8e8d1e061f440318ed7069a050a0f0c121000a388c77081e91d4a193401d845f02da05a4928860f0a5a39dc02ac03f022900160f0812100ee001424b8eeb1dc207a4752864d0076117c703816300aa14c43568eb91e923c0a02ac1e91d4a07fc10a8eb9123a3b5a002cee103d23a94326803b0242117c06a8ef302d205ac2448ef90432056c73b815502be3a3476b81a300e20154212800483d307a402084591c4507a609080d51de607a477c848f1c460d0426e8646868304840f48ef901aa3bcc247834083d316ac2da87950a7e1a3c06a8ef3024207a471187951dfe1f2477085330b6a16ac29f848b1dd6198432081b308be05b41db83c102de05ac73b80390c1e22e48fe805d1d1a018c012862115b2074c190838d02851e560f48e23010e3b5c3ca815d1ced1e560b681690636044a0f4c1b302da05bc0f48eeb0862009403881e08e33196483a41e9824201dc33f8443092d04ae13c812a8237014c017807b241620e441b84e109be465c8fe9029023504860908ee0825703740f2412182421c64764879500ca01bc7118e8d03d2087c108821b1df23a940958ed683d304843ca80651c4600bc38c8ec900e63bac0f4804b0012035477983c3076e05a40b7807b1072465c8de87bf0c1619848ff8ef909561c848108ea504de47e405f8a248f7f04843ca80731dd607a40328e23005e012c03d883723fa01bc02e8e8c8f2b1c640f481210f2a388c017882b1d923ae471187bf1dd520ae38c8ec91d7207a409083c3077a01b472f82a705022e023dfc205009619a40aa8e8d00d2397c51188fe8f2b3ae438c8ec903d204841e185b1077a16d4030806700c6397c1538eeb1d1a159c14085531a511c660f481210b6216d438c8e2300ce018c7758e8d0ace1cb62a98bd48e3315b4323c15f1dad15b60b5816924b907a60f4847d1c4507a6090806708c63baa090c1211df23b8423d81e91c82048477c8ee10ada463472f808b0c8200d421485ab0b6e13441e183b702d2191c7118719162a25ac13a8047038e39dc5cb810301ee494402692a08c8f15b477085ab0b6e07a42688e4107860edc0b485b5007e01042a08e7704ea14d461c8dbd013e33fa2b6cee102423be432384650ad9191e0b6816f22e918565878b63013e2e620f4c1e90adb4b847754299911e47e20f4c1211df23b84320816902de07a42b686470956185405b823704be) (ReplayFast.packedGroup 6 0x116405b80a5046e09ac46080d70325029625580a500b5022e08d80d5011620e403d804b0245022e38b809901aa00142db81690b6216ac2da816f232e46f409791f3095602fc11b826b11f6022c424412f81aa00140b4816f025b23dc095c26b016d046e00280d500120114096811b095604ac8cb80a51db2016c74c8717087d04b60228009013203542db85b10b5616d411b812b232e46f447d884901163a62095c123107201ea091c16f02d6014c028804d19ed046e0b480bc8117190421480d502c6014c330807b241620dc1af91fd121e113c04587e90fd6380c0d78820805703540028ec300a61984015807b10720d7c8cb91bd121e046c09087110d1a1c1c0f041218956131c76291f31d81046e06a8005046e09ac47d8e9481af20b447d40c3846e02fa045c5ed0cc2190440e91ff093e40a203ad22900b7131c76e402b805e3b02014c0092319001e1a086ad000e00ac00286b1006601a403583410096035403a805b1c723acc743802900f620dc06e80e124be09e407c8eee80b70354019804b0682001c0358069000a1ac4015805b00ea10ec33080c301aa05ac014807b241620e441b835f01ba47f4487808b1cfe07dc070408b8cc2113c2f6842b09de001435880d502c623f42ab808b01c2437c13c812f01f238242518ee48117035475583191d6101d67748e3d1d6e3a2c01486690f1e01ec77e8837025603e202dc02b000a1ac4019800700d201ac1a080d50116035c02d8ee91d6e3a2c3c780f91df9016e1a08007011600cc02580d500b621f41af8a8100f5016e06a8341000e00ac04580d7000a1ac4019806900d64aec07c805b1d663a1c92f8eee80b700cc003806900d6012c06a805b00ea00a403d883723fa046c38b8eb51d121e3c77b411b9d0223f476640d7806601ac025827901ae3ba47598ee70236038206bc0330096035c71e8eb7005219a448a40d78066012c06b811b01c23aac38b8b5a823700cc025816902d621ec43e889106be01ec0148e3303461c5c20a82c081af38ec75a802914460382045c8191de211cc773402b800a1ac4019800700d201ac1a0804b0e3a022c015870700660d0400b801900ee035400281690d9a18e432b86db092a1ab40f78c1d191a027c65c408b800a1c7438380d50ce601d47748e391d663a1c7738eef00521214511925e80eb035402d802900ea19c475b8e8b0f1e3bf203ac65d08e601ec41b835f23fa243c349924f1caa39fc74489231d21016e71e8e2d1c62390c239878e805700cc00380690012016c0148e2d02a600ac71a405b81aa00cc0258341000e01ac0348707000a1c7403a805b0ce23adc9608e8a80b71c1c019806900d6012c06a85b1077a11cc330807b106e0d7c06e91fd121e113c34688030c7e1cdc75d8e8f0252016a03acee91c723acc7438ee70052121403d883706be0374487925f0d263bbc3e187371dd9001e1a0800700ea022c77440c7876e16ac8f082a28117396476180d51c7200143479079106e037492c8eb31076224432b803300121ac433b811b0b2901d600383410066012c00480d5011611cc330807500de035c014807b241620e441b883b06be465c8fe8891121e0484025806f1c8e23f47318e530cc2001432b801901aa1ac406392190a162072090c03300de001432b800901aa136c0638e811d121ac433b811b8e3a1c1413c81d1046e1ee2063c04b000a195c47e80c71dba006406a80051d823b94358871d24321e5c3de871519bd031e0ea87930cc2001432b8009003203541e085b50c82493c8ff923d0e0e12ac3e6811b03a60c5406387430e61031e00b8019076e16ac35880c682371c5475f40d78cc211cc06a81631c0238a406b8839106e465c8fe844d089e137c27084db150240f471b40d79c5a0d240a98e3480eb2a0403b803300ea1984239804b01aa05ac03d883701ba47f4227854b01ae046c72840d788e61984019804b01aa01ec41b91fd089e152c06e83bd07860a9c03b807502d6035c755811b9256437a06bc66101aa11cc90584db000a16c41de92591d6a1ac438e8120814b19048ff408b8066012c06a8ec71c7a3974014867100f620dc06e808b1d1601bc75b866911fd022e0028ec71cba38f40198007068201dc08f80750cee022c13c814f2575022e00280090ce219dc0258657002e0064045823703a1022e00286b1011600a406a83b70b5601ec41c88371076210c8fe8891014a23f415f84ab1dfa1c1c063d1e10dd5001e1a08033009603541e183bd02d6486c50086ad00f620e441b91bd23fa035c215864504f20a9c0f5806f000e3b1c7518e3d1cba3a2c0d78297047a022c412860b189204b42274007885600cc02580d5140201ec41b884723fa1984227811b1c9a38bc73e808b018e04b409889fb000d046e019804b01aa01ec41b91fd0cc2113c2158847107206bc08d8e531c663a040458825025a031a08dc64301aa10fc330816302461c5c7008e29023638da06bcee91d86035c47d8e9c8d5b19c4774868f88fe3b62338c473150d19161a085951402486c019804b01aa0014358871d0c8a22ec7638ec100f6190441c919723fe1c14255861b249919161a08595000a1c7406a8b47243600cc025816b0c8a07bc6498c4b047a22047264645855e1c547748ea31dbe119c2a8456d8d6219d438e87048a1718fc39b8e608693))) (q (q (ReplayFast.packedGroup 6 0x25240124001811600cc0b59227011600cc043800500ee000422f805302de0f0c0b683bd054e012c477895112aa0092025c0d50002117c0028087011600cc22c8077245212ac0b78169016e08dc029804b02da01d402d8431091a3b7c76e80250e2e264a045c0d50b6216d4033806500c2018c2b383bd07860a9c0b58b47164e2d5c09380b31d0100062d885b5000200cc03380630ace022c0468ec31d02029c396408d800200cc1de806507860184153808d0116019c2d885b500c6159c0b580a709ae02ce73f82811c8d023603385b10b6a018c2b38b810b022e22045c001006602340024001810e00142d885b508b201dc045844100ce019403080630ace000403a866b014d01d60b78169016e08dc91484ab000a01dc06a805300b601d2045c087011601fa02dc64d00b5022e0439229000a05bc0b480b70daa012c03280610185021e004803d006501d676c8edd1d621abc72b405b807601d2029ce951d8200ec045404f9c36190400284c701aa05a422c80bd008a08dc709804d237a242c8f7404d807619348fc404b82d205bc05b86e10171001e00280070096117c385404b80a6013c06a800502d602cc04381e91d3a3b6402d804b009a489c72c40c387860ef48fa405b805a01ec41c919702d205bc2a8805b1c9d021e05980c301760ef4218804f01c60f0c15380c3010e001c002866f2565030e00380050862013c07183c3077a01b4153866f0f19014e0298a8100a600b40178e99000a013c03bc16902de04aa029c0b3000a001c32780d50d621c6c33580c30dd61bb425584c7046e09ac03b8005098e19ac38d86b100a603543828279018e0a942a88edd1cae136c5a940c781aa014c03d8551106e3ac406e841e80ef014c03b81931d3201ec41c8837232e03748ff860b2416136c3828e4d04f20a9420f8e9281870014059804f02d205bc05c86e9016d02ce0028007009e00cc00b864f0cd6006435886390e360f042da86bd01661d0c3af875b03a6486c37640b3802e193c33580190d621b02046c0170032193c358871b0cd618e435085b1077a1d82045c0d5000a05a40b780b9016e12ac11b826b1d2a193403ad1ff232a47e202dc4ab0185013e0048033000a001c32786b10e3619ac02786b1001e0044063404f8dd602cc376402b81fe03f458740298cde00444948004800f001c243800708fa3b7a003c0d500563b1c76f802f009e3adc03a8ee9000e19a4028807b0052286441b40078056013c75b8051000e001402d81e91d4501d6015804f1d6e01440038ec71dbe00bc06a800502d205bc03a800900da016c72e807b1d4620e441b826b232e037405f92fd09564bda03ac4310056001c0b6816f00ea3a8c0d98045004901d6003804f00563adc06a80511dbe00bc03d8839237a465c326805b24a2070c02180ff1ce9013e015800702d601d421880e3008639d40ac808b1daa013c549408b8056001c76f80750862038c0228ea30c9a00bc06a816900f6154441c8237232e47fc25580bc80eb00140b4816f1dd201d4751826b008a02da03ac0531dbe016c0218e750c9a014c01780d500f620e48cb860e80b73b7c326802f01aa05a40b7807b0aa220e411b919720a202fa015c007000a01d4045802b000e0014046805b01ae10c4071804302b639ba02dc00500b60024914408d811600ac00380d5000a02340708009009601b422c8ec502363ad2070c08d011600ac00280d7814a3ad402880d701aa03848c6811b9cb6288c48040e1800a02961e183bd0149035e00283c3077a3b14052d2c70ad90236003802b0862038c022804300e6022c06a800502b6399c73984c70d624c0c38e8e45009a154411b81e0811700ac003808b014a002404680e126061c5c02280430862035400280d71d3239bc72b8643009a01ec41c835f237a243c0e1868d05ee197c771811b1dc9035e38b80450086035406b816b1182465c41f890b00f6493c026804f0cbe391c73183552495035e320871701aa494406b890b0b1a1a4a06bc64124a203548de8121121e0d7c03d804d1c9a035c7224121a37a1904928852d01aa001492786930cbe1ed40908e671cf6070c176874d1cf21954916412181aa493c32f91bd0c8249442188005109a035c7548ea702371ac439b865524310386003808b014a0024022804301aa3a5476087111cd602ec729804d00f620e48cb91bd24a2035e07f81c2817705ac913408d800e0294021808b01aa023403d805102b639a2046c007014a0114021800f011600ac04c80d506be243c06b80bb00a2023205dc35f121e20e48cb843101aa00147558eb11cd21c5c3588675109a493c75d865f0caa3af439b8638811b190c06a8839237a070c47d83d106be243c41b80dd02c602ec0708e05044a0a1404640d79d323a5474986410e2e198c34640a5811600ac218800701aa00140b6816f01c6029425580d7023601ec41c8837232e037409091f31d323ac40d98901004a01b472b411b82da05bc0258051004a06cc74940d7800e022c052802b0862038c06a811b01ae01ea08dc0050956035441c835f232e243c09091f301763ac206bc16d02de012c4a38024814b48a4003408b800e001403ac02f005a07a474c402b800e0354002816902de1ac4015808b004e00bc03a8717025901d603a8004811701dc06a800502d205bc08d808b0172) (ReplayFast.packedGroup 6 0x2e2306c7590c1a1d5213fc70104fd21fe00481148ebf03043af41118222468a118c6ff05a902ae11880ab259921f61fa841888b311640948125190121ee88890b1048e3f6a439d0a506651d7e18e819703a107b6170876f0ebe07b2436c5230277176429f4135827604d4012485187ba46c2427c2a70cee4a9a143c3e921c9042e143810b1b6921362ec91c08127024c4554849a30e211e2f1816922421ac43de45e18bbe478c36887bc816317841f380b0908b4a74946818490871e2466746458e8a1912420c40d22b9065e18e8659064103be0cb80ee84830b84120483f844a10fa41ec5cb0d861fd21d7c867075d0586431885102c120ee20f83c49073109c20281a4906f05fc12741df86de10620eec1df03ba4362415c68f03490cd60698334904b1a7c3f2482187123e8240ec5d9099120662fd813f033109260bf82488fd7085c876475790ba1d5a3f4c407084d1f467a98f3f042e3d62126c859110a09323e4c5c90f911a4e946803d0d251ee63dc90b720de3d9a3dcc7b9041a086485047cd8b920f343e4c0fd02e91efe0308065054d1ef695285fd0ce619723dccf4104023d423dbc4030586109a3d2d29d007e005408a479387ca1dd437287f88f23086c10f820521ed1e3e1ed916a8f1b149c3cc875f08991d86358829688cb11947c24757926e1fd2398cf6b0fde3da2396c06302851c5e78e8f23042e3c9a388d24b25ad1c2e29585b88dfb1fbc7bb46f987b6213c8b546e9913a214a360cf2b0fde3ca235fc1d706e63d4a35ec2e10f420d62357c06302911ab603292a68d27004c05c444188221102347c7a1254918fe207916c850b049419b41f98bba0a120f8d1d703f207c4037856a850f0a1c31f467187d2183a11ec3e5047a0c72220c7030e021102334c76b025d01de37b80768cbf1b7c890465da2ee4782322c1bb063d18fe6fe88131bf5183e36e91e28c171b8413745b78ede1f922dac1b9088516561b68a6a8adb12cc89245578b4a43422a8c3b9063914e611783c4887702d421d40d38f0e4a92068c0d301a1042e6d888051b6502c608580b08a5f47c40bfc88510b101a6432885f10ce222c458806882fb05fc05a817c8a1701bc0fa44db820a042c01244d78ef60c8a251c5f123d11236358826e88bb186c95542a385460f1222dc3bf076a0c7a068c0d1004911666c3812718c11136172874288970b943af91dc88870b8c012444187ca45b48c382e50c7110fe85a83ff22b110ee2f0818484d71ebc135441f894a129c11a43a585ca0f121a4c13103110d0e3bc865a8683187c30d87b286770f148c3822f0c710a5e1f2829686730724138432ba2c6106218cc01b02910bee39e86388583126c248806723410afe07c92a4854708bc382429784de0c0c1e24287901220346fc4285821e061213fc7030c7109ae3d5863884af0fac05a82728483102c1e241f7826217bc0c641ed8c7207dc0f68358847b0efc13a423984e209d411582d283ef1e6c3d2863883df22bc44341e98df21bf431c404f890e013a0f2c66311f107861eb927083830f4411c418b8bde062a0c9c3d31d3d00e601c860e8307015c97e418187ae0482059c3e90165029e1ed80a68097019c02541638076393a0acc05f083d054e32c92ac829f194c0e9414b87c6479a097c5e3248104b6039845a8257101c8bf880282470bec12441218b9a4aa208dc5cd25a64aa2071c10d030903862e380fd07b605d206bc5f52485031e2e985110c11030e2f78127031902ee24f85c50b4502ce3b587f8814f173c0bb40a58dd2478a046c5ff0355022e2f8880307e63c140c740878f3a1b0203bc4130bfa200c37d86c080eb104c96c406987ea0ab41128419075e0cac143405b86760e9419c40538fd21fac41040438086060494a8342809f190495a87c90295012e2459278808b0114025821f041a40aa025d031040a40ba022cf1f1e42081c7934029a03240ac0ff8f20804f48940f240078f3e3c02000c00507860ef40038001009601140278e1d0cde009c153878c804f001c00080271c3e01140e08005009e387470d84750862035407181e90086384c707825700523862027c001000e009c70f804b1c1a035426d8e1f08d2110c2498cba808b000400380271c3e012c7068e1701aa388438b8481008a387426d80590cc2113413f8e1a808b001c00080271c3e38842408e170096383406a8431008a038c70a82411c35011670f8e210902385c0048e1b093609048d58e14804f012c00380010382035400283c302d20ef4263805300b60a9c0348e21009e387421880e3004e010c0228e1b139e383c70980bd0a6a08dc297404f800e00040348e211c2e07042378661009d01a6002804b077a016c38e86b1250e014c00380010382131c70b80d50b6e05b41db85b10b6a05bc32781e9237215243758e131c36387411b803b08c614bc29685330a6a3894707844b0086060c70c8427004a1dac50b405b80b614e4002405b80a6001c000804b1c1a385c06a80051c2a0a0402b80a51c3a107c43e88cb00b6388423792891c4e1c7422e405b800a1c9c33592ba80a7000400381c1000a002422c404b800e00040e080050096002422c80070002012c0368e1d00d238442a985b10b6a159c06a85ab1c3e18243018cd88097001c00080bb0381000604380d502da05bc0458001036a)) (q (ReplayFast.packedGroup 6 0x3ddc6648f4e999b1b145b44cc983fa0a6c7ae4cc7998e057c8624cc7842a07fc87c8f4902aa425a65ecf4d1eea07f47ad8f4902ae3cea436c64f0d321a743e98e37197a21b42e98cc7169d21fe00a887e998f162c2c08cc70a7e148c5ab4cc78f3e334265fc3df080e109c161870490db38dc436880b16b121b634c8cdd0fa6193c71b86990d3a32f466185850af2334c4368cda997b32f465f8cc319ba15e43cf8cda997f32fc361880b198213fc3cf8cd90a2a3c04666844522a532fe664880b198d32f671d8e43197a15dc3cf8cbe9c87174429f85ad1c83145c3044e3b96a2162c71d8e3d0d8613fc28b914a9c7711f423a8e3b0d8638f666985810ba214fc2918cda9c77021428b8f8e9b9b17446e64c958d8e325271cd21f0c1938de3e9864f1c662d7a71ac5d324e61822719c3e30ff138c62eb81849c5f17448b24e2da52645c43754e2b8f1e483c0c64e298326483c061491591ee4a9436889149c4f0f8c3074e258cde1152711c0c51e0910fe062843e986f0f4c0ba406b80d6473a38bc717186d211e1f788468d7b0e3435e4c2587da30921a4c3fd0691387e1e992849c330f0c00086bb076e09ca091c3d10245385e13c90d482370f5c08d4e158afa2a0a709c21303f643fa708c3d702ed383e7b281ff21d538361fc80c29c17004c00480b699ff163c67f4e099e921592703c76f0392196a6d6c1fb04223d5a2dfc1b30b7d07e61f381f89a57163c2c88bda848305ac120421d843a36b23c8c3cd02ed16fe0db826e8b7b16fc2de8d2a8e17195493386f28b6b170c2df85bd18790b961eb82b7023508763c882e5040e08747a942e58f223d641018f7285c70b8c172870a89b70f9c2da8321063e06cc26d4e0596522c1c0c08b349c072544156894a9c030b842068356867f186c19f4dfd8a820c6c29f43458b220d126fccb4f177a0ac45c04df386460c841f281d086770f9419d456d8ada44d26f8cd9f19f2060461a4dd390aa06026e0c3e51be536d620687ab12d536ce033854c8fa336cc6e08db5040208643e84dc19b66088410587d09b6b3d0c10690a29b6736cc6da81fd042a1f426dad0f703fe3dca6d9d0c3215608247a54d4b9a962cc26d6cdad21ce43b41108f509b5b36b47b3820b1ebd36b61068209221d361e5c182ad16d533ae0fb8ba8991733ac6454d1590be47a2221c3e702d2461c22183c499cb161c5fc4c8b96fe339468a8c8a98ff16442c48c7e9a972ca41568b2a82b3081c0ac4d2f8b2216246d64d1987f6407268ac2ab1699343e1c2836f169533ae6758b61056e2d1a67fc58917a533de1bb8ba88633004c18c4ceb855a0ac45a24ce585562d9a64bc8b7241e07da3aec3ff02ce325a3acc75d0eb1178620985e091ef176c47b424d813e1b1c1268180999f0ec44014121813e1b1c0904cbb83ae420a144c2ab051131c60b58c71033132e609790e1224132c632a86ee8513089414449018b56240406a4ca98bb616643fd49fb93f60a1264ec74d110d325e42f889d052606241418332992706f46a54c918c9e19543ee4c89a3360f1232ec1690bc61972535c3fd14d53206327918a98f719643be47cf8f9e1f2c8194c7198320f12122c01b05ce0912424c41302d20fbc4244c6188261a3c627d2210291312e5048bd498330d4c60c4c4987ea232a488c0611221310633281d30cae1fe2466c03d24552066005881885f745dc17d85b88e2f1c5c11088cc986f406c81982190e2d309e0dc8021002e05141b04c258dca1d9c3fc45e182d6178260fc3e32402194432787f8911f0ff41b382d9111d307634190c2983303b45eac73f05d52b9616c8ad987fa223a21dc3eb0875038e2ee83eb015e038a568ccdd037a34520b0c16103192aee3d3814495670f8c556c40112392a7616c888695330f8c12c4a93808e09b2543c7450fb52a0613d833294d7218c4508284949b08941e8881e84af1b8412b428585b20da41424a4187aa1fd251fc36905f910f6005843c944f02bc0c242ef9106207c177824a944b0fb46204a2386ca0caa465c365119528862ec84d0943309b435886570dd5221e1e98887116d2806209816b230e28043fe4a17869e282600d801501b1281e3cf9262940b483c0c94a0386d20cda500c6d30f7927ee44f889b90aa064a419c3d302ca225444d82931066166c0c949f7a322064a4e8c3c503760b5c4e7c3d301f622440c948c587a622dc8c888c492d70ba41ac48ef8036003405c473b8e7623ba49bc5fb24c502961f680a4925745e445b4929880a248e1cc8426923b0e3c21342598bb60962443c103110d246606c8198922f1b743fb491591fa021a483c01d001e02da47ec5df11f9240635d91ba8bc3461c2f048ff87c61fea47ec6e311f71d9c3fb40a38bbe478c3fd86d10dc6028a47cc74d05f923de3b487f69033002406c417f88162062090d14f02fe0482477c5db0f01024e150809291cb212c7d8449987f21062147c657051d0a461488498851f01040e9428b851e0e9c14548cd842a408a465c8bb11ad231608191c48edb1db43ae827e917b173c0c948bb916a106245cc76d0fc922de1e985c9020605d2457c03f022507de1fe81f69157075c87c87ef21f5224642b889905f1223e09885ef066e42940c64887a3220bf2440c00d002a01f23acc76d0c711d5e2e783db0eae029a3aac01d001e) (q (ReplayFast.packedGroup 6 0x118c7808f8a825b010c32786530d3a1f5c3e981c509fa336c096847d197a14742d487a7041e07f439887ef199207c47ae44fd8fa61f5c34e86530c9e07140218d6708fa140c23184750cda13f4975912e89fb1fbc89b84fd2261140e37e8cbc838b140c0e2806b1799140e3eb869d0ca6010c66d8007070a333472244fd80ce46e21a3d1130a66442a0e2c043009601ac32786990ca61a743eb87d3224202cc47b8c2511fa1fdc2ea81c5057a0d1c27e88170a060de429645039abe13fc21b86c72296241488d44fd89fa205c6b244fd86f206f486286c7102e37521a3c347102e34421a3c347102e342a1a3c34706f2205c6774347886e13fc28a9124838b0714679858519e9071615c81c51a9236646198215837a09320e2c1c50d8e351c6cd81bd0a06145404441c5838a10dc2c28d9a838b43342c28c928087012c035864f0ca61a743e981c5042a365c6579121016623dc61287f911fa30c46a28d9319e2363c08181bd013e1b1c82780431f9508560e2804b0c9e1a743e98215198a1fdc2ea8817198108563e987d70d3a194c327804b038a0d1c1bc84fd102e1ccc10a81bd0af230943fb85d51a051cce3e9869d0c9e012c0e2881709fa15e447b87f70baa370a2bcc7a11afd13f63e987d70d3a194c327804b038a0d1c40b837909fa23dc61287f70baa370c681852d837a085227ec2bd07ea0f243c3879f1b9604a44654347902e0d1c6ad930b1aad0d1e0598bdc842b431c29990bc838b012c035869d101a2ef2096c4fd219a08547bf404b80d61a6402581c517921e841b6812c838b1a645ad412d870a32aa025c12d0d3a1a640358d95009637142bb8e36825b1f4c3eb8d6b0e65012e3e9869d0d3214b40258cc31c7a163c66e404b80964a0c3e987d70ca60c8c087852d0c9e1a7434c806b025a21b407a82ed0c760d1c89590c7038a118c23e913125da3dda0e2c03b079e30ec92888c10f421e3c4168d7d10aa07141fa88b3056e10621a3c04b0fa61f5c3298323021e193c34e869900d604b443680f50fde35ac71b8c3b0f4235f409490970df23d24668404b8d3201ac0258d4d194215e41a386990d3a012c6b58d58868f1a6434e804b15a23562025c7d30fae1a7432986990c9e01ac096886d0096330c1a38d948ae704a446b434787aa1e1c71b87a11afa0fd409491811195012e3e987d70d3a194c34c864f00d604b443685730a8a334c6b6804b103a344c1a383671aea1e9c2c08dae868f118c23e912f068e3dd2689c7d70ca6193c3e9869d0d3201ac09687ef10d920766a082f30fde4332025c37f0992344c8958d9d08c611f42ec881d22623ddc02584d09adb334c3e987d706f21ccc66983791ad71f4c3eb864f0d3a194c34c806b025a21b433687ef2252118c23e912f25d63dd2669c7d30a5a1f5c34e86530d32193c035812d10da32cc4078e3d19b92b463eb87d30e6515ce3e987d70d3a194c34c864f00d604b443685731966334c3a887a119560d94399d12b08c611f46b545738fa61f5c34e86530d32193c035812d10da19b456887331b561d446b683671aea1e9c2b98dae9adb118c23e913125d637da399c7d30fae1a64327806b0d3a194c096886d15a20de4231847d1ad61fbc8978f750f3e1cca6b5c7d30fae1a74336913125d63dda568cad11b560de46b3d12b1a831fbc8944d13a27a44ac23a846308fa12cc89b91311eee012c7f74ad18ea244ac2b9837906ce36bc3d38d74825b448405988f7184a1fe447e87f70baa04b46d88d950b0a36aa096c12d198630ec6ac8dc51a0a36fc1bc8103037a027c82480431f8104b60968cd30b0a3372096c12d06f215e61b687a11a8104b609683f515a237ec2bc85851acd2b4686390bd0a66310c68982e51bad15e65688d6c825b04b46c285851b1104b63d3812d1c9637ec6b585791ad937ee0de8ad10b0a344a096c3b107663a84096835690db1a6434e87d310d937de7b685331eed21b66e7858f0b02162c6fd8df71b9a37d2035ce4d0fa61f5c34e864f10da01ac7218e33010a01e42c785810b1639146078c09180215742e8853e9c9b1f4c327886d00d638cc1b987a11775392e85e8463217d39167b684631edd390e7198bdc998f3d142318f4689fb1fbc7c090cf042a44aa035c06b198e21b434c86530d3a1f5c3e98cdb09f938de3cf8dc8999b11f42389123042a432228ec51d0b5207f437e45a98fde3d3a28ec7ef1f023d74231812d1f1513f627e87ef1e9e3ddc0fe81571eba3d2479e44fd80f22f62264c5b30b5214fa1a8cd130d92375a035c69d010a1f4c3eb869d0ca61a64327886d198e333472582c30cda33640fa806b002a00241ef8cd923ae0d4418f84011c6e302c26481a509fa02d492944fd8a3a3912264ccd91e92066428d85a50b5e390c26484fc9c6f068408985451c6e2e8a725c7d30fae1a7432986990c9e21b466682cf010a0a6c66c4e4589fa390e0449135042a3e3a71dd1570a66452a27ecbd909fa2f9a71bc11706fe41840ad8f7499b71a740424ccd810a333266cccd11e9a3dd40fe8f5a99a3334410a82092159334686281ff21f133366668cd1222208448624cd18436085485c4ccd9e9a3dd41078730998f21b432786530d3a1f5c6668cc7010a32f2666c86d0c9e1a64329869d0c3a1f5c3e9866d010a32fc66680790e0a1c3c3988cc98fde) (ReplayFast.packedGroup 6 0x18f6279897e8c4b42d424f80c509e63c12306c811133915462a884268b6316442be8ae883c7448400c801100c201f44b8843109261c9c0f145a98dba44822cac3ed0dbe1fe22bcc3ed1f2d153634f81e28a5b13d4884451d8dbe46ea28dc69f0105145620392208a0f0fbc0c244b787ba12da270c5df050d137e16c836b0f122b6226cd0bb215e08147a744b785c20e2c190446f88020d5a233c69f0e5d10d63c3888e834f1b240f04163881a1af203dc815101e2c12017c46702c601ec017846f0baa18a431081a7077a16c41db87fb262e200a03dc465005f265c030862f0c4201ec21a81a70dd600bc002407b8c5e18842fa86090ba61bac2e8899700f611bc31480110c66007c4d1897f1282261405c8979005e13d47ff8e3b101a027c3bd87d912d232fc4a7407b82d2175c03d448b8586464a237c43108ce125c00c801100f9119e030897088cb1754968444f8f061f9221ac50d12e110ce2f9856684b7100c90241838baa05662f9860880c3018422f818280c3117c310843100c2056412d835588e2121c23e9142854b17e42dc41bf88c611bc7be415986aa01840df858f0b262bcc0ac8adf08621c84561844505490d7e1ee87e886ab117c1aa41598bf205621aac0610a3606fe03081bf08c611c470d81a6854b3de40f2c47b1f0d06fe0308431037e38740d341bf80c210c443781a7886610d430386050b7101860308431034d06be23f8464834f069c7bc84691ef5069e23a84631f09018623e806083070064008807e82c710c400c80110a2601f42494159886210d428340dd81ea1e3a066c8d5096901ee2fa917680c310c424184712281017e2fa80c6807b00f424d405d8ce61c7c95d40598c361894377405781fe03ec6104053993e03f460d404f958227a40628a44809b1ff489085d5034d00ee2ea88fe80731f0c384878a806f122c6d9402f93461b0c4bc40278a221c8405e802f004e01ec78b4027805e144405e871d0a261c1c0c18037004e00e47838617007500e678c863d007200ee2378f128073499478582810f960372013c02f0a2202f438e80371e3218f40c185130e0e009c789861724ca3c1c0268f0a804f00bc28880bd0e3a00dc78c863d03061c1c33080271e0e013402c8f0b00721f2c344890923fa113c02e92890a963c2478d8355028d00e60178511017a060c289819f177a119c5b44027805e144405e871d006e3c6431e81830a261c1c01c80271e160a945c04027840e017c0134039805e144405e871d006e3c640c1851316d22f3c1568158806f144405e802f03061c74289870725c600ec01b835f00723fec7ec8ff50cc2081c320868d00a6242201cc63d017a0d7c030804f040e198c346890b1212465c0298ff100722392029c20700c20334005807e809f13bc7e980570cc2013a01bc03b0a264b8c28880bd005e060c38e835f0a2202f428984ef0e0e014c109864300ae198c026868d1f4e242c11f91bd006d015e32182131fb23f4c11f866109b200da029c70700a63f647d3804d0c823fd2029c7070c7a014c7e98fa5009b015c02640538c7a144c383866100a63e7c7ce820700821a3448491fd23ee01747cd40538cc218f4289870700b20134027cfbd00824a048fb805d1f7101361038281004d00ee28992e30a2202f401781830e3a1c1c02781e506be1454330803b1f3a3f2c02c863d0f961a247e1890b1212465c8fe844f0a96017494480391f6e3f3c4898faa8077198421580bd09de06bc10986430d1a242c4849197237a47f40298037047e38fc7d3805924c2113c26f84e11fea00ec928902702c500de67d8c2319fa06fc8fc804d093e17341e98037127212da28ac1e51ff63f1411f821319190d7e237847b1fe10796032854c83071c94786807b8a260212027c065054a208a017c511017a1c8438e87250e0e013c0c18fe11fa23f8c017847f1fb900be106805103ca243c1af807b005e3f720c1c511017a1c840c1848708fa3fca0c1c5110e3a144c2778b6917a22f3c58a849f03061b245ee814b177a119e15b8b4e8307173425d815391b221740c0404f8a2202f4390871d0e4a144c3839265009e054c2438b4e82a749940a98ff882b32ef4364814b17b9054e5a784671fe5013e02790011fc23fe4108821b1f923fac0a98ff32006119c3f7930b17b9013e10c821f04423f6c7df8fdf02a619847f2804f1fb9037610386630d16242406e818302b23c1c30b8f1286130c2460986c917cd0c2636386c517d503a618480e88a072dd45ad82b71791009e331802689fb0fe41e482d908321d7445842f3818a20fa151c3e90baa43920e2c4071005070e1f2916d054504b65088595151101ae3d38142809723b42ad40438d3a0214003c12d0086012c035864f0ca61a743eb87d30cda1ed40e284fd0386118c281851505e6001c7224515800e331a281c0071f150bce01d853305e638e46f441c38cda1f4c3eb863b0d3a194c035804b008604b432781c50f6a070c27e8f6d1e8a3e04387870d05e63d847bd850310e2246c2c5860c8a0706fc11b890489fb11c423e815f000e448a0e1c1c308fa057c89441c39eea3e547a68f7f0a660bcc01d860d243e070a0e2c1c509fa3dd47bf880d08c63e243d08ea1194e184479d832d1eb513f623e815f1acd07160e2847108fa1fbc8a3879f08a907163f78f810f3e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x50c3ed91b90ad501ae16f85f32396068c03586090a4605a42f986310c56005c00e91b50a1a23821d6c62b002e144c8da406b8be6005c010901f00d6065216fc95712ca012416f819d133e1e2c1bd83d50fce261c4a1895f02ce0fe4061812705b22034430886310be207c4c988a111621bfc199841904f6254216fc049133e24f41d681a30042003c08981b5002e00742e7857315061a3c630807514c20b7c484812904e227fa2b9c01700421a3c9528c6100ea03642b9880d15c115ce3c385cf0326214c44e880d0ae629b206cc017003a1bfc06c43ad8346008400b801d14a21a3c0a4807501b21bfc1d645c985b223122e2c4110e090eb64068a58817303f407f89ae809301249239121025e0fbc0b489570baa003c0108119033a06840c2898112ca250c3a285d508ca0dec07f83c901321aec318801d09de181426384a90b72147c0b3897512f6171424f85f10976409446983ad193101264ab800f0042044c2e48939127a26041e98755030e17543e4858b0aee214c42f81a307c6052c4c385f30c1202e40248a9e8173068c3188623036e06cc28685130dde09b405c841d05e2461a024c5f1216a47a44a8895f071e012246ac3c5083a09b22e4c93d0042003c08989570baa0f4c4a185f7033e18244b284ef127226042e487c910b223544aa897512f6127c4ad87450a6635ec3fb495b91ca0cc24aac9810a1a162c4b6494f8a1a18224a4c3ed14012506289860892731da42a24755801e007405b80a50ea90cc63c5895e8173003c0db81b3003a068c05c842504d90cb617891870826068c48c8331065a008417881b5036e005c0dc83c5080a100c0a189d51466049484281d713f12476203918686630cc4196802105e206d40db801703720f142098411028626944d68125210a075c4d34331836e0bc40dc8021001e2464089832d01f60f140da9055002e104c0a19043024a04a4198891d13c924ce2fc8a06923b1e7c832490986d20dbc528432d86d224641b989f885e3003c00b802102d605a448c81131212050c48e82f113aa0494741815d1cc90bc6010801702d624240a182f11d06054473642f1836a06cc49982f11cfa0cb474949339cd20cb4732491d8042005c0b589090286003c0b48919022626c452780fb123739b40ab8e6492130ef40b581b5002e00840dc89089233003c01081b903660c7c18e8771022901260da8017004206e4204923906b2461c3d38048922b05a41f79186922728b4487ca1b0e9628c2485ca1b01f626aa484c35715760d62482c903152a201c5474903901e205458048ff85b2280a476c36515c923961b28a9c91af13d4802430986122dac5ba86c316f1232e438884e918306fc7bc488f805e27ca438c013001202e2437c13106d61e241fe89028b6717448ce85b30a8121b6820855320b10cae85a82ad0655211e3d687a90c651abe357800d23ed20fe2fa81c4905b178c890812f0f8632c2411c3e90ff520762fa85d5053318dc40140519c4642d2016c02d03fe014414c91cc8cdb19b439f86328fd71fec2d285ab1006461c04347c387da289461287fd0da618ca31bc6730ffa1ac431b478b8f42035a3b6c6b10cea18ca3acc69f0fb51d4e12c88f707660ec48ee86fb0d7906562f981948e6714143d947318d66024425440118022245226dc01109b50cee008833a888700442214727802232a2386c0110eb104d600881348147004405141ed802207b213fc01104fd1bf6008876c81a3004406844418022110203bc01100ed09ae008826a810f004404341e9802207a2095c011025504f6008813c8d9b004494746bd802249ba346c0110d99198600892548c7b004483f46398022488a2ccc0110b3112f600884bc8c6f00448f04633802218e2012c011004915461ee85508c5f24041e2462987b6027c89f43b5877e0ed418e40078d5219b400386a48997132c378405780ae0e0c1bd8cb480af326c1c38ca280a7015c0294621802236d413f460d8716471a017c933005e083c10981fb21ed00be01781fd0fd516c634f87e288d711ac2428f788a9b02246d68e0e89ef08440fd82131eb111ce85190b1040a3d0a017d0e70402443a008c011005e264203dc32b1c190046008807a88630f5c121817682430f5c090425b8d8e078203dc02f132201ec306899683eb0b0c12d407b83ea104c03d433d87ba1982138c0fb05b2273c82081fb207d07d63a98969080e01ee910857d131500662398f7a802301ec0088415003101ee00884150bfe18dc0fa807b108e06aa03dc07b002107d600881e3882a2292030c4132441008e1ee83910fd1007e1da87e8803317fc0d580230032007c2fe86ff0826318448c4011867a25a403089a303c6007c0088e27017225e44a083e3080e252448081f508621bfc20383e30fd2252448081e3003e004471380b904e247b41c889850b0e2672138c62f0c42008c0088633003e074c17583c5046a1b7c1384431880e0f8c48e88bf0b6107d64a4862f0c52188400c8011003e0b2416381d1129e25540fa8235013e0f1421881d712c60b844ad81bd0e4a0222218c7251fa901863468019002201f4030854d12e10cf62188019002213bc31e89690d7a25fc27b89710d3e0cf235ece2713461a36403899c8d170ffc71446618722109a31ec63d12f1190e1b981bd05b2273a320c38b06bd) (ReplayFast.packedGroup 6 0xb244b2479582d20fac8c345c58b8a250a26dc5d112810b7e311800f002e18d400e877b09b60b7a034c40b133e252c4a887e707b21e544b2880f101226344cc87290f16250c4bd895f02ce031403490b48f2b25444a582250552108c26c8943087e25ea3aac91900911ca60ce80d88c5f203c4c645c5a16a25ea205c947120a18bc2ea840b036a003c00b81b30b8a1ff4394807d0fa117164a389050f2a18bc26b85c48c5f251c48287950c5e34240d582d3081e461a317c905128e06dc0dc8755083a18ba3aac9051a12461c3aa81aa920b108c1f6823105951d5620782cb121e1b7c485440b884a1d5448a840b0b8a241484f839b08120b2a482c40b0eaa2454212926d0355102e3aa891509ae10940d5840b0cd20e4a3aac4250eaa135c0d64755884a17143aa86ff05951d563aa890e8b8b26644838964884324142108a8888e706d40d98473042217124c3c6111c111ffe2ef87fe81e70b9c079479b8f360ba41ad48b9808622e24c2c5cb093e168a4c0c5f7034525fe162918492f3176c328864f0fed1a8e2fa85d10d4e25043514975801a00240a447bd8cd6194c93447b7900a32ca3a9c7690ea507b61c681ec878313641e0421185520842314c5cd0c5118fe0b5863e837f11c40df41af88ee06ba157c2af05e505662e881588cdb06e433647318e363202306c3df0f6d130e200860c85df130c39841dd87a20bba0d8c1b103b905f60b4817c848b05b412241ed881207b21e0c16b0f790b8e1e082e292e30f24624484386ee210a142c3fd050925a62fc88471005258e5ae881116b5256e2fc895787c6101c14c42578456095a2dfc1b5184d086e1f685be841f28e40628a788407080c0078017055227fc03e8210840706d40078017036627fc101820f043601f479f495588220f123e3ca6d0f8e2982108c1b5036611cc0fd82111ea524f61fc8a2303ed245e3a288e49227205c409898d09ae26622dfc6df0b7d243e0db81b307da1b7c13a490ba2421d523cac41d1202461a3bec1b503663efc7e881fd1fb5135e151804884e322fc1cd40d984e20364404899885bf188c00780210c6a06cc08a84d681b31054489890b01b201ac1388b01070e1df416f85f307ca1e54518477d8c46003c01086350efa044c52f8e2f01f615cc83147958b92031c487811b156d0eb61d8922084e3012403589190762488406c406b84e203640358049071a02e62f98017004201840a185690ad6169c05c832c85bf0fe41fa89ef0f2a29ba138c0d90f3e01ae06c84150b9222fc37f839700d603642f985c9018e0d8c485800f00420b7c6e6811504e20eb44ba42df8c4618d43bd831705bd03664cf880901b22662138c1b903664afa06cc415034609c42fa8841002e008406c814900e909c6138899e922713640d1490f85760ab457e86ff1491242e4e4890b1392243c40689c2921f105400b8021035a068c2fb8c6101b2104c0cc490b90122712484c2ad083113660b584d8920f204c4c94795881606d40dc813f0f29240e2ef891691a70fe41fa89d8911f0ab408d487b81ea38ba3e3c80d14dd17262e48b0110262bf22e4c809101a2be2283c3e71c61136620991868843240c578880915e90eb64a5811b0dfe380a178c5e30a0d08fe4058a8a816f101c00781b7002e06e400e80b707c624541e2800100661aec8f180be816f02dc0db8017037210842e440b7816e0eb411f84d9145628c41ee82f1145a01244058a2885e328c41ee86230c6a1ed4487877d05e1136626c83dd1462188c31a87c70efa28b448982f08f8f1a7c04044d9836a06cc44742f187ba286c1f0880714520bc4485838320c508fe05b83ad09b206d40d98947005e0f841ee86bb120e08fc040848f0d3e033c3e38afd0d8e2ada3e3c6c90d8a2aba040c00f002e02022e4c3c502d2241c019423f8c4618d40d9877d0b92234c43d823f0f8e3f0243dc6bb03661f1c43d48d38366091c12190b10f8f1fbc3e38b008b9317241238243217517267e6823f1fc902de26c83ad0842252c1f0800f003a251c2e480b711a517260da81b3048e090c2e448d3836a06cc469823f08e6080c7de48d3836a06cc302cfd11e1a07fc7df43ad836e06e41d683c48ae715cc5808a5f0e9a2b6a2b9c57314ae1d2452d44d9800218148c3433189b20cc487881ff1ed513de27b87b88c0b11bc4a38421036606d401786310c46336438d86ec8b933d042398209214117167af81ff21cd15ce3a5875115a911be007801700f90eb60078017003a05a405b8032866308440fd8f5c865b18c431585c510050bc600780210342044a138c80d132502e61d6860880d70fd41fb8a36809306dc0dc806b00921094211841d05e101264ab8271001e01ac0d08049002e02e41b1841b08420e3c03e893d065a285450585c913f90cb60da81b7037206cc13483c4817300840078113002e01f419889bd134e02e41964331801e005c03e80fb128e0cb60da81b306fe11cc82b81fb20a909c6010800f00d60684089819f009206d400b81b905be05144ab8331134a27bc4f285cf065a09c44ec838f08dd09c60da8369025209c44e6432d884a108c2b9832d13b10cc616f81a1133e261c49e85cf1c520ff419842f185e20f122b9c1b5037211ba16fc5d124f901ae16f806105be17cc0248623002e008431a91cb00d61e0c304878b0f3e)) (q (ReplayFast.packedGroup 6 0x1f3407e885711ce203429d84211589110e0b3842f085a168c434818c88431d143ac44178fce059c214842f085a172c47988cf096a1b0c546834783420d1a205c80d13290d362e9894e868f0d1c2e785cb13710d1e3f38167085e10b447a883112fa10ac21684e2867710340d9432d8be20314215842d09de139446f886921690c3e1ee921c85f705ec549811885ef2f2c4038bcc85bf2f1c60782b79012303214cc1930dd223fa13fc42d085e22a2138c6d1004909ae1b4836f1a9d086e20383e30bbe086a134c047029d08fe11f80fb01fe30e211fcc2d01fa3552007c00f0ea5086e00782988423003c4ab420f801e256a101c00f12d107b6007876c83d3003c42341b9801e18da0dbc00f0f8506d6007882c8367003c40e41a9801e1882008c00f0021053600782fa827b003c3934135801e1972096c00f0e1904ae00781348147003c0514123801e07b206fc00f04fd036600786fc81a3003c0684077801e01da05fc00f04d5021e00780868173003c0f440b7801e04aa041c00f0279020600786cc80d7003c35e4069801e1a32027c00f0cc10126007863c8067003c2cc4031801e12f2012c00f0c6500860078024803b06f4091400f8042003c489801d132500a642481aa804324144b2401d88de01a4007821b016e251c0da81b304d2259400e83850f7211cc01084d70d3e26342c7896c804306dc1ce839b07d2141200ec069016e251c4b282b71295003e0348795001d005e82390530402416a007c021003a080c4a3800f002e105c03e8210803b2594018802900660124318800f036e005c00e8411088500ce37f823e806300844a3896505622542014c021128e01a43158623001e06dc00b8635037206cc00e842103521bfc1cd839d081a110c06c8a39055628748b0803106750086010803304e200cc010806b0b7e1e7c027823f00520e4c18b87da809f1e7c2df80b88067013c01085f90f3e0cb42df8069036a251c0d9802f001e005c34f8033010611ca027c069036a251c0d9802f004201ac210877b1b9a0b7a019c947070a0dcc5304021804201ac027839d061e0e6c4a38069036a005c0d985c500664a34134404f80420d8c05f804f00920e3404089e515d62af45338a83079e17c41fe841922c647a2040c021017e013c02484dd00d60e341b180f5010218c4469810f01be0f3c20c88b110be38342bb89e081bf15dc56d4081928e01a40da81b314f2276c53085f107fa04c4839908303fe0582027c017128e01a40da800f0366013c03e87b8809f08fc014c0bf00d6251c03481b5002e06cc00e869f1096191c37f80df0052013c040880f041d020652480c5159100863158017234202fc035894700d206d40d9802f0a6e02042058021047e16fc34f812d05ed00864a38069036a005c01081b3068e1e2c0a687c706da2a0c2a9907303fa420a1a3c9470d3e0e1417bca7314f21114541408180d206d44a381b3005e01ac3158623069a01a405f806b128e11cc98390890c56005c8d0853705ee154c03481b5128e06cc01784730102123c34f85f5065a18243e985d1068e2b3217bc94700d211cc0da81b3005e003c00b851b047d02fe035894700d206d40d982f7005e102c05f823f0826488434f84d8825b04b44a34537928e01a40da81b3216643a40fe910c89b3251c034800f002e020c23983850b9102fe17b806b081613642fb8049033a1ca43aa83e5018e02fa26cc94700d2003c00b878b00fa1f1c1b98472881701a40da8947036600bc3158623069b108435182df801e008416f811885ef01ac007802109b20c3c8e9406b802e008403582f70b7e0d341d88c4e869b16fc00b802109b2050a05fc94700d2003c00e80bf08161df217bc06b128e01a43158623036a06cc21082f7005e0d343bd86a30ae6242c85d434d928e01a40da81b3005e1dec19142f787360d3406b406b928e01a40da81b300d611bc3dc406b928e01a40da800f002e06cc17b904720a607fc0fe8f2f20ae245482f87c500d61f5c28d853680d718ac311842103521a9c54785f50a2601ac2eb860885ef0bdc48749158fb21dea487c1b300d2054483942f780d20bdc0a8815d21111dee31586230c6a1dea485c94700d206d487881fd22250bde03482f7120d1dee21086a30ef5241e0a8815b1e6514de0dc81b3047e01242fa8ccf06490bde0dc81b30102241c3a282f70a6e1f142a28a5715b629f456a832507ce203c318880d0d3e2bba483c0690c56188c31a890b08421a8c3bd8906921701a43ec890782a2424a2dfc40d0b7d24160348795836e06cc05b83df04de1aec000891c825b0db4096880f14dd1bb60eb81252021191e4ed89ef101e27a2318c4d701b116fe45f87a10d1e16fa317c3c9127914be04f852f0301172670a8a88881728744da809f14e901a603486ff0816267c2e4880b13251726034840b0c62188c0da800f002e06cc4c685c9084a108c48e82c300fa1bb43238005142a27cc3628a128b9301a4208840b001e06dc00b801d03520124221862e80d301a4318862b0e0908fe4c685c9101e08fa2e4ca95102e2bf22e2c40d230d06a62e48a8b152a2014547406980d2102c16485c5081a1e540d4862f81b225920d4c4210d1e06a22e2c40b120a1714317899e8b8b0aa42058905128e1ca44cf895111a60f3c1c284191162217c2e2490580d2) (ReplayFast.packedGroup 6 0x23ec01242e985d2358a29dc9dd13e227ac8dd871f15650d1e1968817101e0d1a25ed22108220ec4030879f012a0cb42e1843d0c1e1b2c45b86030b0a215c25e88e70d3e2a1c29d46cb865a29544eb8a3514a613cc20b443d850e02cc1f4876b0b4e1b5c36587eb010e0ee43a186fb00d50d1e3668347087a0cb4368857d15d91b46196800f0afa2b8a21ec63306590d1e196922100c20ec4208843d04b22b4c4f18a430c1e2ae41a38aaa887b10f457f46cd8b120cb2330c0592575197629d88e910ba22da1b5c2d906d63272025c0950b9e1f9c0b2842f085610b4025453b812a10a421781030a7516ee04c80f505e1025604a85bb131d13b68d684ec810717ec04181988c4708bc11688e08b7716ec2c485910afa26fc4e389c10a4614544db8623101e272a311c5db0ed214fa2ddc5bb0c46198432e46bda24219d40da46a3957e15c455c46a18afa2afa0dac3ef0146020435881b48d1b080c20886750e09198604a86610af6212431b81aa8cc3178c10780950051161e548858714fd197656e85870ae2197458146238b76188c923857d0cbb2bb42e4843d102e2bfa311c5bb0b2215f4581862315cd191e2c4859115ad18de2c4857d0a2a2b3a2ddc6370b2215f432389ed13ce14543cf85ba8c8f066c2c88647101e2a42323c19b0afa104c910880f150918f62099221157d18de0c38807012a06ac4cd857d0a2a262231ad0b5147515ee2bd8ae70b0e2b3a2bdc57b0ae22b5a319c9890ae2260a318c9e70ae2278a315ca850ae229fa314c5230bba1ddc08785468c471774107851b0c43448409786cb0df600ca2e4caed0a2a2a5a21ec79f012a2bdc215842d0dfe4a945658a4b087a27c42f480c509da46b40c74137885610b42f484e2820b14a409b810525f117162fc821a8b7f1bec040434789e60d1a2ddc80f254a277228dc51b102e205457d4599812a06aa108c5db042114de2fe821a8a372a444088a8c89cb13ec53d432d812a263a0fac1d700b5025604a8967034207d4196819f09ca279c2c089de89cb00c44d081f509ca262227fc2c30c81139641f87870bde1f9c0b3842f085610b4093855b11d622a42e7893e89171d24314434787fe105a0fac09512ce07d445f819f068e0cb4245896f09e225f2245c9950dfe25144b083fd09fd07d60fa832d1536164c28a8ab483eb17cc19685d3018e18242cc81f50916146c2e984290856052c25f8ed90b71122e19685990a460cb40188515134213944028ad683eb14dc1968085065a17cc06385d30c12166421481f5094a12fc260814b107e14543d6870523b6122c2dd909b13421b144a645bb885216ec38486a902aa3df22ddc42909a305547bf41f5865a07d4750883e83eb0cb493285f3018e174c2b4867921ba46d40fa85150f5202dc272929315ae164c55141f5865a16642e981a10852134470581f50be614542dc8705000a187438486a11dbd166655285930a2a2bea29bc55d107d0d1e04a83470a37268428a880513350256196896f0b260252255c1710345094e0b8846e812b094c04a832d12de25dc06385f30b022622129c995065a25bc4cd897d09f21e2c4b084ab128a10bc215842d0826018443b89890f0e17b409484e304a6156a255c32d12de25f427c842b085a17c48f480cd8972219204ac0cd132a146c196853712de12ac04a81588957162c4c14095882617d437f88bf210206740b584ab0ba2148c2dc90c10016006c04a85410ba21c84392871d022649d46fe9161005e009c4d4809f13e914de37f832d0a6d15ce37d84548a6f25bc21e894512fa254c27884168a370cb44c4858112dd12f625e89de89ff25f420b895289cb162c2c68aa6887b0fdc1fc89d285df175c0b485f3025e448436586fb00d6013c39c82ef095210f417840cd819a175c38384ab065a17d472044bd947a105c55040cd819a11be0c38d0c819b12f42378945082617d44018813101a26844cd85d50f420a1c4b0895907ea1734214842d0326137442c870f019913761e6837b25a6064a20bc0c5082d12e641884e288df0cb427f84f51541110e1de83b70365102e20881b2865b0cb42058443065a1434277846f12ee12e440689a0897310a42ea8949033a253449f809f0d8e173425c88d910ba1e4226bc78708e704a44b8432d865a11cc26b846513e206744e544d788e611bc20a832d02e213744f885d509ad137623985f7134213662ea860889af260430444bd928a067449f4473865a251420985f708de11cc96a898288e720242bb899b24422622237c967033e110e1968944868f00c44b3432d868e10ac216846509de14344bb897d0be20cb44a9841103660fbc1f684e3127e25346e988da88430fbc0d94417885610b42f891af031d102e2898994868f1084289850d09de26842058aa9156217c4406834714ed102e21085130a1a13bc4d0840b0be225f2205c40b082d10864d084210886174496844438fce059c217842d08e6110c56789c10b8e038442988f30be22afa221c7e702ce10bc21685ef024e15dc4df85cf0b0623cc2218ad710a60ff43c5846e88e7175c96844218be618242eb85bb0b4e05644d0842108e617c455c858d158d11ce3f38167085e10b447985a310a621a48f488bf08df26cc0708a64884317cc4d087e7085210bc28a92210f3e0fcc2b4811f088617c453d89bb1572))) (q (q (ReplayFast.packedGroup 6 0xff441f8787080e0f741e283b705ae218c1b98125231109fe08180311812173c203878b17660cf45cf864316ad088e081878b176609e45ab908103ae0dcc1118425020620fc3c58bb3033e2cec19381252109088e1a58b5706ce301415981030f162ecc0eb840707be09e484083fb107e0cf4196827f1d56414c1118c8886cf101c081834b0f162ecc1fd80311812173c41f87870592067c19e8b3b13f62e7a1a5c21316e10cb6081803118120f6c2e781650fce101c3c58bb3067a12e2109c21308590cae0d08b1c850f067c59d427f81ea03ec07e8b9f17f20e443b89009084d084e0cf81039806084c604827f163a040c1438bc5102a205c6038c05001e10f4174859517f22e7c48b8bb2850f084c604810318060cac6038811180a0a1c28e432b9806084c6048a9906550bfe06290b5235a235a081c27f163a084c6048c0316e20f5c0818bc5102a205c6038c05001e10f41748bf9173e2ecc45b83f506ca21544598419055a0cb2081cc0304fe2c741098c090206301c4088c051c4e2f8c5f781e10d7646ec143c5db19c9040e1098c0904fe2c746018103180a2fbc5ab825b05722f8c2ef828705fe2e7a081c21318120f8c12c8bf904fe2c741eb8e27087a0ba45f18b9f17662d5c0c0810305b206f41b3889084ff084c6048c0307de09fc5b8865f180a20446038259065716245fc427f842630244248b3b180609fc5e283f9102a205c1e58c07180a19a41748b9f17660d9437f8bef06562e2213fcc0304fe0d12196c6ff171109fe1098c0917de212459d9121025e19543ad842b180a0abc06f8b888427300c2e0880f100e202c5e28c07180a101c2158b1d04fe2dc41ef82c9065a2d5c55681a5084e1fbc5d986ff254a0d8c1c887d50fae0d2c5c48b9f03ae0b6487891050426273a13fcc03101e2f144038c07101630142158b1d07b605942e087e704fe2f8c217868f0dfe01dc5d98b890db20fec11284b509732e7c16c829310a6064a25ac6ff17121a3c8408bb300ee0e443b78b5706e622aa217cc03101e2f144038c071016301421581a4885b2cec5f782ab16ad10ae5f783e103362cec5ab86ff1712036c06282ab16e20b245568bb3028e4204376442994d647a2155c225055610fa0a4c3ed0546432c12c8b9f0e8a2fe41bd888681db03b40378148882f0e4442843a9875222c21dbc78b23d22eca1d4c85f216a2fba1d1c8b717f10bfe1f183d3153246ec3fd8bf90d762d5c3a28103116e06f442c8857110a226417f824a868f0b24556432d85920f7c3f4836302e20e3c1c881a516ae1bfc8408bb3173e4a9403b8b8905b21f5c36d81d7139e43bc109910284ff1b240f08bee8373203437f8c04819b19e40664153837207b42b240338bf200ca04ac5f90a46176c3fb87fd0ee600ce1d883b72516080a008c27f068e00cc04a85fd04220044323832c812b0e8c0198407065a20441a38095002227ac37d86f702a6080c2bd43a38066101c1968811012a0ea410186f70e022b141d18a4687530cb44088347006600442c18ae30df61bdc0a9857a868f0d1c19643a3865a17a4215842d09d9025619685910129054e1f1813c812b0cb4301861d0c3600cc00880950b8610a421683a307c604f456b83a91c661aec37286e3145e054c55a43a9812a0cb42e18745009e197452e43a3865a180c3008011012a170c0b2842f085610b458183a30fce12e447a43a3959600441968807158d0d1e13f8807134109fe008899a826f1a6c3974033826e0044196851b152229ec4038a97012a1bec37b827f0bb600cc0bb857912061aec50f81e114ed09fe008832d026e161a0bbc5db00661fda09bc32d002220544cd404b8ee212da008c3470096004428a9221026e0fcc208827f1476105c53d4011868e012c196880b0022268454c86328023166404a832d0b8610a42168177152e09fc31585db11ee00444a486bb14ee287c0a9c153096909fe272832c82ef26841968a990c6d04de28a806113b9012e1a3832d0096179c2f585e90c7a277428a89e68097012c0bb834704fe0e8c09b83a90fce0d1c2a585150b92003c25e8a7e826f0d1c0bb827f07461f9c19684cb131204dc4ee89f1153218c209bc32d03ee180c4328831026d132e1968a7b15962a6435143a3812a0cb42e18165085e10b42d188690746145491089dd14f6104431a43a3812a059419685c3085a10bc2d18869131207dc4a2427f80c24a943ce80cd074602540b2832d0b8609fc46d8603026e1a821d1c42908563b6a066d1a123b601b403a404b82ee0d1c04a832d0b860594217842b085a2a3428a8ae30bce03343c381290096156c57f88eb153221544548ad307461f22066c32d068e2a3428a8ae30bce05dc215842d254a27ac0fb8ac50c0603320bbc347012a0cb42e18165085e10b429d87e70fda0f6c4b087a110821a3c45f92450b5e179447985a304fe214c43488db02ee02642c28571151a27ac56290b5026e13cc52384ef1562183426585568ae31e8420686ff0df61bdc2b84585865a0e3c2be8a848ae316142b880248b0b1a643f145718f36142c4b5453b865a14ec5318a710a2a2a64534857114c914ee215842d0f42210434792450bca14ec2c28aff15961bfc52584eda16a03142764585917e0cb41748ae3151a2a642b88ad285d31e8442085ad05d2491437d86f700d6) (ReplayFast.packedGroup 6 0x28fa368c48708f63dea367c6fb0dee00922b2c12d0ac91a9e35386cd8d9a2f244088bca8d9b205440b8c108d4f1a8405286a717922efc030923516622dfc365c2ff17811a9e052881717ce17e403092350f3e2cfc5c68bf309f6022e24f80c501151a8635086a39792202c5e646a1902e203c609464d8c9a205440b880f1bfd19962ff865d80c206aa326c64d1022202c6dd464d9b6e201c6dc46478dca11020a0c5950dee1bec02740ad828204e4056463d8ede1a643f2463787ea0fdc5be434383921a6c1a1463583920d0a319c779027515963cf87db0d3e1592318c7b106b9159629185f90f3e24cc8b985648bcf48442f3462b8b1231ba2f3c5e717fd16be5ea851c8a03080493d40ad8b5e02b4010402b80562c6c07d8b9c89f7140427d84f317cd14065f9850117bd18662f585e9166d1476115895486f30de428e8b4886f30de41b68b928b8f0e1c67b426b8b8e09ac30c8d768b8f09ac2e3461f828204e401045c7870e0dec6a140cb8196171a30cc3831a7d184e20986cf0db6080a307c2eb0c4e4a9a300c5a70c25179e60a87511749177e4048b428b9316242c88bfe84d70ddc13545c785c20d822e1c6e70daa00922d7c5af0041053e0a78496862f1f6c18b87e2803345440d7801922811706332853e8b770e4c3ef45af8c724b32016c64d0059168e00d852911c11666005811905e112e605484b88b0f16442c48de48b0b08ac162826c8af72c844088b2286eb0dd468c457183ae0cca2abc557182a204460945579016201c608453b8a76321c4088c848a77202c4038c828a3b0d945a5451b802a002408c44ed8f0e10a2272c3ed04b103b607682a6899701ac47d44bd984a021a25cc0af004112d6612842d2549119e097875b0ece037a217cc25144a037a216c79701bd10ae45c8086882f21c4913403d807a48aa1dbc3b7082d06c612a825d078903a6208822b087602d41f5816901d209d430f83a5008e074a074c16907d602d421d83c501d209d2008c0110361105e0088618876f004441343a98a264b421d1c5f1050d0d1e1ef834686e30fec1b482d920390d9e2e3875114810cd616487e88657144c233428787fa049413fc0fd1c5509ee2e9850d25a1095e24886790581088e162825684270b6468c41b98586105a0bbc3a50e650526164833c8207483c70f40a18e56448202ec1030142301c1118c050dfe2e240dc82a904fe2f1440483f704f630245b883cb00ba084c58e405d84fe2f1413d8b710796028460388091812040c1118c050dfe2e241fb81b9055217d40a483b107d2200c5cf805d0df61bdc1be8177083224ac5fc427f8206088c60286ff171206e415482c917de2dc41798286844702846038103100a204c6048031178906e608181b916e209ec5e281a104462c7213dc0a1180e040c40488131812427c602422384f2028460381030bea20fc01886731812067c2e78805167630145f780db216a03144308855032603845cf8bf90c82136c1a08b5721020214353804483730284603810303722c740d08bc510120fdc1e582ad1812084e42483ef16760cec5d9837104f506e60508c0707ae084c5e2880910260fdc1568c09180a05241f48b9f0df61bdc1be811b08322f8c45986dd10aa05dc1d14149820602846038809181217544098c050c1e1ff45f186bb0a5d0286081878b1766088c5e283f5029206e45c4827f05520cac19a8c09079e2d5c5f7836d083222c442f90b501410cae13f81b904460b2a13fc1490206028408181b917120cac5b88223178a0cd46048bef0fce1e2c5d9827f173e0d9416c83c907ea059c85a885f11621064092834b90c2218c40f88a115010cd60dc8b89020605242eb89490af2029459d8c0517c62fbc17fc5f105fd06e60a48223178a040c0dc841108423022195c223178a040c3c58bb304fe2e7c1b282d9079205241fa82ad083222cc4418897065630243f38a4d02ce0282195c3c9025e44843a286bb05fa16ec8f8427f8292088c5e28669181206e45c4827f05622d5a13fc14902061e2c5d98223178a19a4604819d167604940a381b917122d5c8408cba8293088c5e2827f066a2e240a4832b173d0cd608181b908223024196c3ed036509ee1d484188293088c5e281030f162ecc1b282d904fe2c741e6816507ea052407d8c090f1e1f9c2e7885309ba2274149827b066a068a195c27f04462f1408182a318122034602832d00ee0caa196c6990db6381a13fc223178a2c74081878b17660fd42fa8b7104fe0aa41968b9f06ca046c5f180c7180a0b4440684110e02302440188fd010d0cb65b8827f04462f1408182a3181206e4165432b8446068a13fcb1d02061e2c5d98223178a0fd42fa827f173e0d941958b890372104437f87011812200c6028087057623f408d8be28657088c5e281030f162ecc1b282d9079a05941fa82ad044a106445888b3052621543f3859b116e30dc6048bf901ea24e213fcb1d0446068c1118bc502060a8c60481b917120ab44068c050f162ecc1fa841300ee112c37d869906de046c5f1851100d21cba111c1030656040c0188c09107e1e1c203878b1766173c1118b8904fe2dc4161819f067a2cec5cf812507fa0a6213fc22317122fbc08186ff180a00c460485cf0f162ecc362827f052a2d5c0cf80d5167617c41968643173d0cb6081878b1766)) (q (ReplayFast.packedGroup 6 0x14542f5813517ce20445f441358bd617fc09a85c90052018408545db8bb64a4c04a45c98a2a17ac09a85fb0b92155a2f5c6ff00b117a628f88f28b4f0f2c1e48b628a4f0ddc1e882d901fe23e212dc5271ac504d60be80590bfe17e420892350dfe200c38087030b4e042c09a825a8b4f016437f85ff246a155c2c8c20f0349096e12d859119062054632425b902e20446d38cf904b630d22c8c5eb117e1644429885f23d235d440a8d8a8b23164440a8c470302345a2c8c5911be1015e02b837f0f09085615c821483c304941fe81e085130b5c8c441a787f6075c14440598bd201642fc82110a2a069c2d345e980b2145439581a780b2069c2fc840710061eb445f851517d22eb4408880717ce2fac37b8285042204d45cc8be106d62c5a0d3c0590bf214540be81a70b9308442e441a78c0618a42f482630336069c312462997ee201c5fa4625964a201c59141a78b2230540d38bf48c072ddc4038b788527060404f883684a30f6436487e70302027c42988590eae0a4c44282508bd317ac31245bd86e607d2107c5e3041d16d63d3838f0b61169e2c485911a690ce636d83388b1f2c840c08b748b0f2c640c08b6c8af3249c58640978c72025a2b2c7e71309085e10b86a888030f4c36a430f88020c3a085c64d021513f60be805c889b0d9427e413587de04d21d6c815102e3772142c6f7050901663018058850b0fa40da804f0b4e1fe436b806b03d211320f0c0fb1c5506d61f4804f0ff5016602c81b5102a203c40b81e11a7a34ec37d86f70aca162469b41e1836a205c02c8727117e078491083b104b216f414285eb075a1bec21e80810b12347c61485e91a350eb62c48d32850b48841d882590b12314a0f0c1b5102e205402c8d2d1a7234c42c48d350bb6025431085790d7630ac0f08ce6836b01640da8d270dca202c69186fb0dee15942c48d20836b16242c88d211a4a040e1d6825880b31c9c02c8103102e203c2fc8b43036a1e7c14286fb0dee15942c48ddb0116379a142c79f0bf2377c0458dec836b22fc40788151bc236346f785eb036a47a2081c817102a17e445f81030bd60a143cf9221076209642c386fb087a02042da85890b1e360c6b08c3f0bd328148f4458fa16a022c4308c3d113635722c3d221076209643cf85f90b12375c0458de2850b040c14285230bb602548f685870dee1b5c01986cf0c4e04f22c3c5eb117e17e46ee8d8b1ade10a43c3808b1bd50a1608185890b0e376485a81b5818a219441885e88207040c3cf9221076209642c785890c5631f434f87db0ece1d0a081cc8318f231fc2ed8621012a15e460b86bb0a5e314202cc10300b21c9c2fc879f166206d40458da1101636742c486fb0dee15946cc41b58b1236a46d1880b1b4a050637d86f70ac9040e02c87270dd21bb43a985911a5e369c2ee85eb117e040c8f48863114217e40458787050a1b74087927c820735e44038d7680b301640819221076209640a085891b3105063cf85f9011648841d882590b12368a081c1030b22367a081c5f900b2040c0b485e3025e448432a8141036a18a437b86cf0c42168c39c84a901221662314c5911b6d06d640882ff1b4d05063148d2e820722fc2f585911a5e35dc61a91ed23d2040c6a740598e4e1d548e8812f22421d9c3ad81b50d9e050402c47558b22319a3a9c72723a108b6116822f09511d0e3ad86ce8e77205440b8d388d4f1a9c69247278e4e018417b4729909206b2393c84911491a9e4088d228c8f0fa43ba87f889f71a0c70b44f39b3a20446cf4029805206b226acbdf0d922db21a1cbbf09e62f020e5c78d0ede00920bec17d0dfe22fc0a085ff09aa14540e5814102fa0b0c201822b0e4e191c2ab41cb828205f428a82c307be100c4914139800204e470c41c78dbe03144038bf682fb13ec2ff8343038e148c2fc81a502fa07e20e3c141038e1a9c16483df03961fa21a1c141038e1ca427d873b0c260d0c185473b8282071c16483df080a109c39483911a551cce5dc880717751cae5c7880717211ca645f8141038e145416483df12511b7e5c780c517e913ee0a085150b9110763e08b5c84c72d044038b42838f071c0f8c8bf03e1071e2ff84d502821a9c0e388bf04c507f636f8088838f1a9c2ff84d5028210742128729014a071c28c84fb12c607f42e4897904cd1ca6353855684ab09540e4922e891b1234382430b8dee1c320e5c8bf0731071e1ef826104aa0c2c8dd87f9078a072c0e3873a8617098412a830b188117a62f490048dbf384c36f430b86161fe2393c3df052e109a131c3df080e109c1318399045e1d82386c40704051b7e875820122391236117848c8a8305ec6e0426381f2481a09cc6bb04c501fe2918541027201fa2a0c03f0a8104e60318067203d03ce25c817b027203ca353c5150281006e00d800d1412020a10bc7a300861a920fec0890d4e085c0fe90fe8d4f44cc10090f486170c2c1e242778c3609da332c92d0ad50d3e1a78bd50fc1113e0b6887484e7480c22742079e2e081c785426d84e6195c1364097804212e404b41418d4e199445f82f70dbe165432f80950e8a05043868bcb16262ea45e1836b17291c3640a8bff17722c8c4728ba485ef0bdc37ec815101e3052376cda1100e367a374cc67100e31a2372cd27100e349236ecd4f100e354236ac2d901f6) (q (ReplayFast.packedGroup 6 0x10c70340ed82220bb409b80ed033608c2076c5ff035a01641768137072217f40e291e50e02021c02180ed0fc9044631482ed026e103c02c833d09c21bfc35041058dba0d540df81e481db1dbc06f40d18466048a02cc2ed026e1bfc06880590a960bb409b810507ba103c0b592a5052a03b2082c5ff0502042a068c0d103361b32068c0d1114903be0b580ee81a301642a582ed026e103c0b583dd01a24a9415080ed8e0605da068c3dd05da04dc20784270c8201642a592a500ea0344381834112ea18fc92481d1064a03048f6855681a30efc17080ec80b30164041c2ed0dfe04da02cc62b0aae14dc17681370bfe017402c8083035902ae29181108107103c08280b101a202ac04141378afa017409b8338839342d490780e0826f072410d813700b2389c0be8515083a0d0c4038b7705562fd21a1cbf705562de210dc0590bf2086c28a85568673072428a81c900d20ce403480591c4e098a19cc53b0b8a0162187c0c517ed072e3c6879f0df61bdc0e580250d321f6a175d0b510c2215421882f2851b03145f94035818a00d209bc13716f508d67138628826f04dc0fe81c883c705740ab8e2a839301a40464137826e07243148e270e5507265c68811171d04de09b873b0d4d04de31486710dca20542b540698c5204dc2fe821b039201a45c6880b17210726034813716f605fc0e4872a826f01a40f18b7e819b1d0417540698bfa01a40f1827d172a2e94314821b100e2e9a034c0cd00d207f4047c17d068901a631485fd043607f42ab92a50ce617f40cd81fd07ba104c0b585ff0dee023c14687a903d201a411a8839026e0ce467f4235a54a0f740fe86f7051a42043c385fd0436066c212823505ae1074312860302ca08941eb830f100e0e245dd83fb03ae3abc123430f844a30545dc87e707f6229c0d3408f82d60c3c320808f0e4a0f2a19cc5d9109a148c3bc841f24ea151a09bc50f026d0a36339841302d6142a11ac5fd082605ac1e2883b01261ae44268075046a002c3af41fd8a2a17ea0e4c3910c7a01da066c0cd0d9a05fc17b40cd83c6033414686a0819b1a3c5d48061254a0334347908100ee1dbc34c85ff035a01743da859b03fa072436d8541067107f631d870719162f045a681d721e243a48768447088a1a24486893b10361fbc87786d90cae1c741a181fc8b3701dc34c871f1c0e0b2a2b5c80f1a790a361f484130ed602cc3fc85e10cc105fe21e828c8197104c0bf87b1027e032a0f1c56b1092078a2b5c27d0df912f64078d7085030fa42f0862884fb01842fd418982ce04941a58189050209f48ad4481a10242121e8cc91231501ee1fc807a87974a943d787ab00d2033a1bac3ff2095087e3d087dd0dee1bec096420787a2173412483ab139d08161038205043e3f5a110d2bb0c36462a106c20d202d082e16c81d703ee04c4439420986ea082410582211eb5082688182091f210ede1db86d10dd10ede23a848109063df21bad1391eea083487c414580e205121b0c64b08ba1e0a18cc655246e1bca17cc90720820554797429f8ce60092149c00902250a3603583e901ca1bec18c428587ae0a4a123c81f113e0dd211dc7870bd508a629182a483bb47a421488610f76225c200417387ea0f2c20c88b302ca03ec16c889710aa05d40b982f905fa166c123823b03b9076e3b180de8147104447e870301460ecc06f875b23b907661e2829f06c106d6458859f1a29064624f874281cb1bec142406b8dee06d492287af00d500d615984f5093e1b0c2e587e702ce17c41ff88d7051a236c46f83a1044e08a44688931115221a441a852d215220f40c8828b006a192439a80e503b2076c1db442f89ea42a20f6c56b0c0207b43fe4333818a235a17ac411085e16944018701097903de29185da80230f6c3f382d901ee1d1c17a874f103e0ccc1148010827b0fb404a86d302791d5615d811a8ea717b43bf47438bda47aa0d9c3e903651ce6222908c84a308941284727875e42d2382c5d10a850db61fb82b106da1062310c0bf01ad0bbe31082ee8493027c12481808ddb1734363809f030223c429646e9a29211f47c646dd86aa230236ac5d51292068a32fc6530649178e0b483eb0a390916890865f0bc61bdc1f78169081a06d437f82448c8f0dbc15888bb0b790c6695283190f65130e2de845b9146069a148c129024e317a0dac6f7036909061c587a1155a0a4435c84c280d71eac05f806b0c8d013e1f4824107164a9435c87af017e013c323865708b511262238449076d1b3e1e583f712111a5602e85398aee2ff225ad2a50ce617f41f1840502d61a3c05984bd096a4aec11785391c66285c63841f590c622840fa46778bfe00a218cc6f70dfe4a94209816b0e6e1cfc2ca8319078919361ed86c9044a0a4a31ccba7100e2e9219ac3df066918ae02c805c836b1bec0da462980b217ee2be805c8b330b641ac42458df6091409e806b2392023c2cc8234871b04a40938c5a826b0b8420687a1071a1bfc09a45eb82520a622e4c7710fc915c615a8c1281db104c07680748a1705dc18cc093046a0c6403a44c381f21c1433b84c289e70e2c21c43ad8252049c597435186a237d21acc3fb06b102ce1f2876b0166309436987ea86b7113c08c435986e615c209ac7e306b60d6434a850a80b3172409a8059246a1bfc1d684f28b93) (ReplayFast.packedGroup 6 0x1aec1d780d50cae0f74088448182ba3fb21bfc3cb06fe0eba22dc45b02be0574796445b9e6a056c82143099906321c3618c7884c70c240a5842b07821b1c21641c18a221cba029c0531235007621883cb003a0ae40e083791532107c107820b8aee01720e0c19b083a137c131401d879610c40cd841d080e0e942f881c1003a10c41e58369075e145402e819b083a1bfc10582a088a307fc1d741c186f210a426f81858f0e04ee903805c803b10b41f0819b083a10c41e5845b083e17741b483d50fda1f9c1fe880506f20e9428a85f100ba120444a892f027603d40c2809923d210a40b188610f0e07142d6801d09321144362843b078100761e585cb0fe210ac21d83c10382007224cc5dd01ea29043a28546827710b440283790a2a01742408895033610742f8845b083e0da41ea82d902ce0bf43a291e90852153c43487870aca071421585ad027512060cd841d0be2345222dc36907aa1f9c16c80ff0ea20bf444a857700ba116c21688050a2a0de222dc1250eba116637f82a088a310b415c86c30855111e1ef82c90c15110645f805c887b17c40c6427f8bde049c13f405980b21162218c059176910b602c8c0a885701645f2441f80b22fea20ec05916790f2e02c8ba0878301645b943bf80b22c7a1d7c05916b10e9602c8bf086f30164606437180b22f5a1b2c78706650d2635983c0868b0d141a48201212a154c896435587b60f54587434b858211442484349a1e6154c84242f785ee353a1a2c691217d0d0e4068cb4825704ac8be42cd845628648c242318ace4bbc2b441f38be208c2085c64f25bd00d634e83390d3e00d495287d311ba4c2c0cf810b0d3e1e2c34e8339006a4a943eb819f05a61f4c46e930b0d2e07cc16682b30686439c88981d717761fbc88843439a1e0dcc5d442cd8d3e1a7419c8035254a067c3e988dd26162d6c5af880d1699042e5c88343171900d6085878b0d2e1a7419c81f304f61a7c01a41cf879e0ac41c28498831f0f3496987cc806b0ce43c582cd031e00d45ad8b5305fe2c9a01ac78b006a2d0c59f8b2f03ae20340e78b30806b1e2c0c780db006a075c0e782d3056640ac13e80c5178220345f9403592ba2eec5db8035175d0b3619c8b4717222e341668343901a2dfa166c33917222e0c5c686c316561e2c5be883f0a2a4b7c3eb805d02620c9c1b9909685670acc1588bc8839f1e2c41f85150fae0d1402e418f81b62d445d68be717be2cd40eb82b3018a40ac14582d3111a1454433834900b9042e3c586970d3a0ce40f9827b0d3e0a8c0db803108ca0d0c16680bd039e123c645810b0b4e0de431b8419116222cc42f88551c0a063c302834b216a15e45c1434b8b0e2f7a0c7cb4916122d445a2818f168d0d16193812906e612021a1c1b719710ce62168332836f17540db4333882221da15bc059056e0a0200ec059112e220c5d08b73003a2d62187c30f19ae1d2c64f430f8e921d3465242b7856e303a17dc57117210b7e02c82de855701641558bc685ef35cc4068d6e85df0bbc40487b685df33844098cb68573016460742b780b2203460542ab80b20ada150c05917150a0602c8bc6848301645fd8bc30062300211acceb166108ce15d8b6e83fb0e3402e41d988221ec40ec408f818a2c62008c3fb0021023690788bc80d32c640628b0c80b301641408241102e08d404681fd011e315c1198068848301641508281011a07f40478c55048201a2150c23503fa1a8a140c23503fa1b3211ac08d011e0a8411a881505022cb421e8b40850308d440782a1011a023c02c8c58846b07f4150808d011e016462a408d830e02340fec059011e07f411a8ba310222e9454c8589173908d602c823503fb07f414042a1811e1bfc0344281811e18e212dc36504b509f61878b9082172f045b38b13177e1bb45e4408f811e042c33b41e5989631c2047c10b011e1a820bec70101b210ac3ef410b83fa042a0b1c16702c5042e047817d0bfe042c394808d02fb07940be85370c51098e107805c83cb05f4047930f0af6083c1a2417d8aae023e13e81fd04fa08d40be808f0c0505f60be86ff0e564a943c381e50e66107422d837083cb22fc1a241c78b7e06920bec27d046a05f20c7c2250302079442981bd10be42d45a9417d82fa22fc2fd417d8dfe09f430c82810e561ccc1fd8263038e063c43080db080e05f4150805d0bf213b440142a187f6059c16c854b09be04c40a38b771c9229320e3c1c70e5505f61fd80db05b213f40be82c9066a137c098814706c6305436f8e4907aa0624809428183fa09f210fc38f155a1c8c10f427d8cee0bdc13e808c84b70f2443e41eda4420ee407883b10f3e07b430087670ff509264978366846701641198241814618a2119c4bd1a9908c619991ad06e9082e1ff820a837f07dc0988167079218bc1b282d9037d080e2d084e2826f1c04101400f801e04da10dc3dd048107961eb824880a317c402841db8b520bba078c79904b5033607880cc82a7054c3fe41bf87f60d2a0bbc2fb022d05b60b685a282c70b641d781f6826f0afc35888f681db0a6c0b1408385760ae45a64059810601642ff81ab03fa03b4314412387ae20dc70840ed8bfe01640d281ab0aae0bb407681368223104406f8295074903b61ee91e3025e1b8c0ed405981da016417681370c5205ac22092a50dce))))) (q (q (q (ReplayFast.packedGroup 6 0x4a940948787037716f41d740e58456100c1ef82c9037609bc2c284470e3623bc4388139109e23341e2860f09ed00a615c802901ca0ae20f2c1e507890396072804d061e05fc20e434393ee1002187c04d1c4e10c4215801d07960efc16c836901f60f4c2e68c3710ae226417e87450b2a0f040e3c643075d039602692dd05721bfc0e3830f0f6a061c06d908108620ddc15083af074a075c062902d20220e640728146838f061c0e38378861f061c2c88058849724c444183d90fea1914125408d811a42d2148c30f0686338a129c253052236021a1c7ed061e33543a88ca2864f01341938c9519950c9e36286c3191d0c7e7dd81551e1d043e5d180fb021d09362e68225013e120412642ef8dea045c01585e720c508be2e3822f17950b961f58a26854b0a0415082b1075d09c6371827084270a041e582a108620ebc1e4836d116a084a146ce2d04e907560ea8c628513051c62e845a84330bbc1a18ce2841b1b9c91f420184023c9c81781ff204508061068f1f04023c72106c2190419073e0e78cb2850f117413381bf806a24820d7d28b0d1900660df8019035e11aa12dd129226a12bc7f642538522049463b422f870a0dbc65642158dd61de42a241d585fe36420e7cce11012337a0dfc019037e11e42308f86837f3df42369142836b0314782837483130f0c31140958e5a125a019c4430baa148c04a80f7054a068c019834881f30eec115822f01f221da087cba301fe310a026c04d031214e2026c18917fa10b40878c130baa013459f805d033e06745e48b210f9a215c44c8413129206cc03088bf16ea2e8c6088527176d0626216810f182617540268b3f0bee0844209894903662f240ce8b7517462c841bd8287176e140c0b9410f885a0624608804d167e018402e857717fa17442fb8609036a2f9c216804d167e17dc0878bc90826200c3c3819d1642173c0c48c1100c201743c58bb702520fd414c8ba306de0f3c0b587710a2e00d42e48b5b0c8e0b945c68b75045649d42a241b5885a013459f81891822018402e827b0b022f620c4c289021f013410a8b3e809b043c216804d18261f9c0c4805d036a2f244048c110f162edc47681bf0f0e0ccc5c641b5831201742f7810f085a20fc3c38429176e1e2c2c18c10831310b40c48bc9063e22fc5db812507fa06245e4804d1826043c21685cf05321e1c41f41198a4614a408c418983aa043c1bd83f9009a304c1ea87e705b220246089235171a0624068404d830e073c0d18253182210b41f7825b00ba17cc26c84ef025e1d9c0268bc9021e1e2c2058bb7036a2e32129c25307de096c02e842d039e2f24087840b067603dc04a8465171a2edc27781b581a206d4507425b839e2f24087842d0aee38345fe886304b22284608886f06762eda0e7c031085906d621685f5014a1b4c5f381e901162fca087c1b5021e30445d1842d039e2c840d08bc91012304c3bb82538b1a2ff20eac8bf176d073e0da842d021e30445d18287176e094c5e4883f04b61cdc5c680df0b1a1de45fe41b59746061c0e78bc903aa06d41438146836b2e8c0e78bc9085a068459081d5023e06d4609810f182222fc5db8bf307fa17c42c68e2b10f62ff20e7c42d174606d4609810f101230420dac5d51045043e5d1842d0f162edc0878b5b051a2f2421682a3182648d40da8b8d10be22c40e7410f851a061c0d18695021e49fa146c18705190c7e0d08b2085371dc4717428d885a20fc19381d4851320245e44287885a1e2c6088263917e093e2c1805c83ab085459f8407049e2e341ff825b176e22fc170838b0c820d5c02e82a903aa030c432888b051a0a2a12dc215167e10b441f8787024a06d443188a10b7a2d6a127c215167e10b40d08b210062304c20383dd17e617c41278641067a2edc60883fd024a06d41438e2b10c22ff407a8855014e02642c98bd90b662f9c166858e849f10b45ad8215167e20fc3c3840707ba109414d82951c022edc1fe8125036a0dcc741886305120f1210ac19f085906d68f485f117e504ce40688131ba1044607e848a80ef4a943cb8673099601da068c12504b606d422640898542109409983af049e0354044838906fe0dcc1bc80d1086103b637683a481a3100c1ee82e101a20c7a044c423075e03b41e582c7085a0b0c1e08111057220141bc824f084a04cc0de90c501aa100c04487312185022637887130112131425f83d1052a20042dc87a1030b03341e24111884a04cc16183c1075e03b41e581bd058e10b40888379183e3072088c0a308ce10ac10a83be81db03b4212813307ba0c7416b843908620c8c1d7824f01aa0b1c2168403074a098c1bc8683030a107495281112632195489c418587fa04942f891e910c622844218185066d098e3b7811081db098c1bc842508060f741d7824f01aa04cc22581a5244203b495285fd05360a740888199008646a43e8444b8806043c20f92210415098e163842d04c6201415c4263a3da163420f424f85860f04163842d0d76098c36282b907c6478a126c3d722aa093a099c425058609344718133118e463c16383af09320f0421682630d8a0ae41f187fe849b093415c82c7085a100c402837908961c0c38080250cb2194c3f2449985360822126c2a903760f7424c82c7085a0b0c1e091e3224210ac12683be897b02f404f90008933) (ReplayFast.packedGroup 6 0x1d9406f87bd099e03243e7404b81022c54051804b01ea1e3c8f68bdc80970dc4018804b17b6039471787790616046c5ee40e5907e174493b87650e7a151a025c5d10ee20e440259165010a0a22051c37100620394599885310be2f7407680a317a103b645f8bab23d217c45e840a381462f6c07686ff0237201402640ed90a6217c85a80e51a5203240c540e5833e0dc2051c37110a6217c07680e5014503b628a805c81cb07dc3c58baa8147067c5994081810206841b84081977a003e040870706e2204c5ed800f01da0202007c0eb001d02065ec808100be0dc2040c08117b60dc408d8b15070e028c5c0819d166604840728b970792034403d8441175503961b8808102362c540268bdb01ca2f748f681db17a604ce2ba805c81cb0204072412181462e041b8804d01022f6c1568b69213e048208dc08117b6046c090c80917b9046e0518b8107ee0dc40268bcf02e202045ed84150baa427c5b481a5055a046c35d837d0ffa0fa45cb408186e21e2c5d58081162a0f340518d1d02420184952805d0f0e04a45c08647169d0206026808106e103be1c3818e814706f405140e590122f6a051c1c101ca10441b880a3084203bc09940a388de028a0e0c3710dfe10440518187082a373c21081a281cb1bfc02681bd082203941b88bcf17ba108458a86ed17a106f637f811e8373046c1d3828481471bfc051804d06e2204c4068bdb17ba212400740a388220dc437f80e518e631b4409880d17b631d4051842118d61bb458a40e583720dc42fa86ff0822200c3c380e503823414409880d17b6341c15192350f1633a40de8d0083831bfc08f837108220cb45ee41bd91da2eaa072c371189a31cc19680e483730dc42078b690dfe013419680ec834f1b840e040778fda1c1c174802900ee069c2df81a2835b15dc5aa41a78fda1c1c17480310051069658a8bbd16d22f3c2978b8082ff12cc258906682934484719930b0359048658a8b330f162eac1e68bd1170242d442f88b106da2d3a040c6fb0f1610542eb808125a2050c0908bdc82871e7c0e5872107261f8a090c19d0dfe1e2c5d5836f00ba0f3c20a8b331bf201ea077c05f01dd047e406804c81df03bc075c5d725a206740b4878b0bea0a8c097924722421d6c28b84bf098e16e417880eb0a3614ac0a181ec81df0134076c80d17b903964068c74801f2c542ea803108ca0a8c072827901da047c0908511034645a41688061001e0afc8ea805d047e045c35886b710da03bc985412181da1e2c5d583fb05460dbc0a48121056a05cc26e85cd19f50526674888f1aa504862ea878b1756048498587fb076221dc910871d0f0e37245ba82ad08e504863a28769068623942e68dbc823f00c436a40ed806217540768cf1213e02944a48d9503aa363a076c78b175600c41518d4505b20fec2ea8225106610043a2930b0ff60ecc1d891dd10ee1c743ce8d9504e204846c740e588ca2e0437f80a30a2d01de2ea80768197127c028407d80fa02140338490803b007402740b3840e0222027c04f0349029e409804c809f06b40598379077e013c053826306f2032c1e5874b0b9e0d0c21840cb86f2201402686ff05420e2c21883af210210942c6841f0f961f140eb80cb0616093a065c779220a1a6c32980850661029e027816b01660de41df82b907c6029c8f6838b083e00a41d780fd0e0e1a0c9528537183e19cc212842b0e0e0e9428c84f50dda41a41e083050626147424640a7857202cc1df83cb06f217f4108841f06d615d42208430809f10140598379077e029c15c83e3084e022413c804f07960e0c0658707057e17f4316861d0d6208443c08e3281970aa415c804d1c4e0b2421583af037a0f02027c0a7057202cc1df840507c6109c044837902fe013c29b804d086210ac09083c10f26099c27d83ae814f02cc1bc83bf100a013437f92a5066a1e1c07283dd0fd20ebc154871f0e4a0e2405380cb049d029e1d783c1054208941ed87e702ca10c484083fb03ae069c87c824711121b2416b80a7085503960598379077e2014026833507820f2c3a580fb117a215c44c8301075d034e1ee84f2816706b441580ed034a0efc06983cb03720a841c88405086217f405985152102071415c805d075e1e1c094837303ae16f4842889f2352215435f815b0f1d034e07681a501ca20ac21883bf01a612d415c40d381f60da416c85cf117a273c429889d0a2a017409486f901a6114402d40e5905610c407681a5077e1c1c01485cf035a10140a483cb075e0dfc16c88bd139e231442980e5083e22741508d190b321e1c08f8129126e0172076c1a50d1e0c3c1df83c1034a10c407683cb044201341d286ed085614dc0e382b884430c3c02681a50502203439482b881db10c4076812387e60fd41fd828101120cf2076c30f009a0efc1e083d7034a05ac0b2841301da10ac27082b90fce173c40686c505020f7419e82a9011209e411281230132088415f84a50d7228841e2841f05ae216c07040ed861e01341e080ed077d071e2e781c6861f0c3c1e040dd81ba012a187c1a50dfe17f420980610d1e0a84401805d08621e1c09484c3075d092e45b893506cd029e2e788550496029c35d8099019d081e15783a480db01b498041bd837a081a155c28108620f3c1b783f503561064458889d0556018437f805d0542)) (q (ReplayFast.packedGroup 6 0x2e420cbc059010a065c0f78f7b09623dfa0f7c4af09663e3a0cbc059010a065c78a84ad1e21065e04280591e31063616482c7043206340f78b47170a2d84392805f04362e0a02fc05f0039063610c801d05920b1c0d0803116be0634392805f16f22fdc59280bd17d6071c04f8ffd032e3054001815b00ba02247fb41ef8e4607ba10fc1a10039086e0e386c9043507be00e821f05920aa40cf81ef168a0bcc59341ef8432007404282c7033e036c21286f70e3e20fc10f82c90552017c0f78059018a1b0438b865903e5087e10c801d05920b1c5a981a1031a1c7c392821f17ea065c02f8b1916da2f7c26a84bc843f056c04280188437021402c871f1f1d08460cf801c83df007459a8b29038e127c11281ef03422c1a0f7c6c90b9608440f78206843300742fa821880fb01f406f4219803a00c4163801d033e036c21281a1018e136c16482a90436000c10c821f16ee08862c68b6e843f0b1c1648111017a0aa4112821f05521c7c1798b35160e1b241264111970e2c345c78b8302222d8210fcb1917be2fdc26a828484370074289805d04361a7c12b87e2843708642bb8b6f17c22c6c3268b86843302f460a8beb16f22c945af8095013e2082063c0c70039084e412832b0d6207cc2d8421187ae0e02107c5f50039081e04f86c9097507ce39b829e83bb07cc5e04195809a07740ca8b5c83db2d341598b7e801f11f400741dd8d0a003a0ebc47f001d075623d800e839713e400741c789e2003a0e2c593001d070623c800e837f11dc00741bd8906003a0ddc581001d06d62bf800e836711c400741af88d2003a0d5c463001d0696243800e8337121400741978d0e003a0cac681001d058e1fe8162831f059412840d38cea034a0c6c723050d05fe383821882e717c40da415b80064752085c71b0215050e0d9801c82830a8c00e412f84ba0952078c36f02e503ae835817f1f6502ce9738e2501bd018600a829280071e7c28a800301661e2c91a815b00c2017c13d81410c96117407587830b75025613e8b4280c302cc0ad85d724420ec41dc8061246a1e2c2fc8143031a04bc89081ed01d61af4078876702a623742948094828702cc2fc815b0bae18243c5851502850636059923500061e7c0c6800f006a1f6c0a08360831b02cc2fc815b0bae182422f8516831701345ca880d174d056e0308515034505060599221077a48d42fc879f028217440ca852308ba06ba082c475001d005e275859d09cd000e00e879f00060c5c01a866b039648d47e34003800617e42e9860904f6003c28a9235039648841dc83b105a60ef4030801703460214283843b0982283408285b90abe0be2001c79f0a2a48d40e5922107720ec416983bb0546000c00b87db0fc61dbc0c592df22c2283200bc0350cd61a943b7865e80070a6c91083bb07620ee40e58061246a0a8c3c5879f0f6a0634192831d0ede1f6496f908122c2056c0018327002e05440c787090e22423a0c7c15106a214d4388908a8007417400190ef223e42e488d86670a01056e3dc832720ba056c7b4418da4420ec41dc81cb0f3e062c0cb81bf0fc5062e18a87db006a19ac8ec416187fa04940b0859703b905861a187bb05310556286801c827708ac1ef813588060f12099d1db0031048e84a81551ee50386070815708b504861bd8387174903b65f48387177d039636f8b4081c7402c0a8901481c3116c0a881551e61037e1db849b001d0376258856c81a7436c96582a681931ce40074089888a003a03cc9d104dd01ae07d80fd19d9016603c800e809f096c7f384ad1fd1006624a8019001d012e082800e805310dc007401d80520074025804f06f20a0402c806b014d016602582df009f00740278029009619a409a82b68097012c02e88bf0051012e025858306f1012e027801d00520f9c0b48505026a086a014c0290862012c3c3805906f20b7c3c48407027501660258787254a06ac218804b0f0e4a9420e83fd003a101c1c88515038a0cf402c81470bca0aa4044818d074a133c43280c511164054197828a809710c400e804f0096048c059805d025203240cd8407083a0cf42f7818d0112218c45081ba819300a415c82b705561bfc15240b38a2a1972025c02905720de416f8805009a10c4027819b083a04941d285f1075e47a443188a10b7a1162014c04f003a19a41bc802923da083c099841e80530074027866906f21fb401488130501007600e81ab003a0a041e5837b00960b7c15b86ff0d1e4a943c3821280972124027401d803a012c13183788097007402783e10166012c55640b3809e066c20e83cb083e03fc064804d0166034c154808906fe0e9485a843f05fe21841d083ab0856225c05282fd0ea20ae2069c01d009e0f8455640b38192007402783e107822ab4026804f033602cc20e40c9803a15dc02e85b50147162c007404b809e00741f0821f009e066c20e808907fe09e4154801d071e01341d280db018a42d415785f105fe145443283c10856017422e888b01c610ec093828b075e0dfc0e980f502c207fc80d400f801e012c5de40818a421d4a025c371033e0dc401880a301022c5402588bd17b9012e5cb83710062012c0408b15014603240708bd28193371c2bb8dcb0a2a16345ed404ba3da2f74025864107160b841ee80a301022c543c780dd01ea2f6c25b80d3032e) (ReplayFast.packedGroup 6 0x4a442989cf0df2227459381ff00b5030e00e819f1685009e03c800300ba007401880330b9a0ff40138e29174d009e062800300ba04c42f783fd00f2007441f8787006217d419480330b9a05c41aa8e29018638ac5ce886110c603d42e892d510aa24c44508001030201345b186c3107a1d145a4854301aa16f4066813b004d0316001805d07fa09fc03c800300ba00740188c97174d01e6001805d003a1054019809f00f215dc1204079880e007419e818d009a0e440cf83dd0006017441f878700f215dc59c409f872217d43b892d50fca00d4449407987b604a41fe85ef03ee38ac43080f5126220f43a2832105ae078c56c4033803a00cc59a80791732027c5df821f162e00c45f580c517d21e2c0018bad00ba094c1fe85ef04fe38ac5f080f524fd031600e809f177e00c45f580791732087c58b8805041a01340778bac813f01e45cc801d013e1e2c2068be9028607ba04fc0c5162e2eb4077804d013e031458b80ef009a01e45cc8141022503160198b35003a03c45f4878b018a2eb2078c079173200741f38033166a03145d6833b03dd01e60b68bbf00f200cc59a801d01e22c5c0628bad081a10840f7416d803a068458b80f180f200cc59a816104c62eb203cc0f117d601e4076c031003901e60198b35177e03c45f580ed17d200743c58003175a017403c8ae506ca2e0a078cbe900662cd400e878b00062eb402e85ef03c22c5c0b681a1177d03b65df80ed06f605045cc4033803a067c5df801d082600cc02680f116d60cb408940f18066013420980f11732050c089416d803a2c5c0b6819d166905b658b80c5818a2fac1e7816d00ba0dbc03d880d009a1bfc149416d818a2fac001816c818b00742108411170601e402e81db0006031203cc36f003a383442f88b10d9e2dac84f804d056a03445cc821900f103be0778033095503be0198b35003a1bfc5c1883f0f0e2f7c85a8863024a22840c74033803a00cc0cf8bbe8067007437f8b83040e2eb41fd819d162e10540c3805d00062fa40778be1006607ba0c3c1870aee2f82103c01d033a2c5c37f8b83117e1e2c0cf805d17d22efc0c383f717c203be07782191b0d063e2de8b50830f00742fa84db037505b64048be8822720345f540f184362c5c15d801d01e2204c5d6878b17d10316026809f90262fa2014cb5100522d5204ec09b16ce2ddc04f809b013a01745bb80c50442032e019801c818b2ddc04d8b67003a027402e81db014d026e00e809b00622de204dcb770442007404e805d16ee026c00e81590002046a04fc80916f102762c18b768137067c5944051975e03145be4027961a2e440f08b7a80031bfc00e800100a2068404d800303b6009a04dc267002d02361b78387175e1e2c5fa405181360fe402884a3216a030c04640518136000400e851104ce13bc4328831013a2e0c24f809f00ba000c0ed8050813f17c404484e2813b026c000801d0a22099c04e80170006076c0f78be8813b13bc065409b803a00040d0851109de2dfc0658bbe8003061c00081a2811b017445f8b7c80f305045f44051971e20245c8402797822fd44048bf68003099c000801783760172000c4ef003a144400082670006005c013858d17ea032c5f4402797c2032c5f6400b8ba217d4291870d02da08a43f984a91b9a002c3bc8112800300743908407031a061c06d851104ce13bc0008641067a42040428017004e032c062804516a1009e0e28bf4802f07145c7400189de007428882a30ba21c74203818d006217d40b3800104fa0a843f385cf002e17c424f80cb01d22dec5b083df066a04e41b188bd00f2214c2f48188802f173c2e88407031a17d45cd8b8507fe063c5b683df066a04e41b18050800313bc00e85110546174438e8407031a00c42fa800107be0cd409c8363002e17340138b9b170a0146345807904ba0172013c5cd0be2127c06584e916f6226c46d401797be2e645c1808d17d50006277801d0a220a8c2e886f70df6063441f80310bea009c30a83d3013e2f7c5c1897317d62dac85a805107fe08943f385cf05d6026c04e8865093a12841038001106208a40a682dd05b6005c02e863b0891027e2bc809f01962db2151cb17161a032c58c42a197be03145c14173824a05ca14fc22b0c2e0a9a14dc5770b062ffa149cb5105622e0a0f6c1ed057a0132145c66b0d521a9402181be8367071407241ab83563dec0d991408357003c0d58f84838301340e08c1483af2f2c5c782b5009907064098bcc837f0ccc22e406d80da00620cdc1d7033607040df8f7283af44947b881d72265066e7b6819b224d0a261e4807a850f41f479c81ff210d0a162f98611130e10ca140c25b1efe07547c8425b801e06948a640dd81ba3e240d58f7e81bb003c0d99144809f096c06e804e84f3311407d80fd9ad203f4617406b80d62c2a106c8050c820634026420782ce1c9a074c5cd030223c410340bf8e0202d4074820d017d09c6115840922de0d6a0f2c16b07e20792137c1b303563d82133c51300390976291818884ab102411587be82f705ec07042518376000c02e424d817a08ac4654091812209320e7c6f70c4105fe0bf81ce849b1304254424782b2007211fc23f037a04147b0423f9eca003c88b40c18182086e0ce801c84330074409804d213e07be4048bea8307144c0c141118222))) (q (q (ReplayFast.packedGroup 6 0x1ae4ba80c1028d018608780610d8a01aa030c0fd05da03fc13c40479e6e075479c402181be055401b813b0042025c03f806100e2087c45f826b072e011a055c2d1141a00b2041c083005901fe97080368043035c3b28523015214240848633015602b40aa809700fe1aa401b80210b72003e0c081a5001e3b7a0c0ce2103aa386a010c4a5094e00942298020820b046c5a140dd81ba0a040c0819500de04140c14195830e1c84712818f815a01ca0c3c15b0d51060e0078f8e830306048a68e9b09a2426a0c0cf7f0cfe096a0bfc13b01ae0c6c030402d805a44640078f6681d70574075417b838e00ca028c08500a206aa04fc6a9042e027c332406980d22c1a03bc23f00ee15320bbc1cb009905be01c816f230505ce019804d09ea2f020b6c04d101a07020b4c655233104ee291813a82b320245a6414f8f8a1f2c81c409f8ca2010c3ef401d813e0072046c08d00390536145801c829706fc00e4145839e00720a1c183003904ee3f9801c826f1c1400e4131869a0072095c1a70039049e96a801c81f303e400e41238842007201ac0350039046626c801c82270ce400e410d836e0072085c32d0039041e13d801c81f70cec00e40f388160072078d2d1003903be0ed801c81d3136c00e40e7907e007206bcdcd003902fe232801c817338d400e403b8076007205ac14b003902be84f801c8093012400e40ad8be60072054c5d10039025e288801c80e7182400e406f8c0e0072033c5d7003901962ea801c8073174c00e402d834a07547b0400d803a175c0ce83eb043e00340328845005a38c425c803905ce178a01cc393028e05ea016c06507d600b411580670812113c01c406580ca00b40f5806787d605a40564065803a087c01681eb0726019403783eb033a019c718400d803a00b410f83eb033a175c0068e3105ca4a6403981eb00de0e4c0334073803a12e407985290509003600e802d001a0024039806f023210ca006c00d005a00e625c892507d608ac01c810d02ed003601683eb02d2003400a8529020e039c04b801d0be619ec33e856e812f09c4953406790520382016c01d005a087c04b839700ce0fac0b480af01520382057c01d005a06740a385f30bc603340a38c190ab2469a04bc003003a06740168147012e019c1f5816901c202b600e80a98666466c28e4097805a087c1c94067805a0fac0b488810b5e012e199801c808f0654091402d803a00b41f5840a805b0074204821f07d608ac2eb802d1c620b940548079073a011c16282a7099a04ac0bd4047803a00b410f8079073a0fac71880a90bae0b94023861f0c61011e00e83eb005a38c40b4821f0bae01e41ce80570a3a0b9c25c85f500ba011c070808504aa019c12f8609091e03ea023c01d06a6035a01bc497009500b603c8169045610241f591c90652087c11b839d006e04340578047007e02e413a802d0dce06a2016c6f5073a09dc02b92c90fa20a4487d90c722563ddc89d8663005900de00e821f073a00dc1f580b500720a7404b840910ee007405a822302d208ac20483eb2392087c33985c3047202fc134808523aa012a04bc0ad0c6100e6115903b230900de00e821f073a05a4115840907d647240ce8829017203a41ae835705ce09c400e821f00ae0e741f5819d059a0aa404b823904d231ec6e6805d01de095c2c1803902fe00dc104812305ee0c2438482891b6d00e60789095212e00e484c40f18b06049c2a98309225d025e00e829d043e015c1ce82611192042c6e6805d0992025c078806701f70d140bf40f18fa205fa077c0850a2e066a05cc0b90db625fa074c0e90d52007491980e725b6087c0ce8829045603bc0a2804a81d3007491980e725b6087c0ce8829045603a4077c01d07d6175c0b485f30232170414640e9803a0fac115819d028a053c13a92df037e0d4c2f140c3818609bc88a40c5882204da061c26f001e3d8a051c02f051e0872041c09d0106013203bc1bd020a3d140fd8f5480a306f40d781051ef1002e00e819f00ee002c01386ff01b601442c68b3880a31bfc02880a3024a2ec45d781c916f901460b8802b0bce1bd408b900d0186058402840c38b1a2e72051c01d107e1e1c37f818d06be0d8c2c68bb117da2e1c5aa81f52169002e00e8211001600040ac824e801700742e8818d004e05c401985f5080e20fc37d86f709b62cdc0e3849f01d202741ef813900160d0493b814d0e7e08b41e24077803a009c0198bb90bea1bfc5c78bf5093e028c26d81c702e601da051c02717ea00745ff819f07462d0203bc19f1681009e03c801d00ee2a640cf85d1004e00cc2e68165165e2eec001809f00ba2e4c2f7868b01f630dc5be885d01b22ebc853856480f31e2c00e4077803a1e2c0138bb100b7000c1054031804e00740c6805b00ee00c432080a280ef016c013807900ee028e0518bb080ef01e402d801d02e20d1c0cf8077017a030c00080a31671030e019819701462d5203bc05b068e01dc18c8347071e15243f2407980b6063403b8027003a1a7c19586bb00f20e3c1a383190fc901e65d88b9304962eea02dc01d0ba20ea400e819f00ee009c019805b16862cdc597849f038e0d1c0748b2880b700740008159002d00c60c683910c7a084a013c0330b9a01e4013801d0062030c001805d003a20fc3c3819f165a064c16c80fb06d2) (ReplayFast.packedGroup 6 0x4c410f8693003600bc0239203021209cc1ee8551076a0b3c05b8274803f083c02387e50cb201040e9801702620474031802f006607448d9821f0d26480c08480310046101c05b81b1000a12cc0128ede8037011c3f1801700f2007c01580e100de006c2b18492805701e4015820f002e04c400f8109005e1834378821f017a00cc037804f008a05740ab803b00f9007e107801702621834039806d041e084400b8109026200bc30686f1008e1f8c03c821f04e60164388805311020d3c00f4053800a018448d401f8c36084403c86ad1222014c14a801e80a7100c8e182a6805f083c02392030fc61f9400b8131021201e410f80b507c605043b3805911021a4c147834f00a6017c37786b5026a083c00b8131008e1f8c901807900b2220410f8693016a0504147834f00a6017c08491d7059e00bc01f405f841e0f8c032810d0f4614ac0c488d480a7084403c80470fc601643888141043e2404029405981820382023c035002d00ae1088710802f01e410f802b0016011c43f8211234a027c00b404780f2011c028c0030035011e04280e080571f8c0158f01001d00ae10f807904221f8c042804701c200ac2ae8036808f158c01b404581d6013a018c04702a201140188157063d011e7dd815f02ba3c24022803180621e92022cfad02ae3ea2018c20f024e0214440848f0b9222ba014c53f0a8a1494457400b8dfe002a00ccbb9024a2d02005c00b0032021400c800101be01fc028400b8016472c00080f08017083c0638019002e00c400c817b010a03b410f80db0002091c45f8029012a002c03440299e4a40dc02c8028807b1b1c15d81b8807712c4257909a80431ed4010804c807320145af402d81c605740ab9006804b1c24026400f810a00da004c107001e002401b805f029900560aa8014804320140e0400f801e00e407840158072063a007c15501090026083800f004a36cc00491d525c201c410f817f10fe0382004c00f084a005400492e0802b003c0128db300ee1c6401d801524ca106c108812b053e036c0228095009a056c40280e4802b00940078db300ee07340e8891f0722186c06e821f08aa46d40108e0b019e0004016870f0d55003e03b8025001e47549328db3043a122406f804700020b5406f8001018a052c20888bf025e0054970400f82b64754056839b073a003c2af813f02de068c058861e801f00941ce830d06060e6c6d98077001e0764023402580ee056c01e92650072021429887d101be0094212802d0106100c14f808f0ac2039a047d265097e130406e82050486026a041d265010a084406d808e804b01dc0ad803d24ca14c43e880470096037c01c86790ac2129425f80250cb61ec406f8001072a0c1c18884110a3a230c041404781be000416981ed005900f693292e71e02115c02e8047007a15540ea81a51f0501de712866f015a024432980770002061a048c0c70d4901de03b81e7017101de269926500ed023e0d9820080ff19bc107801908263a6c86e819880db00041c88023059e044c28b869d0b6d01ae03c81130e061c04025812d11724abc2a2405580aa015e02b870f0e2a427202bd0910e12423a02ac20f0436019c00082770de24b7c35892bb01f20fac2f1826d01220034414821505c500fe10f8027161100f614385551f26441c0ff90e2806300640e28bf50006042400080b300a100ae43f8030803708440a340138a2e0006000801b006e099c04b88928003099c037800103760174952800102d6158404b826725c2004c86040018dfe00ac000803d043e2cc201ec001082a099c1288b410bbe2cdc0158267015e028412280ef1a9601742b98147075a0322018d1a501ad00ae04b8267034600045838031038a2d0200dc26701090066084802b00360e7400d803d0dfe099c38f871b007e028c0f890db21a6006201fc0550dfe006c084802b041e03a401f8143035a017201fc0db00ae1bd401f807f01c9015601e871b254a099c02a91db0921015601e871b0dee104c952801b0056083c133819900aa07a412b40558e36104c952821b0dfe083c36b86db0126079445f925b00d9006e133803d0036015430986fb0e360b0202ac20f04ce01cc033802b0345006e02f8267017e00f419f820f01d20424385807300ce00ac37f91cb08261c6c91882c10cae22fc00d80df00aa0e6c191402b807a083c07486ff0212099c0c680ed01ce087c37d871b02d2084406d802b0c82017c16080ff0db60d2c06f80bd253a023c0a7806b10f23e62047c095001604440478b0680d702f40a7887917fe14d47d1402b843e083c074802b041e03a410f81170dfe084401e810901ce03b40b4871b0bce036c836900d0f96039201ec6ff007a083c34d814501d20424087821b254a104c37b81f30cda07a40a48211073608bc03581991412206408a813280d725d403581339be60bba087c20f007a1a6c07f805d01d2042414d40ff84ce063c18591ca80fb3ebc2568fb4807f179c81a403d84ce1cbc0c6810901fe22fc1cd82670e5e063410780732396104c37f80ff003622fc95286f703d2019c2d5805f017e03a408482cb025e00f401f865a807b00f4349813300e900fe37a823d01be00fc03e40ff84ce03fa084c2670d3e000c07fc6fb058103f61fa81de808f011c0d2828681af02b411840c1a3b600da03fc1590129)) (q (ReplayFast.packedGroup 6 0x6004800100f2000c5d4805d001e00445e6800504362cc42f791e910c221a44688bc1001617bc0b380070066172c02686c300120bfc2b2852d16fe148404c800d03f22f0a008c20f001e000400480070066046417a810d003613bc5e08b7f0f3a022c5984005801600040048b13000e00cc0268bcd0d8600145e1801104962e52008c00b0002002400b8b7f0006017403c8007006601340088b31071a0772008c00b000a002400080791752005c5bf83fb16262f341ed80070066013436187e7001e000c840800b041e4a94339841302d601740048bc30a422dfc00380330b9a05940b98bc1057e4aec0e1849f0bda02ec04086b705ae22b414182e300de4402002c20f00160004004801716fe2f34589800f0006017403c8007024e00145ca802302d6104c952867301f2004c95d80350b92004414b4023801600040048007006601343658b30800b002c0048ba907f60f6c3f3800700661734026802316620e3411a85ef02c638ac4308863044e24c445080051079008e11d92a4802f002c0038033009a00040048bcd0d862c4c007800300ba1044025811304562f0402180230132005c16680d307ca2e540128bc3015203640148036804b1f9c2e681650322092200bc00b0096044c021800100122f04007822b08222f341ed80070066013436187e70b9a0594001805d00f22d3406a802521ae09943f283c5002e2f0c0c888cf125e10bc299883c802f005c2a29275019900960258113008600040048bc1001e000c02e802b17860364012402b8016001c019804d0d861f9c2e68165000200240c8892f06ce381c5ca40258096044c02187e500f2000431a83928047002c001805d000200245e085ed000e00cc24f817307b6013436187e70b9a0594296902511b2147c290885d178605e406c80f5026d003e000800916ce003c5898015801600240038033009a1bb45e0400f8016001c0078cb90de1003e00580790006001c10d8147001200040fe800f006601345b386c700ba4244168857700d62f0a007c00b000601e40008009000e01341548a0d0822012c0898bc10086003c033821b024603c40fe814700a9003e0058007006601340048b670dda2c4a004c00b009a0054004800f09ca008c15e82bb1689008e0038023001200540079247004a00cc2e6819310aa22cc1bd8259078e23dc35d84e501fa06e403c8b648047002c0048015001e040c02e8415248e068c01284e5009a2c2c03c92a50576135c588400f8016001c00a80090282008c5ce837b079200cc026807900062ec402e83f500562dbc119875500f6003c58d402b8016002400a8023000e00cc02682f500362fb45c382ff167100960058015001213940a08007006601345878b630dda2e6a004c00b0012008c5ff8015082a47b45d28025168200ac1f780f301f62e3c0eb80d1177100ae0048025005a2fd2012c00b002a00240118bff23da001c019804d0036212404e8b2305761b1c09081b88047008c012802b1a1900b600a8009003e009c1f680f28057005400483ef01e6016c013c00b000e00cc0268b4105fe2e3a012c00900b62fd2011c00b002a001c019804d1092104c0858023011a2c6401e8b6c8047002402d801f8016001c019804d16461bb404e401580160134406820f0016002460a80151802049c4208003177601741fa836f0252007c592821b168607dc431885f114222c401182fb172210641cf835916bd008e005820f082a2104001821b028e0174094836f000e013402581130f0e004c34e8ad900aa0e7c154807a803f083c0058415001230544208bbb00060174094836f07ea0054600886b000e00cc0268171079a17343aa81a316f24a943c3829903161dc41f2801f02ea03d42a2401f80160fd44298855113a22cc19b841905ae147417d4015802a002402d8c14803b083c1f6852300ca04f407b862702a5003e10d8b388013002c0534007820e002c042800700061aa401b800b010a00740038003001e1aa400484150156104438190dd00ea068c091816c800f02148ea8009082a007401b8e25000e0092007c01d0012105400f8457001e008c012c04b0016283416880c28047001c01b400f8016007c22b800f0d5201e4357401f810a45cc00580030d5200da00ec00b001210540528107003e041c00781070039007e0ad816c802b002c08f4009802a22fc107805d002a002403c8bcb026206d2004c00b009a03b407387ab001200e400080e70f56008a00cc00b0235005600a8019041e04c40e240198422083c0008bb9003204c400080e70f0e2d041fe8bf50be210f44328863106220bc00f805d0f52008e0048b5c802b00545e5810704a100561278015000607145e5401f801605dc04482030ab500160b28004803b002c0a640078016001a00dc0651291005e05492928023002c169400582020042000c211041e000c000825102620e441c7821f00ba009c01f8b0716222c3c21a80e6800301e40288003041e0944098801b002e084406d812700022a64054807901ce22e42038797010e02dc01a801d0d721f94019801f0046013404a80570d86108c00281852515008e10780a9005a391c29e928a803f0eb402e401b82fa005e02387e3043e005c43f929d006e19e400191a0802f011c3f18059008e1f9400f876f002e006c017810906c1007e107801f002e) (q (ReplayFast.packedGroup 3 0x3e0058003001a0f74002821f01da101c00080070066013400782ff00322c945c886ed0136002616182cd09fe0022007c00b000600140768104801b0014001800d0016001400180e70f0e087c003800116822e94013801f0be210a41ef82c301f2183409c923b1771003610f80ed00322c945d38b430b06058402e88bf1775002620b824c800b0844001c00b000200245e5802100160024003858d1786000c02e801d1972032a001c00300122f045898005003600545b3400580122c4c598800b001216345e191ed172a001c019804d0dda137c5b380491751000e004858d178647b45ca884902462cc420684df1751) (ReplayFast.packedGroup 1 0xb0002001400180ed009a20145fb400180022fd4002c00b0006087c07684070002001c002800d07ba003c0138009003d)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok33070 : (runProg 6 (evenMask 217) (s33070,get4 s33070 0) p33070).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1_H2_R1_H1_R1.H3 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z4 := (m.upC 0 0 [1, 4] (by decide))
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
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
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
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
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
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z325 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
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
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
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
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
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
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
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
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z942 := (m.upC 18 0 [19, 22, 2] (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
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
  have Z1056 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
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
  have Z1109 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1112 := (m.upC 21 0 [17, 29, 5] (by decide))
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
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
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
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1153 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1171 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1179 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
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
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1260 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1261 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1332 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1346 := (m.upC 25 1 [27, 29, 57] (by decide))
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
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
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
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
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
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1422 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1423 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1427 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1428 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1429 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1433 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1443 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1461 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1465 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1469 := (m.upC 28 0 [29, 24] (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
  have Z1472 := (m.upC 28 0 [29, 60] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
  have Z1476 := (m.upC 28 0 [30, 60] (by decide))
  have Z1477 := (m.upC 28 0 [24, 20] (by decide))
  have Z1479 := (m.upC 28 0 [24, 60] (by decide))
  have Z1483 := (m.lowC 28 0 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [29, 30] (by decide))
  have Z1485 := (m.upC 28 1 [29, 24] (by decide))
  have Z1486 := (m.upC 28 1 [29, 20] (by decide))
  have Z1487 := (m.upC 28 1 [29, 12] (by decide))
  have Z1489 := (m.upC 28 1 [30, 24] (by decide))
  have Z1490 := (m.upC 28 1 [30, 20] (by decide))
  have Z1491 := (m.upC 28 1 [30, 12] (by decide))
  have Z1493 := (m.upC 28 1 [24, 20] (by decide))
  have Z1494 := (m.upC 28 1 [24, 12] (by decide))
  have Z1496 := (m.upC 28 1 [20, 12] (by decide))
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
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1567 := (m.upC 30 0 [28, 22, 14] (by decide))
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
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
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
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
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
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1964 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1982 := (m.upC 38 0 [39, 34, 46] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2000 := (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))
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
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2192 := (m.upC 42 0 [43, 40, 58] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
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
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2304 := (m.upC 44 0 [46, 60] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2313 := (m.upC 44 1 [45, 46] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2317 := (m.upC 44 1 [45, 12] (by decide))
  have Z2318 := (m.upC 44 1 [46, 40] (by decide))
  have Z2319 := (m.upC 44 1 [46, 36] (by decide))
  have Z2321 := (m.upC 44 1 [46, 12] (by decide))
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
  have Z2324 := (m.upC 44 1 [40, 12] (by decide))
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
  have Z2384 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2397 := (m.upC 46 0 [44, 38, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2441 := (m.upC 47 0 [46, 43, 63] (by decide))
  have Z2452 := (m.upC 47 0 [43, 39, 63] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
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
  have Z2528 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2529 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2530 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2531 := (m.upC 49 0 [48, 57, 17] (by decide))
  have Z2532 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2549 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2550 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2552 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2553 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2555 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2557 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2574 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2575 := (m.sepC 50 (by decide))
  have Z2577 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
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
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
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
  have Z2681 := (m.sepC 52 (by decide))
  have Z2705 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2737 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2744 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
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
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2851 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2854 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2855 := (m.upC 55 0 [53, 63, 23] (by decide))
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
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2901 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2964 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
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
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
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
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3043 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3053 := (m.upC 59 0 [58, 57, 63] (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3055 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3057 := (m.upC 59 0 [58, 63, 51] (by decide))
  have Z3058 := (m.upC 59 0 [58, 63, 43] (by decide))
  have Z3060 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3063 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3064 := (m.upC 59 0 [57, 63, 43] (by decide))
  have Z3065 := (m.upC 59 0 [57, 63, 27] (by decide))
  have Z3066 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3069 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3070 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3071 := (m.upC 59 0 [63, 43, 27] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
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
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3125 := (m.upC 60 0 [52, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3169 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3170 := (m.upC 61 0 [63, 57, 45] (by decide))
  have Z3171 := (m.upC 61 0 [63, 57, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3275 := (m.upC 63 0 [61, 59, 55] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3281 := (m.upC 63 0 [59, 55, 47] (by decide))
  have Z3282 := (m.upC 63 0 [59, 55, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3285 := (m.lowC 63 0 [62, 61, 59, 55, 47] (by decide))
  have Z3286 := (m.lowC 63 0 [62, 61, 59, 55, 31] (by decide))
  have Z3289 := (m.lowC 63 0 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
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
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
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
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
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
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3889 := (m.bitC 63 2 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3979 := (m.poolC true [7, 13] [32] 0 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 14] [16] 1 0 (by decide))
  have Z3983 := (m.poolC true [7, 14] [32] 0 0 (by decide))
  have Z3986 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3991 := (m.poolC true [7, 21] [32] 0 0 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3995 := (m.poolC true [7, 22] [32] 0 0 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z3999 := (m.poolC true [7, 25] [32] 0 0 (by decide))
  have Z4000 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4001 := (m.poolC true [7, 26] [16] 0 0 (by decide))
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
  have Z4013 := (m.poolC true [7, 37] [16] 0 0 (by decide))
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
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4031 := (m.poolC true [7, 47] [32] 0 0 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4035 := (m.poolC true [7, 55] [32] 0 0 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4039 := (m.poolC true [7, 59] [32] 0 0 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4043 := (m.poolC true [7, 61] [32] 0 0 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4127 := (m.poolC true [13, 19] [32] 0 0 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4143 := (m.poolC true [13, 26] [32] 0 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4159 := (m.poolC true [13, 38] [32] 0 0 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4163 := (m.poolC true [13, 41] [32] 0 0 (by decide))
  have Z4167 := (m.poolC true [13, 42] [32] 0 0 (by decide))
  have Z4174 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4178 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4179 := (m.poolC true [13, 59] [32] 0 0 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4183 := (m.poolC true [13, 61] [32] 0 0 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4199 := (m.poolC true [14, 22] [32] 0 0 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4203 := (m.poolC true [14, 25] [32] 0 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4215 := (m.poolC true [14, 35] [32] 0 0 (by decide))
  have Z4226 := (m.poolC true [14, 41] [16] 1 0 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4230 := (m.poolC true [14, 42] [16] 1 0 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4239 := (m.poolC true [14, 55] [32] 0 0 (by decide))
  have Z4243 := (m.poolC true [14, 59] [32] 0 0 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4255 := (m.poolC true [19, 21] [32] 0 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4265 := (m.poolC true [19, 26] [16] 0 0 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4274 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4278 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4280 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4284 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4286 := (m.poolC true [19, 41] [16] 1 0 (by decide))
  have Z4288 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4298 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4327 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4338 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4340 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4358 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4359 := (m.poolC true [21, 59] [32] 0 0 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4371 := (m.poolC true [22, 25] [32] 0 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4379 := (m.poolC true [22, 31] [32] 0 0 (by decide))
  have Z4383 := (m.poolC true [22, 35] [32] 0 0 (by decide))
  have Z4388 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4392 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4395 := (m.poolC true [22, 41] [32] 0 0 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4407 := (m.poolC true [22, 55] [32] 0 0 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4415 := (m.poolC true [22, 61] [32] 0 0 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4435 := (m.poolC true [25, 37] [32] 0 0 (by decide))
  have Z4439 := (m.poolC true [25, 38] [32] 0 0 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4458 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4459 := (m.poolC true [25, 59] [32] 0 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4471 := (m.poolC true [26, 31] [32] 0 0 (by decide))
  have Z4487 := (m.poolC true [26, 41] [32] 0 0 (by decide))
  have Z4490 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4491 := (m.poolC true [26, 42] [32] 0 0 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4507 := (m.poolC true [26, 61] [32] 0 0 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4523 := (m.poolC true [31, 38] [32] 0 0 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4538 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4539 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4542 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4543 := (m.poolC true [31, 59] [32] 0 0 (by decide))
  have Z4544 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4547 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4553 := (m.poolC true [35, 37] [16] 0 0 (by decide))
  have Z4555 := (m.poolC true [35, 37] [32] 0 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4558 := (m.poolC true [35, 38] [16] 1 0 (by decide))
  have Z4559 := (m.poolC true [35, 38] [32] 0 0 (by decide))
  have Z4563 := (m.poolC true [35, 41] [32] 0 0 (by decide))
  have Z4575 := (m.poolC true [35, 55] [32] 0 0 (by decide))
  have Z4579 := (m.poolC true [35, 59] [32] 0 0 (by decide))
  have Z4591 := (m.poolC true [37, 38] [32] 0 0 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4606 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4607 := (m.poolC true [37, 55] [32] 0 0 (by decide))
  have Z4608 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4611 := (m.poolC true [37, 59] [32] 0 0 (by decide))
  have Z4614 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4623 := (m.poolC true [38, 41] [32] 0 0 (by decide))
  have Z4625 := (m.poolC true [38, 42] [16] 0 0 (by decide))
  have Z4626 := (m.poolC true [38, 42] [16] 1 0 (by decide))
  have Z4627 := (m.poolC true [38, 42] [32] 0 0 (by decide))
  have Z4630 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4632 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4635 := (m.poolC true [38, 55] [32] 0 0 (by decide))
  have Z4639 := (m.poolC true [38, 59] [32] 0 0 (by decide))
  have Z4642 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4643 := (m.poolC true [38, 61] [32] 0 0 (by decide))
  have Z4650 := (m.poolC true [41, 42] [16] 1 0 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4659 := (m.poolC true [41, 55] [32] 0 0 (by decide))
  have Z4662 := (m.poolC true [41, 59] [16] 1 0 (by decide))
  have Z4663 := (m.poolC true [41, 59] [32] 0 0 (by decide))
  have Z4664 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4666 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4667 := (m.poolC true [41, 61] [32] 0 0 (by decide))
  have Z4676 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [42, 55] [16] 1 0 (by decide))
  have Z4679 := (m.poolC true [42, 55] [32] 0 0 (by decide))
  have Z4680 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4683 := (m.poolC true [42, 59] [32] 0 0 (by decide))
  have Z4684 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4686 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4687 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4698 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4703 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4710 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4711 := (m.poolC true [55, 59] [32] 0 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4715 := (m.poolC true [55, 61] [32] 0 0 (by decide))
  have Z4722 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4723 := (m.poolC true [59, 61] [32] 0 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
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
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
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
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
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
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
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
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [7, 26, 38] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5879 := (m.poolC false [5] [12, 60] 1 0 (by decide))
  have Z5899 := (m.poolC false [17] [12, 60] 1 0 (by decide))
  have Z5907 := (m.poolC false [23] [12, 60] 1 0 (by decide))
  have Z5935 := (m.poolC false [53] [12, 60] 1 0 (by decide))
  have Z5947 := (m.poolC false [58] [12, 60] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 10] [12] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 23] [12] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 27] [12] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [12] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [12] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 39] [12] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 51] [12] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 53] [12] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 57] [12] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 58] [12] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 10] [12] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 23] [12] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [12] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6081 := (m.poolC false [5, 53] [12] 0 0 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 58] [12] 1 0 (by decide))
  have Z6102 := (m.poolC false [6, 9] [12] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 10] [12] 1 0 (by decide))
  have Z6107 := (m.poolC false [6, 10] [60] 0 0 (by decide))
  have Z6113 := (m.poolC false [6, 17] [12] 0 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6115 := (m.poolC false [6, 17] [60] 0 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6126 := (m.poolC false [6, 27] [12] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6158 := (m.poolC false [6, 57] [12] 1 0 (by decide))
  have Z6162 := (m.poolC false [6, 58] [12] 1 0 (by decide))
  have Z6170 := (m.poolC false [9, 10] [12] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6186 := (m.poolC false [9, 23] [12] 1 0 (by decide))
  have Z6190 := (m.poolC false [9, 27] [12] 1 0 (by decide))
  have Z6194 := (m.poolC false [9, 33] [12] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 34] [12] 1 0 (by decide))
  have Z6202 := (m.poolC false [9, 39] [12] 1 0 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6214 := (m.poolC false [9, 53] [12] 1 0 (by decide))
  have Z6222 := (m.poolC false [9, 57] [12] 1 0 (by decide))
  have Z6226 := (m.poolC false [9, 58] [12] 1 0 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6246 := (m.poolC false [10, 23] [12] 1 0 (by decide))
  have Z6250 := (m.poolC false [10, 27] [12] 1 0 (by decide))
  have Z6254 := (m.poolC false [10, 33] [12] 1 0 (by decide))
  have Z6258 := (m.poolC false [10, 34] [12] 1 0 (by decide))
  have Z6262 := (m.poolC false [10, 39] [12] 1 0 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6274 := (m.poolC false [10, 53] [12] 1 0 (by decide))
  have Z6282 := (m.poolC false [10, 57] [12] 1 0 (by decide))
  have Z6286 := (m.poolC false [10, 58] [12] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6365 := (m.poolC false [17, 34] [12] 0 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6367 := (m.poolC false [17, 34] [60] 0 0 (by decide))
  have Z6370 := (m.poolC false [17, 39] [12] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 57] [12] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 58] [12] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [12] 1 0 (by decide))
  have Z6407 := (m.poolC false [18, 27] [60] 0 0 (by decide))
  have Z6410 := (m.poolC false [18, 33] [12] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 34] [12] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 39] [12] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 53] [12] 1 0 (by decide))
  have Z6438 := (m.poolC false [18, 57] [12] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 58] [12] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [12] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 33] [12] 1 0 (by decide))
  have Z6458 := (m.poolC false [23, 34] [12] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 39] [12] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 51] [12] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 53] [12] 1 0 (by decide))
  have Z6482 := (m.poolC false [23, 57] [12] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 58] [12] 1 0 (by decide))
  have Z6494 := (m.poolC false [27, 33] [12] 1 0 (by decide))
  have Z6498 := (m.poolC false [27, 34] [12] 1 0 (by decide))
  have Z6502 := (m.poolC false [27, 39] [12] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 51] [12] 1 0 (by decide))
  have Z6514 := (m.poolC false [27, 53] [12] 1 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [60] 0 0 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6550 := (m.poolC false [33, 53] [12] 1 0 (by decide))
  have Z6558 := (m.poolC false [33, 57] [12] 1 0 (by decide))
  have Z6562 := (m.poolC false [33, 58] [12] 1 0 (by decide))
  have Z6570 := (m.poolC false [34, 39] [12] 1 0 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6582 := (m.poolC false [34, 53] [12] 1 0 (by decide))
  have Z6590 := (m.poolC false [34, 57] [12] 1 0 (by decide))
  have Z6594 := (m.poolC false [34, 58] [12] 1 0 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6610 := (m.poolC false [39, 53] [12] 1 0 (by decide))
  have Z6618 := (m.poolC false [39, 57] [12] 1 0 (by decide))
  have Z6622 := (m.poolC false [39, 58] [12] 1 0 (by decide))
  have Z6654 := (m.poolC false [51, 53] [12] 1 0 (by decide))
  have Z6662 := (m.poolC false [51, 57] [12] 1 0 (by decide))
  have Z6666 := (m.poolC false [51, 58] [12] 1 0 (by decide))
  have Z6678 := (m.poolC false [53, 57] [12] 1 0 (by decide))
  have Z6681 := (m.poolC false [53, 58] [12] 0 0 (by decide))
  have Z6682 := (m.poolC false [53, 58] [12] 1 0 (by decide))
  have Z6683 := (m.poolC false [53, 58] [60] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 58] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 27] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 57] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 10, 53] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 10, 57] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 10] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 27] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 58] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 10] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 27] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 57] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 18, 23] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 18, 27] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 27, 57] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 51, 57] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 17, 58] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 27, 58] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [10, 17, 53] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [10, 17, 57] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [10, 23, 53] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [10, 23, 57] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [10, 27, 53] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [10, 27, 57] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [10, 33, 53] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [10, 51, 53] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 58] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 58] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 51, 58] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 53, 58] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 53, 58] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  intro h8 h12 h44 h64 h72 h76 h80 h84 h98 h103 h119 h127
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := negOk (f:=f) (i:=98) (fun eq => h98 ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u119 := posOk (f:=f) (i:=119) ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mpr h119)
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u1 := Z1
  have u65 := Z2
  have u16 := (R u80 Z777 80)
  have u29 := Z1466
  have u93 := Z1467
  have u108 := (R u44 Z2242 44)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u55 := (R u119 Z2787 119)
  have u125 := (R u127 (R u109 (R u93 Z3147 93) 109) 127)
  have u63 := (R u127 Z3211 127)
  have u128 := (R u64 Z3264 64)
  have good : Claims4 f s33070 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R u127 (R u119 Z3254 119) 127),Z7022,(R u1 Z4 1)⟩,⟨Z993,(R Z4274 u84 84),Z993,Z993⟩,⟨(R u93 Z1580 93),(R (R Z4887 u8 8) u72 72),(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u64 (R u44 Z2441 44) 64),Z5879,(R u64 (R u44 Z2441 44) 64),(R u64 (R u44 Z2441 44) 64)⟩⟩,⟨⟨(R (R Z190 u72 72) u84 84),Z3527,Z7317,(R (R Z190 u72 72) u84 84)⟩,⟨Z1154,Z4528,Z1154,Z1154⟩,⟨(R u44 Z1835 44),Z5298,(R u44 Z1835 44),(R u44 Z1835 44)⟩,⟨Z2645,Z6246,Z2645,Z2645⟩⟩,⟨⟨Z476,Z3763,Z7607,Z476⟩,⟨Z1333,Z4722,Z1333,Z1333⟩,⟨Z2044,Z5467,Z2044,Z2044⟩,⟨(R u127 (R u119 Z2828 119) 127),Z6681,(R u127 (R u119 Z2828 119) 127),(R u127 (R u119 Z2828 119) 127)⟩⟩,⟨⟨Z714,(R (R Z4022 u8 8) u72 72),Z714,Z714⟩,⟨Z1428,(R (R Z4816 u8 8) u72 72),Z1428,Z1428⟩,⟨(R u44 (R u12 Z2251 12) 44),Z5674,(R u44 (R u12 Z2251 12) 44),(R u44 (R u12 Z2251 12) 44)⟩,⟨Z2996,(R Z6845 u98 98),Z2996,Z2996⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3318,Z7087,(R u65 Z31 65)⟩,⟨Z1009,Z4334,Z1009,Z1009⟩,⟨(R u80 Z1644 80),(R Z5081 u84 84),(R u80 Z1644 80),(R u80 Z1644 80)⟩,⟨(R u113 Z2509 113),Z6006,(R u113 Z2509 113),(R u113 Z2509 113)⟩⟩,⟨⟨(R Z268 u8 8),Z3575,Z7489,(R Z268 u8 8)⟩,⟨(R u119 Z1190 119),(R Z4559 u103 103),(R u119 Z1190 119),(R u119 Z1190 119)⟩,⟨(R u45 Z1885 45),(R Z5348 u84 84),(R u45 Z1885 45),(R u45 Z1885 45)⟩,⟨Z2675,Z6370,Z2675,Z2675⟩⟩,⟨⟨(R u12 Z513 12),Z3854,Z7680,(R u12 Z513 12)⟩,⟨Z1356,(R (R Z4764 u8 8) u72 72),Z1356,Z1356⟩,⟨(R u45 Z2084 45),Z5535,(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨(R u119 Z2872 119),Z6736,(R u119 Z2872 119),(R u119 Z2872 119)⟩⟩,⟨⟨(R u80 Z819 80),(R (R Z4043 u8 8) u72 72),(R u80 Z819 80),(R u80 Z819 80)⟩,⟨(R u29 Z1470 29),(R (R Z4833 u8 8) u72 72),(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R u45 Z2306 45),Z5723,(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨(R u127 Z3032 127),Z6890,(R u127 Z3032 127),(R u127 Z3032 127)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3372,Z7176,(R u65 Z64 65)⟩,⟨Z1109,(R Z4392 u103 103),Z1109,Z1109⟩,⟨Z1737,Z5172,Z1737,Z1737⟩,⟨(R u49 Z2525 49),Z6082,(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨(R Z299 u72 72),Z3641,Z7514,(R Z299 u72 72)⟩,⟨(R Z1226 u8 8),(R Z4630 u103 103),(R Z1226 u8 8),(R Z1226 u8 8)⟩,⟨Z1954,(R Z5377 u84 84),Z1954,Z1954⟩,⟨Z2744,(R Z6454 u98 98),Z2744,Z2744⟩⟩,⟨⟨Z558,(R (R Z3980 u8 8) u72 72),(R Z7733 u98 98),Z558⟩,⟨Z1390,(R (R Z4781 u8 8) u72 72),Z1390,Z1390⟩,⟨(R (R Z2184 u98 98) u108 108),Z5594,(R (R Z2184 u98 98) u108 108),(R (R Z2184 u98 98) u108 108)⟩,⟨(R u113 Z2939 113),Z6794,(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩,⟨⟨Z906,Z4167,Z906,Z906⟩,⟨(R u93 Z1494 93),(R (R (R Z4851 u8 8) u72 72) u103 103),(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u45 Z2332 45),Z5768,(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨(R u44 Z3060 44),Z6948,(R u44 Z3060 44),(R u44 Z3060 44)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3462,Z7243,(R u65 Z115 65)⟩,⟨Z1134,Z4470,Z1134,Z1134⟩,⟨Z1819,Z5253,Z1819,Z1819⟩,⟨(R u49 Z2578 49),Z6158,(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨Z406,Z3689,Z7544,Z406⟩,⟨(R u93 Z1281 93),Z4678,(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z1995,(R Z5413 u84 84),Z1995,Z1995⟩,⟨Z2776,(R Z6550 u98 98),Z2776,Z2776⟩⟩,⟨⟨(R (R u12 Z586 12) u16 16),(R (R Z4003 u8 8) u72 72),(R (R u12 Z586 12) u16 16),(R (R u12 Z586 12) u16 16)⟩,⟨Z1412,(R (R Z4799 u8 8) u72 72),Z1412,Z1412⟩,⟨Z2232,(R Z5625 u103 103),Z2232,Z2232⟩,⟨Z2978,(R Z6819 u98 98),Z2978,Z2978⟩⟩,⟨⟨Z957,Z4226,Z957,Z957⟩,⟨(R u93 Z1529 93),(R (R Z4869 u8 8) u72 72),(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨(R u109 Z2364 109),Z5814,(R u109 Z2364 109),(R u109 Z2364 109)⟩,⟨(R Z3102 u108 108),Z6976,(R Z3102 u108 108),(R Z3102 u108 108)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R u64 Z3277 64),Z7039,(R u65 Z19 65)⟩,⟨Z997,(R (R Z4284 u84 84) u103 103),Z997,Z997⟩,⟨(R u93 Z1590 93),(R (R Z4892 u8 8) u72 72),(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R (R Z2482 u108 108) u128 128),Z5947,(R (R Z2482 u108 108) u128 128),(R (R Z2482 u108 108) u128 128)⟩⟩,⟨⟨Z194,Z3538,Z7332,Z194⟩,⟨(R Z1170 u55 55),Z4534,(R Z1170 u55 55),(R Z1170 u55 55)⟩,⟨Z1850,(R Z5313 u84 84),Z1850,Z1850⟩,⟨Z2649,Z6262,Z2649,Z2649⟩⟩,⟨⟨Z495,Z3793,Z7625,Z495⟩,⟨Z1341,(R (R (R Z4752 u8 8) u72 72) u84 84),Z1341,Z1341⟩,⟨(R Z2055 u8 8),Z5474,(R Z2055 u8 8),(R Z2055 u8 8)⟩,⟨(R u64 Z2851 64),Z6715,(R u64 Z2851 64),(R u64 Z2851 64)⟩⟩,⟨⟨(R Z745 u16 16),(R (R Z4027 u8 8) u72 72),(R Z745 u16 16),(R Z745 u16 16)⟩,⟨(R u12 Z1433 12),(R (R Z4820 u8 8) u72 72),(R u12 Z1433 12),(R u12 Z1433 12)⟩,⟨(R u44 (R u12 Z2255 12) 44),Z5698,(R u44 (R u12 Z2255 12) 44),(R u44 (R u12 Z2255 12) 44)⟩,⟨Z3009,Z6851,Z3009,Z3009⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3326,Z7093,(R u1 Z36 1)⟩,⟨(R u29 Z1057 29),Z4350,(R u29 Z1057 29),(R u29 Z1057 29)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5108,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2513 113),Z6030,(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨Z281,Z3594,Z7493,Z281⟩,⟨Z1201,(R Z4591 u103 103),Z1201,Z1201⟩,⟨(R Z1920 u103 103),(R Z5354 u84 84),(R Z1920 u103 103),(R Z1920 u103 103)⟩,⟨(R Z2679 u84 84),Z6394,(R Z2679 u84 84),(R Z2679 u84 84)⟩⟩,⟨⟨(R u12 Z522 12),Z3861,(R Z7692 u98 98),(R u12 Z522 12)⟩,⟨Z1360,(R (R Z4769 u8 8) u72 72),Z1360,Z1360⟩,⟨(R u109 Z2122 109),Z5545,(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨Z2879,Z6743,Z2879,Z2879⟩⟩,⟨⟨(R u80 (R Z827 u72 72) 80),(R Z4127 u84 84),(R u80 (R Z827 u72 72) 80),(R u80 (R Z827 u72 72) 80)⟩,⟨(R u29 Z1476 29),(R (R Z4838 u8 8) u72 72),(R u29 Z1476 29),(R u29 Z1476 29)⟩,⟨(R u109 Z2315 109),(R Z5730 u103 103),(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨(R u127 Z3037 127),Z6901,(R u127 Z3037 127),(R u127 Z3037 127)⟩⟩⟩,⟨⟨⟨(R Z87 u98 98),Z3384,Z7204,(R Z87 u98 98)⟩,⟨Z1116,Z4414,Z1116,Z1116⟩,⟨Z1783,(R Z5193 u84 84),Z1783,Z1783⟩,⟨(R u49 Z2530 49),Z6107,(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨(R Z322 u8 8),Z3647,(R Z7522 u98 98),(R Z322 u8 8)⟩,⟨Z1242,(R Z4642 u103 103),Z1242,Z1242⟩,⟨(R Z1971 u98 98),(R Z5386 u84 84),(R Z1971 u98 98),(R Z1971 u98 98)⟩,⟨Z2754,Z6474,Z2754,Z2754⟩⟩,⟨⟨(R Z562 u76 76),(R (R (R Z3988 u8 8) u72 72) u84 84),(R Z7742 u98 98),(R Z562 u76 76)⟩,⟨Z1394,(R (R (R Z4786 u8 8) u72 72) u84 84),Z1394,Z1394⟩,⟨(R (R Z2188 u98 98) u108 108),Z5601,(R (R Z2188 u98 98) u108 108),(R (R Z2188 u98 98) u108 108)⟩,⟨Z2958,Z6798,Z2958,Z2958⟩⟩,⟨⟨Z927,Z4182,Z927,Z927⟩,⟨(R u29 Z1501 29),(R (R Z4855 u8 8) u72 72),(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u45 Z2336 45),Z5775,(R u45 Z2336 45),(R u45 Z2336 45)⟩,⟨(R u44 Z3066 44),Z6953,(R u44 Z3066 44),(R u44 Z3066 44)⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3467,Z7266,(R u65 Z125 65)⟩,⟨Z1138,Z4491,Z1138,Z1138⟩,⟨(R u44 Z1823 44),Z5266,(R u44 Z1823 44),(R u44 Z1823 44)⟩,⟨(R u49 Z2591 49),Z6182,(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨(R u65 Z440 65),Z3715,Z7569,(R u65 Z440 65)⟩,⟨(R u93 Z1293 93),Z4684,(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨(R Z2001 u55 55),Z5433,(R Z2001 u55 55),(R Z2001 u55 55)⟩,⟨Z2780,Z6578,Z2780,Z2780⟩⟩,⟨⟨(R u109 (R u93 Z654 93) 109),(R (R Z4008 u8 8) u72 72),(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨(R u12 Z1416 12),(R (R Z4803 u8 8) u72 72),(R u12 Z1416 12),(R u12 Z1416 12)⟩,⟨(R Z2238 u108 108),Z5636,(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨Z2984,Z6824,Z2984,Z2984⟩⟩,⟨⟨Z962,Z4234,Z962,Z962⟩,⟨(R u93 Z1533 93),(R (R Z4873 u8 8) u72 72),(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u45 Z2384 45),(R Z5825 u103 103),(R u45 Z2384 45),(R u45 Z2384 45)⟩,⟨(R u45 (R u29 Z3124 29) 45),Z6984,(R u45 (R u29 Z3124 29) 45),(R u45 (R u29 Z3124 29) 45)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R u64 Z3281 64),Z7055,(R u65 Z23 65)⟩,⟨Z1001,(R Z4294 u84 84),Z1001,Z1001⟩,⟨(R u127 (R u93 Z1594 93) 127),(R (R Z4898 u8 8) u72 72),(R u127 (R u93 Z1594 93) 127),(R u127 (R u93 Z1594 93) 127)⟩,⟨(R u49 Z2494 49),Z5966,(R u49 Z2494 49),(R u49 Z2494 49)⟩⟩,⟨⟨(R u65 Z227 65),Z3547,Z7338,(R u65 Z227 65)⟩,⟨Z1175,Z4543,Z1175,Z1175⟩,⟨(R (R Z1865 u98 98) u108 108),(R Z5320 u84 84),(R (R Z1865 u98 98) u108 108),(R (R Z1865 u98 98) u108 108)⟩,⟨Z2653,Z6286,Z2653,Z2653⟩⟩,⟨⟨Z505,Z3800,Z7638,Z505⟩,⟨Z1346,(R (R Z4756 u8 8) u72 72),Z1346,Z1346⟩,⟨Z2070,Z5489,Z2070,Z2070⟩,⟨Z2856,(R Z6721 u98 98),Z2856,Z2856⟩⟩,⟨⟨Z750,(R (R Z4032 u8 8) u72 72),Z750,Z750⟩,⟨Z1452,(R (R Z4824 u8 8) u72 72),Z1452,Z1452⟩,⟨(R u44 (R u12 Z2261 12) 44),(R Z5709 u103 103),(R u44 (R u12 Z2261 12) 44),(R u44 (R u12 Z2261 12) 44)⟩,⟨(R Z3022 u63 63),Z6869,(R Z3022 u63 63),(R Z3022 u63 63)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3335,Z7112,(R u1 Z40 1)⟩,⟨(R u93 Z1082 93),Z4362,(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5138,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2517 113),Z6050,(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨Z291,Z3614,Z7501,Z291⟩,⟨Z1206,Z4607,Z1206,Z1206⟩,⟨Z1940,(R Z5366 u84 84),Z1940,Z1940⟩,⟨(R u119 (R u113 Z2708 113) 119),(R Z6410 u98 98),(R u119 (R u113 Z2708 113) 119),(R u119 (R u113 Z2708 113) 119)⟩⟩,⟨⟨Z531,Z3874,Z7702,Z531⟩,⟨Z1380,(R (R Z4773 u8 8) u72 72),Z1380,Z1380⟩,⟨(R u44 Z2147 44),(R Z5563 u103 103),(R u44 Z2147 44),(R u44 Z2147 44)⟩,⟨Z2893,Z6753,Z2893,Z2893⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z4142,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u93 Z1484 93),(R (R Z4842 u8 8) u72 72),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u109 Z2321 109),Z5743,(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨(R u127 Z3044 127),Z6908,(R u127 Z3044 127),(R u127 Z3044 127)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3434,Z7213,(R u1 Z91 1)⟩,⟨Z1120,Z4426,Z1120,Z1120⟩,⟨Z1800,Z5219,Z1800,Z1800⟩,⟨(R u113 Z2550 113),Z6118,(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨Z340,Z3672,(R Z7529 u98 98),Z340⟩,⟨(R Z1251 u72 72),Z4652,(R Z1251 u72 72),(R Z1251 u72 72)⟩,⟨(R Z1975 u98 98),(R Z5397 u84 84),(R Z1975 u98 98),(R Z1975 u98 98)⟩,⟨Z2768,Z6498,Z2768,Z2768⟩⟩,⟨⟨(R u44 (R u12 Z569 12) 44),(R (R Z3994 u8 8) u72 72),Z7770,(R u44 (R u12 Z569 12) 44)⟩,⟨Z1401,(R (R (R Z4790 u8 8) u72 72) u84 84),Z1401,Z1401⟩,⟨(R u44 Z2197 44),Z5606,(R u44 Z2197 44),(R u44 Z2197 44)⟩,⟨Z2965,Z6806,Z2965,Z2965⟩⟩,⟨⟨(R Z932 u84 84),Z4196,(R Z932 u84 84),(R Z932 u84 84)⟩,⟨(R u29 Z1505 29),(R (R (R Z4860 u8 8) u72 72) u103 103),(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u109 Z2356 109),Z5786,(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨(R u44 Z3072 44),Z6959,(R u44 Z3072 44),(R u44 Z3072 44)⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3493,Z7307,(R u65 Z129 65)⟩,⟨Z1144,Z4507,Z1144,Z1144⟩,⟨(R u44 Z1827 44),Z5271,(R u44 Z1827 44),(R u44 Z1827 44)⟩,⟨(R u113 Z2605 113),Z6198,(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨(R u65 Z452 65),Z3729,Z7575,(R u65 Z452 65)⟩,⟨Z1321,Z4698,Z1321,Z1321⟩,⟨Z2031,Z5454,Z2031,Z2031⟩,⟨Z2784,Z6606,Z2784,Z2784⟩⟩,⟨⟨Z671,(R (R Z4012 u8 8) u72 72),Z671,Z671⟩,⟨Z1420,(R (R Z4807 u8 8) u72 72),Z1420,Z1420⟩,⟨(R u44 Z2243 44),Z5648,(R u44 Z2243 44),(R u44 Z2243 44)⟩,⟨Z2988,Z6831,Z2988,Z2988⟩⟩,⟨⟨(R Z983 u84 84),Z4247,(R Z983 u84 84),(R Z983 u84 84)⟩,⟨Z1552,(R (R (R Z4878 u8 8) u72 72) u103 103),Z1552,Z1552⟩,⟨(R u45 Z2397 45),Z5840,(R u45 Z2397 45),(R u45 Z2397 45)⟩,⟨(R u64 Z3170 64),(R Z6992 u98 98),(R u64 Z3170 64),(R u64 Z3170 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R u64 (R Z3285 u63 63) 64),Z7083,(R u65 Z27 65)⟩,⟨Z1005,Z4316,Z1005,Z1005⟩,⟨(R Z1627 u16 16),(R Z5073 u84 84),(R Z1627 u16 16),(R Z1627 u16 16)⟩,⟨(R u49 Z2505 49),Z5986,(R u49 Z2505 49),(R u49 Z2505 49)⟩⟩,⟨⟨Z247,Z3566,Z7350,Z247⟩,⟨Z1180,Z4553,Z1180,Z1180⟩,⟨(R Z1869 u108 108),(R Z5336 u84 84),(R Z1869 u108 108),(R Z1869 u108 108)⟩,⟨Z2665,(R Z6362 u98 98),Z2665,Z2665⟩⟩,⟨⟨(R Z509 u76 76),Z3843,(R Z7646 u98 98),(R Z509 u76 76)⟩,⟨Z1350,(R (R (R Z4760 u8 8) u72 72) u103 103),Z1350,Z1350⟩,⟨(R (R Z2080 u72 72) u103 103),Z5504,(R (R Z2080 u72 72) u103 103),(R (R Z2080 u72 72) u103 103)⟩,⟨(R u64 Z2860 64),Z6726,(R u64 Z2860 64),(R u64 Z2860 64)⟩⟩,⟨⟨Z776,(R (R Z4038 u8 8) u72 72),Z776,Z776⟩,⟨(R (R Z1463 u76 76) u84 84),(R (R Z4829 u8 8) u72 72),(R (R Z1463 u76 76) u84 84),(R (R Z1463 u76 76) u84 84)⟩,⟨(R u45 Z2299 45),Z5718,(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨Z3028,Z6884,Z3028,Z3028⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3352,Z7160,(R u1 Z44 1)⟩,⟨Z1096,Z4378,Z1096,Z1096⟩,⟨Z1733,Z5150,Z1733,Z1733⟩,⟨(R u113 Z2521 113),Z6066,(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨(R Z295 u72 72),Z3632,Z7507,(R Z295 u72 72)⟩,⟨Z1214,(R Z4623 u103 103),Z1214,Z1214⟩,⟨Z1947,(R Z5373 u84 84),Z1947,Z1947⟩,⟨(R u119 (R u113 Z2720 113) 119),Z6430,(R u119 (R u113 Z2720 113) 119),(R u119 (R u113 Z2720 113) 119)⟩⟩,⟨⟨Z554,Z3881,Z7718,Z554⟩,⟨Z1384,(R (R Z4777 u8 8) u72 72),Z1384,Z1384⟩,⟨Z2156,Z5581,Z2156,Z2156⟩,⟨(R u113 Z2927 113),Z6773,(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z4155,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u93 Z1489 93),(R (R Z4846 u8 8) u72 72),(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R (R u109 Z2328 109) u125 125),Z5748,(R (R u109 Z2328 109) u125 125),(R (R u109 Z2328 109) u125 125)⟩,⟨Z3054,Z6919,Z3054,Z3054⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3455,Z7229,(R u1 Z101 1)⟩,⟨Z1125,Z4454,Z1125,Z1125⟩,⟨(R Z1814 u103 103),Z5245,(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨(R u113 Z2557 113),Z6134,(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨(R (R Z349 u72 72) u103 103),Z3679,Z7537,(R (R Z349 u72 72) u103 103)⟩,⟨(R u29 Z1255 29),Z4664,(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z1982,(R Z5403 u84 84),Z1982,Z1982⟩,⟨Z2772,(R Z6534 u98 98),Z2772,Z2772⟩⟩,⟨⟨(R u12 Z579 12),(R (R Z3999 u8 8) u72 72),Z7810,(R u12 Z579 12)⟩,⟨Z1408,(R (R (R Z4794 u8 8) u72 72) u84 84),Z1408,Z1408⟩,⟨Z2209,Z5613,Z2209,Z2209⟩,⟨Z2972,Z6812,Z2972,Z2972⟩⟩,⟨⟨Z942,Z4206,Z942,Z942⟩,⟨(R u29 Z1509 29),(R (R Z4864 u8 8) u72 72),(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u109 Z2360 109),Z5799,(R u109 Z2360 109),(R u109 Z2360 109)⟩,⟨Z3093,Z6966,Z3093,Z3093⟩⟩⟩,⟨⟨⟨(R u12 Z161 12),Z3500,Z7311,(R u12 Z161 12)⟩,⟨Z1148,(R Z4522 u103 103),Z1148,Z1148⟩,⟨Z1831,Z5282,Z1831,Z1831⟩,⟨(R u113 Z2615 113),Z6222,(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨Z466,Z3738,Z7583,Z466⟩,⟨Z1328,Z4710,Z1328,Z1328⟩,⟨Z2036,Z5461,Z2036,Z2036⟩,⟨(R u119 Z2817 119),Z6654,(R u119 Z2817 119),(R u119 Z2817 119)⟩⟩,⟨⟨Z696,(R (R Z4016 u8 8) u72 72),Z696,Z696⟩,⟨Z1424,(R (R Z4811 u8 8) u72 72),Z1424,Z1424⟩,⟨(R u44 Z2247 44),Z5661,(R u44 Z2247 44),(R u44 Z2247 44)⟩,⟨Z2992,(R Z6839 u98 98),Z2992,Z2992⟩⟩,⟨⟨Z988,(R Z4262 u84 84),Z988,Z988⟩,⟨(R u29 Z1556 29),(R (R Z4883 u8 8) u72 72),(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u127 (R u109 Z2420 109) 127),Z5863,(R u127 (R u109 Z2420 109) 127),(R u127 (R u109 Z2420 109) 127)⟩,⟨(R (R Z3206 u125 125) u128 128),Z7003,(R (R Z3206 u125 125) u128 128),(R (R Z3206 u125 125) u128 128)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R u127 (R Z3260 u125 125) 127) u128 128),Z7024,(R u1 Z5 1)⟩,⟨Z994,(R Z4276 u84 84),Z994,Z994⟩,⟨(R u93 Z1581 93),(R (R Z4889 u8 8) u72 72),(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u64 (R u44 Z2452 44) 64),Z5899,(R u64 (R u44 Z2452 44) 64),(R u64 (R u44 Z2452 44) 64)⟩⟩,⟨⟨(R (R Z191 u76 76) u84 84),Z3528,Z7320,(R (R Z191 u76 76) u84 84)⟩,⟨Z1160,Z4530,Z1160,Z1160⟩,⟨(R u44 Z1836 44),Z5307,(R u44 Z1836 44),(R u44 Z1836 44)⟩,⟨Z2646,Z6250,Z2646,Z2646⟩⟩,⟨⟨Z478,Z3765,Z7618,Z478⟩,⟨Z1335,Z4723,Z1335,Z1335⟩,⟨Z2047,Z5468,Z2047,Z2047⟩,⟨(R u127 (R u119 Z2831 119) 127),Z6682,(R u127 (R u119 Z2831 119) 127),(R u127 (R u119 Z2831 119) 127)⟩⟩,⟨⟨Z715,(R (R Z4023 u8 8) u72 72),Z715,Z715⟩,⟨(R u12 Z1429 12),(R (R Z4817 u8 8) u72 72),(R u12 Z1429 12),(R u12 Z1429 12)⟩,⟨(R u44 (R u12 Z2252 12) 44),(R Z5680 u103 103),(R u44 (R u12 Z2252 12) 44),(R u44 (R u12 Z2252 12) 44)⟩,⟨Z2997,(R Z6846 u98 98),Z2997,Z2997⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3319,Z7089,(R u65 Z32 65)⟩,⟨Z1042,Z4336,Z1042,Z1042⟩,⟨(R u80 Z1646 80),Z5092,(R u80 Z1646 80),(R u80 Z1646 80)⟩,⟨(R u113 Z2510 113),Z6010,(R u113 Z2510 113),(R u113 Z2510 113)⟩⟩,⟨⟨(R Z269 u8 8),Z3577,Z7490,(R Z269 u8 8)⟩,⟨(R u119 Z1192 119),Z4563,(R u119 Z1192 119),(R u119 Z1192 119)⟩,⟨(R u45 Z1886 45),(R Z5349 u84 84),(R u45 Z1886 45),(R u45 Z1886 45)⟩,⟨(R Z2676 u84 84),Z6378,(R Z2676 u84 84),(R Z2676 u84 84)⟩⟩,⟨⟨(R u12 Z516 12),Z3855,(R Z7688 u98 98),(R u12 Z516 12)⟩,⟨Z1357,(R (R Z4765 u8 8) u72 72),Z1357,Z1357⟩,⟨(R u109 Z2110 109),Z5538,(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨(R u119 Z2873 119),Z6737,(R u119 Z2873 119),(R u119 Z2873 119)⟩⟩,⟨⟨(R u80 (R (R Z824 u72 72) u76 76) 80),(R (R Z4044 u8 8) u72 72),(R u80 (R (R Z824 u72 72) u76 76) 80),(R u80 (R (R Z824 u72 72) u76 76) 80)⟩,⟨(R u29 Z1472 29),(R (R Z4834 u8 8) u72 72),(R u29 Z1472 29),(R u29 Z1472 29)⟩,⟨(R u45 Z2312 45),(R Z5725 u103 103),(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨Z3033,(R Z6891 u98 98),Z3033,Z3033⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3373,Z7177,(R u65 Z66 65)⟩,⟨Z1111,Z4395,Z1111,Z1111⟩,⟨Z1765,Z5174,Z1765,Z1765⟩,⟨(R u49 Z2526 49),Z6094,(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨Z300,Z3642,Z7516,Z300⟩,⟨Z1229,(R Z4632 u103 103),Z1229,Z1229⟩,⟨Z1960,(R Z5378 u84 84),Z1960,Z1960⟩,⟨Z2748,Z6458,Z2748,Z2748⟩⟩,⟨⟨(R Z559 u76 76),(R (R Z3982 u8 8) u72 72),(R Z7735 u98 98),(R Z559 u76 76)⟩,⟨Z1391,(R (R Z4782 u8 8) u72 72),Z1391,Z1391⟩,⟨(R Z2185 u108 108),Z5595,(R Z2185 u108 108),(R Z2185 u108 108)⟩,⟨(R Z2942 u125 125),Z6795,(R Z2942 u125 125),(R Z2942 u125 125)⟩⟩,⟨⟨Z907,Z4174,Z907,Z907⟩,⟨(R u93 Z1496 93),(R (R Z4852 u8 8) u72 72),(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u45 Z2333 45),Z5769,(R u45 Z2333 45),(R u45 Z2333 45)⟩,⟨(R u64 Z3063 64),(R Z6949 u98 98),(R u64 Z3063 64),(R u64 Z3063 64)⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3463,Z7245,(R u65 Z116 65)⟩,⟨Z1135,Z4471,Z1135,Z1135⟩,⟨(R u44 Z1820 44),Z5258,(R u44 Z1820 44),(R u44 Z1820 44)⟩,⟨(R u49 Z2579 49),Z6162,(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨(R u1 Z408 1),Z3690,Z7555,(R u1 Z408 1)⟩,⟨(R u93 Z1286 93),Z4679,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R Z1998 u55 55),(R Z5415 u84 84),(R Z1998 u55 55),(R Z1998 u55 55)⟩,⟨Z2777,(R Z6558 u98 98),Z2777,Z2777⟩⟩,⟨⟨Z618,(R (R Z4004 u8 8) u72 72),Z618,Z618⟩,⟨Z1413,(R (R Z4800 u8 8) u72 72),Z1413,Z1413⟩,⟨Z2235,Z5632,Z2235,Z2235⟩,⟨Z2979,Z6820,Z2979,Z2979⟩⟩,⟨⟨Z958,Z4227,Z958,Z958⟩,⟨(R u93 Z1530 93),(R (R Z4870 u8 8) u72 72),(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨(R u109 Z2365 109),(R Z5819 u103 103),(R u109 Z2365 109),(R u109 Z2365 109)⟩,⟨(R (R Z3103 u108 108) u128 128),Z6977,(R (R Z3103 u108 108) u128 128),(R (R Z3103 u108 108) u128 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R u64 Z3278 64),Z7042,(R u65 Z20 65)⟩,⟨Z998,(R Z4286 u84 84),Z998,Z998⟩,⟨(R u93 Z1591 93),(R (R Z4894 u8 8) u72 72),(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u49 Z2490 49),Z5954,(R u49 Z2490 49),(R u49 Z2490 49)⟩⟩,⟨⟨(R u1 Z195 1),Z3540,(R Z7333 u98 98),(R u1 Z195 1)⟩,⟨(R Z1171 u55 55),Z4538,(R Z1171 u55 55),(R Z1171 u55 55)⟩,⟨Z1851,(R Z5316 u84 84),Z1851,Z1851⟩,⟨Z2650,Z6270,Z2650,Z2650⟩⟩,⟨⟨Z502,Z3794,(R Z7633 u98 98),Z502⟩,⟨Z1342,(R (R Z4753 u8 8) u72 72),Z1342,Z1342⟩,⟨(R Z2056 u8 8),Z5476,(R Z2056 u8 8),(R Z2056 u8 8)⟩,⟨Z2853,Z6718,Z2853,Z2853⟩⟩,⟨⟨(R Z746 u16 16),(R (R Z4028 u8 8) u72 72),(R Z746 u16 16),(R Z746 u16 16)⟩,⟨Z1440,(R (R Z4821 u8 8) u72 72),Z1440,Z1440⟩,⟨(R u44 (R u12 Z2257 12) 44),Z5702,(R u44 (R u12 Z2257 12) 44),(R u44 (R u12 Z2257 12) 44)⟩,⟨Z3015,Z6853,Z3015,Z3015⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3327,Z7095,(R u1 Z37 1)⟩,⟨(R u93 Z1070 93),Z4354,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5112,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2514 113),Z6034,(R u113 Z2514 113),(R u113 Z2514 113)⟩⟩,⟨⟨Z282,Z3595,Z7495,Z282⟩,⟨Z1202,Z4595,Z1202,Z1202⟩,⟨Z1924,(R Z5359 u84 84),Z1924,Z1924⟩,⟨(R Z2680 u84 84),Z6402,(R Z2680 u84 84),(R Z2680 u84 84)⟩⟩,⟨⟨Z524,Z3866,(R Z7694 u98 98),Z524⟩,⟨Z1362,(R (R Z4770 u8 8) u72 72),Z1362,Z1362⟩,⟨Z2133,Z5552,Z2133,Z2133⟩,⟨Z2882,Z6745,Z2882,Z2882⟩⟩,⟨⟨(R u80 (R (R Z828 u72 72) u76 76) 80),Z4130,(R u80 (R (R Z828 u72 72) u76 76) 80),(R u80 (R (R Z828 u72 72) u76 76) 80)⟩,⟨(R u29 Z1477 29),(R (R Z4839 u8 8) u72 72),(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u109 Z2317 109),Z5734,(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨(R u127 Z3038 127),Z6903,(R u127 Z3038 127),(R u127 Z3038 127)⟩⟩⟩,⟨⟨⟨Z88,Z3385,Z7206,Z88⟩,⟨Z1117,Z4415,Z1117,Z1117⟩,⟨Z1787,(R Z5204 u84 84),Z1787,Z1787⟩,⟨(R u49 Z2531 49),Z6113,(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨(R Z323 u8 8),Z3649,(R Z7523 u98 98),(R Z323 u8 8)⟩,⟨(R (R Z1248 u72 72) u84 84),(R Z4643 u103 103),(R (R Z1248 u72 72) u84 84),(R (R Z1248 u72 72) u84 84)⟩,⟨(R Z1972 u98 98),(R Z5388 u84 84),(R Z1972 u98 98),(R Z1972 u98 98)⟩,⟨Z2762,Z6482,Z2762,Z2762⟩⟩,⟨⟨(R Z563 u76 76),(R (R Z3990 u8 8) u72 72),(R Z7743 u98 98),(R Z563 u76 76)⟩,⟨Z1395,(R (R (R Z4787 u8 8) u72 72) u84 84),Z1395,Z1395⟩,⟨Z2189,Z5603,Z2189,Z2189⟩,⟨Z2959,Z6800,Z2959,Z2959⟩⟩,⟨⟨Z928,Z4183,Z928,Z928⟩,⟨(R u29 Z1502 29),(R (R Z4856 u8 8) u72 72),(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u45 Z2337 45),Z5777,(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨(R u64 (R u44 Z3069 44) 64),Z6954,(R u64 (R u44 Z3069 44) 64),(R u64 (R u44 Z3069 44) 64)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3488,Z7267,(R u65 Z126 65)⟩,⟨Z1140,Z4494,Z1140,Z1140⟩,⟨Z1824,Z5268,Z1824,Z1824⟩,⟨(R u119 (R u113 Z2602 113) 119),Z6186,(R u119 (R u113 Z2602 113) 119),(R u119 (R u113 Z2602 113) 119)⟩⟩,⟨⟨(R u65 Z441 65),Z3718,Z7570,(R u65 Z441 65)⟩,⟨Z1304,Z4686,Z1304,Z1304⟩,⟨(R Z2002 u55 55),Z5434,(R Z2002 u55 55),(R Z2002 u55 55)⟩,⟨Z2781,Z6582,Z2781,Z2781⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),(R (R Z4009 u8 8) u72 72),(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨Z1417,(R (R Z4804 u8 8) u72 72),Z1417,Z1417⟩,⟨(R Z2239 u108 108),Z5639,(R Z2239 u108 108),(R Z2239 u108 108)⟩,⟨Z2985,Z6826,Z2985,Z2985⟩⟩,⟨⟨Z979,Z4239,Z979,Z979⟩,⟨(R u93 Z1534 93),(R (R Z4874 u8 8) u72 72),(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R u45 Z2386 45),(R Z5832 u103 103),(R u45 Z2386 45),(R u45 Z2386 45)⟩,⟨(R u45 (R u29 Z3125 29) 45),Z6986,(R u45 (R u29 Z3125 29) 45),(R u45 (R u29 Z3125 29) 45)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R u64 Z3282 64),Z7056,(R u65 Z24 65)⟩,⟨Z1002,(R Z4298 u84 84),Z1002,Z1002⟩,⟨(R u127 (R u93 Z1595 93) 127),(R (R Z4899 u8 8) u72 72),(R u127 (R u93 Z1595 93) 127),(R u127 (R u93 Z1595 93) 127)⟩,⟨(R u49 Z2496 49),Z5974,(R u49 Z2496 49),(R u49 Z2496 49)⟩⟩,⟨⟨(R u65 Z232 65),Z3550,Z7340,(R u65 Z232 65)⟩,⟨Z1177,Z4544,Z1177,Z1177⟩,⟨(R (R Z1866 u98 98) u108 108),(R Z5323 u84 84),(R (R Z1866 u98 98) u108 108),(R (R Z1866 u98 98) u108 108)⟩,⟨Z2654,Z6350,Z2654,Z2654⟩⟩,⟨⟨(R Z506 u76 76),Z3808,Z7640,(R Z506 u76 76)⟩,⟨Z1347,(R (R Z4757 u8 8) u72 72),Z1347,Z1347⟩,⟨Z2073,Z5490,Z2073,Z2073⟩,⟨(R u64 Z2857 64),Z6722,(R u64 Z2857 64),(R u64 Z2857 64)⟩⟩,⟨⟨(R u80 Z755 80),(R (R Z4034 u8 8) u72 72),(R u80 Z755 80),(R u80 Z755 80)⟩,⟨(R (R Z1460 u76 76) u84 84),(R (R Z4826 u8 8) u72 72),(R (R Z1460 u76 76) u84 84),(R (R Z1460 u76 76) u84 84)⟩,⟨(R u44 (R u12 Z2262 12) 44),Z5710,(R u44 (R u12 Z2262 12) 44),(R u44 (R u12 Z2262 12) 44)⟩,⟨Z3023,Z6872,Z3023,Z3023⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3337,Z7122,(R u1 Z41 1)⟩,⟨(R u93 Z1083 93),Z4370,(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5141,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2518 113),Z6054,(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨Z292,Z3615,Z7503,Z292⟩,⟨Z1208,Z4608,Z1208,Z1208⟩,⟨Z1943,(R Z5369 u84 84),Z1943,Z1943⟩,⟨(R u113 Z2713 113),Z6414,(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨Z538,Z3875,Z7706,Z538⟩,⟨Z1381,(R (R Z4774 u8 8) u72 72),Z1381,Z1381⟩,⟨(R u44 Z2150 44),Z5568,(R u44 Z2150 44),(R u44 Z2150 44)⟩,⟨(R u49 Z2895 49),Z6767,(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z4143,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u93 Z1485 93),(R (R Z4843 u8 8) u72 72),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u109 Z2322 109),Z5744,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3049,Z6909,Z3049,Z3049⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3451,Z7215,(R u1 Z92 1)⟩,⟨Z1121,Z4435,Z1121,Z1121⟩,⟨Z1811,Z5228,Z1811,Z1811⟩,⟨(R u113 Z2552 113),Z6122,(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨Z343,Z3674,Z7531,Z343⟩,⟨(R (R Z1252 u72 72) u84 84),Z4659,(R (R Z1252 u72 72) u84 84),(R (R Z1252 u72 72) u84 84)⟩,⟨(R Z1976 u98 98),(R Z5399 u84 84),(R Z1976 u98 98),(R Z1976 u98 98)⟩,⟨Z2769,Z6502,Z2769,Z2769⟩⟩,⟨⟨(R u12 Z573 12),(R (R Z3995 u8 8) u72 72),Z7771,(R u12 Z573 12)⟩,⟨Z1402,(R (R (R (R Z4791 u8 8) u72 72) u84 84) u103 103),Z1402,Z1402⟩,⟨(R u44 Z2198 44),Z5608,(R u44 Z2198 44),(R u44 Z2198 44)⟩,⟨Z2967,Z6807,Z2967,Z2967⟩⟩,⟨⟨(R Z933 u84 84),Z4199,(R Z933 u84 84),(R Z933 u84 84)⟩,⟨(R u29 Z1506 29),(R (R Z4861 u8 8) u72 72),(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u109 Z2357 109),(R Z5792 u103 103),(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨Z3080,Z6962,Z3080,Z3080⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3495,Z7308,(R u65 Z130 65)⟩,⟨Z1145,Z4514,Z1145,Z1145⟩,⟨Z1828,Z5273,Z1828,Z1828⟩,⟨(R u119 (R u113 Z2612 113) 119),Z6202,(R u119 (R u113 Z2612 113) 119),(R u119 (R u113 Z2612 113) 119)⟩⟩,⟨⟨Z455,Z3733,Z7579,Z455⟩,⟨Z1322,Z4700,Z1322,Z1322⟩,⟨Z2032,Z5457,Z2032,Z2032⟩,⟨Z2785,Z6610,Z2785,Z2785⟩⟩,⟨⟨(R Z692 u16 16),(R (R Z4013 u8 8) u72 72),(R Z692 u16 16),(R Z692 u16 16)⟩,⟨(R u12 Z1421 12),(R (R Z4808 u8 8) u72 72),(R u12 Z1421 12),(R u12 Z1421 12)⟩,⟨(R u44 Z2244 44),Z5650,(R u44 Z2244 44),(R u44 Z2244 44)⟩,⟨Z2989,Z6833,Z2989,Z2989⟩⟩,⟨⟨(R Z984 u84 84),(R Z4254 u84 84),(R Z984 u84 84),(R Z984 u84 84)⟩,⟨Z1553,(R (R (R Z4879 u8 8) u72 72) u103 103),Z1553,Z1553⟩,⟨(R u109 Z2409 109),Z5847,(R u109 Z2409 109),(R u109 Z2409 109)⟩,⟨(R u64 Z3171 64),(R Z6995 u98 98),(R u64 Z3171 64),(R u64 Z3171 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R u64 (R Z3286 u63 63) 64),Z7084,(R u65 Z28 65)⟩,⟨Z1006,Z4318,Z1006,Z1006⟩,⟨(R u80 Z1638 80),(R Z5075 u84 84),(R u80 Z1638 80),(R u80 Z1638 80)⟩,⟨(R u113 Z2506 113),(R Z5990 u98 98),(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨Z255,Z3569,(R Z7357 u98 98),Z255⟩,⟨(R u119 Z1181 119),Z4555,(R u119 Z1181 119),(R u119 Z1181 119)⟩,⟨(R (R Z1870 u98 98) u108 108),(R Z5341 u84 84),(R (R Z1870 u98 98) u108 108),(R (R Z1870 u98 98) u108 108)⟩,⟨Z2666,Z6365,Z2666,Z2666⟩⟩,⟨⟨Z510,Z3847,(R Z7647 u98 98),Z510⟩,⟨Z1353,(R (R Z4761 u8 8) u72 72),Z1353,Z1353⟩,⟨(R (R Z2081 u72 72) u103 103),Z5514,(R (R Z2081 u72 72) u103 103),(R (R Z2081 u72 72) u103 103)⟩,⟨(R u119 Z2867 119),Z6729,(R u119 Z2867 119),(R u119 Z2867 119)⟩⟩,⟨⟨(R u80 Z806 80),(R (R Z4039 u8 8) u72 72),(R u80 Z806 80),(R u80 Z806 80)⟩,⟨(R (R Z1464 u76 76) u84 84),(R (R (R Z4830 u8 8) u72 72) u103 103),(R (R Z1464 u76 76) u84 84),(R (R Z1464 u76 76) u84 84)⟩,⟨(R u45 Z2300 45),Z5720,(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨Z3029,Z6885,Z3029,Z3029⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3353,Z7165,(R u1 Z45 1)⟩,⟨Z1101,Z4379,Z1101,Z1101⟩,⟨Z1734,Z5153,Z1734,Z1734⟩,⟨Z2522,Z6070,Z2522,Z2522⟩⟩,⟨⟨(R Z296 u72 72),Z3633,Z7509,(R Z296 u72 72)⟩,⟨Z1216,(R Z4625 u103 103),Z1216,Z1216⟩,⟨Z1948,(R (R Z5374 u84 84) u103 103),Z1948,Z1948⟩,⟨Z2734,Z6438,Z2734,Z2734⟩⟩,⟨⟨Z555,Z3889,Z7720,Z555⟩,⟨Z1385,(R (R Z4778 u8 8) u72 72),Z1385,Z1385⟩,⟨Z2161,Z5582,Z2161,Z2161⟩,⟨(R u113 Z2928 113),Z6774,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨Z883,(R Z4159 u103 103),Z883,Z883⟩,⟨(R u93 Z1490 93),(R (R Z4847 u8 8) u72 72),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨Z2329,Z5750,Z2329,Z2329⟩,⟨(R u44 Z3055 44),Z6921,(R u44 Z3055 44),(R u44 Z3055 44)⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3456,Z7232,(R u1 Z102 1)⟩,⟨Z1127,Z4458,Z1127,Z1127⟩,⟨Z1815,Z5247,Z1815,Z1815⟩,⟨(R Z2574 u98 98),Z6138,(R Z2574 u98 98),(R Z2574 u98 98)⟩⟩,⟨⟨(R (R Z350 u72 72) u103 103),Z3682,Z7540,(R (R Z350 u72 72) u103 103)⟩,⟨(R u29 Z1260 29),Z4666,(R u29 Z1260 29),(R u29 Z1260 29)⟩,⟨Z1984,(R Z5404 u84 84),Z1984,Z1984⟩,⟨Z2773,(R Z6535 u98 98),Z2773,Z2773⟩⟩,⟨⟨(R u44 (R u12 Z580 12) 44),(R (R Z4000 u8 8) u72 72),Z7835,(R u44 (R u12 Z580 12) 44)⟩,⟨Z1409,(R (R (R Z4795 u8 8) u72 72) u84 84),Z1409,Z1409⟩,⟨Z2215,Z5615,Z2215,Z2215⟩,⟨Z2973,Z6813,Z2973,Z2973⟩⟩,⟨⟨Z943,Z4210,Z943,Z943⟩,⟨(R u29 Z1510 29),(R (R Z4865 u8 8) u72 72),(R u29 Z1510 29),(R u29 Z1510 29)⟩,⟨(R u109 Z2361 109),Z5800,(R u109 Z2361 109),(R u109 Z2361 109)⟩,⟨(R (R Z3099 u108 108) u128 128),Z6971,(R (R Z3099 u108 108) u128 128),(R (R Z3099 u108 108) u128 128)⟩⟩⟩,⟨⟨⟨(R Z164 u8 8),Z3501,Z7312,(R Z164 u8 8)⟩,⟨Z1149,(R Z4523 u103 103),Z1149,Z1149⟩,⟨(R u44 Z1832 44),(R Z5286 u103 103),(R u44 Z1832 44),(R u44 Z1832 44)⟩,⟨(R u113 Z2616 113),Z6226,(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨(R u12 Z471 12),Z3739,Z7585,(R u12 Z471 12)⟩,⟨Z1329,Z4711,Z1329,Z1329⟩,⟨Z2038,Z5464,Z2038,Z2038⟩,⟨(R u127 (R u119 Z2818 119) 127),Z6662,(R u127 (R u119 Z2818 119) 127),(R u127 (R u119 Z2818 119) 127)⟩⟩,⟨⟨(R u80 Z708 80),(R (R (R Z4018 u8 8) u72 72) u103 103),(R u80 Z708 80),(R u80 Z708 80)⟩,⟨(R u12 Z1425 12),(R (R Z4813 u8 8) u72 72),(R u12 Z1425 12),(R u12 Z1425 12)⟩,⟨(R u44 Z2248 44),Z5666,(R u44 Z2248 44),(R u44 Z2248 44)⟩,⟨Z2993,(R Z6840 u98 98),Z2993,Z2993⟩⟩,⟨⟨Z990,(R Z4265 u84 84),Z990,Z990⟩,⟨(R u29 Z1564 29),(R (R Z4884 u8 8) u72 72),(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u109 Z2421 109),Z5864,(R u109 Z2421 109),(R u109 Z2421 109)⟩,⟨(R (R Z3207 u125 125) u128 128),Z7004,(R (R Z3207 u125 125) u128 128),(R (R Z3207 u125 125) u128 128)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),(R u64 Z3275 64),Z7029,(R u1 Z8 1)⟩,⟨Z995,(R Z4278 u84 84),Z995,Z995⟩,⟨(R u93 Z1582 93),(R (R Z4890 u8 8) u72 72),(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u80 Z2470 80),Z5907,(R u80 Z2470 80),(R u80 Z2470 80)⟩⟩,⟨⟨(R (R (R Z192 u72 72) u76 76) u84 84),Z3531,Z7321,(R (R (R Z192 u72 72) u76 76) u84 84)⟩,⟨Z1165,Z4531,Z1165,Z1165⟩,⟨Z1837,Z5308,Z1837,Z1837⟩,⟨Z2647,(R Z6254 u98 98),Z2647,Z2647⟩⟩,⟨⟨Z491,Z3767,Z7620,Z491⟩,⟨Z1336,Z4724,Z1336,Z1336⟩,⟨(R Z2052 u8 8),Z5469,(R Z2052 u8 8),(R Z2052 u8 8)⟩,⟨(R u119 (R Z2836 u103 103) 119),Z6683,(R u119 (R Z2836 u103 103) 119),(R u119 (R Z2836 u103 103) 119)⟩⟩,⟨⟨Z722,(R (R Z4024 u8 8) u72 72),Z722,Z722⟩,⟨(R u12 Z1430 12),(R (R (R Z4818 u8 8) u72 72) u103 103),(R u12 Z1430 12),(R u12 Z1430 12)⟩,⟨(R u44 Z2253 44),Z5689,(R u44 Z2253 44),(R u44 Z2253 44)⟩,⟨Z2998,Z6848,Z2998,Z2998⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3320,Z7090,(R u65 Z34 65)⟩,⟨(R u29 Z1044 29),(R Z4338 u103 103),(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨(R u80 Z1649 80),Z5093,(R u80 Z1649 80),(R u80 Z1649 80)⟩,⟨(R u113 Z2511 113),Z6018,(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨(R Z270 u8 8),Z3589,(R Z7491 u98 98),(R Z270 u8 8)⟩,⟨(R u119 Z1193 119),Z4575,(R u119 Z1193 119),(R u119 Z1193 119)⟩,⟨(R u109 Z1905 109),(R Z5350 u84 84),(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨(R Z2677 u84 84),Z6382,(R Z2677 u84 84),(R Z2677 u84 84)⟩⟩,⟨⟨(R u12 Z518 12),Z3856,(R Z7689 u98 98),(R u12 Z518 12)⟩,⟨Z1358,(R (R Z4766 u8 8) u72 72),Z1358,Z1358⟩,⟨(R u109 Z2116 109),Z5539,(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨(R u119 Z2876 119),Z6740,(R u119 Z2876 119),(R u119 Z2876 119)⟩⟩,⟨⟨(R u80 (R (R Z825 u72 72) u76 76) 80),Z4122,(R u80 (R (R Z825 u72 72) u76 76) 80),(R u80 (R (R Z825 u72 72) u76 76) 80)⟩,⟨(R u29 Z1473 29),(R (R Z4835 u8 8) u72 72),(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u109 Z2313 109),(R Z5728 u103 103),(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z3034,Z6892,Z3034,Z3034⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3375,Z7202,(R u65 Z67 65)⟩,⟨Z1112,Z4402,Z1112,Z1112⟩,⟨Z1770,Z5176,Z1770,Z1770⟩,⟨(R u49 Z2528 49),Z6102,(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨Z320,Z3644,Z7517,Z320⟩,⟨Z1231,(R Z4635 u103 103),Z1231,Z1231⟩,⟨Z1964,(R Z5380 u84 84),Z1964,Z1964⟩,⟨Z2749,Z6462,Z2749,Z2749⟩⟩,⟨⟨(R Z560 u76 76),(R (R Z3983 u8 8) u72 72),(R Z7736 u98 98),(R Z560 u76 76)⟩,⟨Z1392,(R (R (R Z4784 u8 8) u72 72) u84 84),Z1392,Z1392⟩,⟨(R (R Z2186 u98 98) u108 108),Z5598,(R (R Z2186 u98 98) u108 108),(R (R Z2186 u98 98) u108 108)⟩,⟨Z2946,(R Z6796 u98 98),Z2946,Z2946⟩⟩,⟨⟨Z908,Z4178,Z908,Z908⟩,⟨(R (R u93 Z1499 93) u125 125),(R (R Z4853 u8 8) u72 72),(R (R u93 Z1499 93) u125 125),(R (R u93 Z1499 93) u125 125)⟩,⟨(R u45 Z2334 45),Z5770,(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨(R u64 (R u44 Z3064 44) 64),Z6950,(R u64 (R u44 Z3064 44) 64),(R u64 (R u44 Z3064 44) 64)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3464,Z7246,(R u65 Z117 65)⟩,⟨Z1136,Z4487,Z1136,Z1136⟩,⟨Z1821,Z5264,Z1821,Z1821⟩,⟨(R u49 Z2589 49),Z6170,(R u49 Z2589 49),(R u49 Z2589 49)⟩⟩,⟨⟨(R u1 Z421 1),Z3691,Z7559,(R u1 Z421 1)⟩,⟨(R u93 Z1287 93),Z4680,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z1999,(R Z5423 u103 103),Z1999,Z1999⟩,⟨Z2778,(R Z6562 u98 98),Z2778,Z2778⟩⟩,⟨⟨(R u45 (R u29 Z628 29) 45),(R (R Z4006 u8 8) u72 72),(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨Z1414,(R (R Z4801 u8 8) u72 72),Z1414,Z1414⟩,⟨(R Z2236 u108 108),Z5633,(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨Z2982,Z6821,Z2982,Z2982⟩⟩,⟨⟨Z959,Z4230,Z959,Z959⟩,⟨(R u93 Z1531 93),(R (R Z4871 u8 8) u72 72),(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨Z2382,(R Z5820 u103 103),Z2382,Z2382⟩,⟨(R (R Z3104 u108 108) u128 128),Z6979,(R (R Z3104 u108 108) u128 128),(R (R Z3104 u108 108) u128 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R u64 Z3279 64),Z7050,(R u65 Z21 65)⟩,⟨Z999,(R Z4288 u84 84),Z999,Z999⟩,⟨(R u127 (R u93 Z1592 93) 127),(R (R Z4895 u8 8) u72 72),(R u127 (R u93 Z1592 93) 127),(R u127 (R u93 Z1592 93) 127)⟩,⟨(R u49 Z2492 49),Z5958,(R u49 Z2492 49),(R u49 Z2492 49)⟩⟩,⟨⟨(R u65 Z221 65),Z3542,Z7334,(R u65 Z221 65)⟩,⟨(R Z1172 u55 55),Z4539,(R Z1172 u55 55),(R Z1172 u55 55)⟩,⟨Z1854,(R Z5317 u84 84),Z1854,Z1854⟩,⟨Z2651,Z6274,Z2651,Z2651⟩⟩,⟨⟨Z503,Z3795,Z7634,Z503⟩,⟨Z1344,(R (R Z4754 u8 8) u72 72),Z1344,Z1344⟩,⟨Z2067,Z5479,Z2067,Z2067⟩,⟨(R u64 Z2854 64),Z6719,(R u64 Z2854 64),(R u64 Z2854 64)⟩⟩,⟨⟨(R Z747 u16 16),(R (R Z4030 u8 8) u72 72),(R Z747 u16 16),(R Z747 u16 16)⟩,⟨Z1443,(R (R Z4822 u8 8) u72 72),Z1443,Z1443⟩,⟨(R u44 (R u12 Z2258 12) 44),Z5705,(R u44 (R u12 Z2258 12) 44),(R u44 (R u12 Z2258 12) 44)⟩,⟨(R Z3020 u63 63),Z6857,(R Z3020 u63 63),(R Z3020 u63 63)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3328,Z7096,(R u1 Z38 1)⟩,⟨(R u93 Z1076 93),Z4358,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5117,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2515 113),Z6038,(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨Z283,Z3596,Z7496,Z283⟩,⟨Z1203,Z4604,Z1203,Z1203⟩,⟨Z1936,(R Z5360 u84 84),Z1936,Z1936⟩,⟨Z2681,Z6406,Z2681,Z2681⟩⟩,⟨⟨Z525,Z3868,Z7699,Z525⟩,⟨Z1368,(R (R Z4771 u8 8) u72 72),Z1368,Z1368⟩,⟨Z2136,Z5556,Z2136,Z2136⟩,⟨Z2885,Z6748,Z2885,Z2885⟩⟩,⟨⟨(R u80 (R (R Z829 u72 72) u76 76) 80),Z4134,(R u80 (R (R Z829 u72 72) u76 76) 80),(R u80 (R (R Z829 u72 72) u76 76) 80)⟩,⟨(R u29 Z1479 29),(R (R Z4840 u8 8) u72 72),(R u29 Z1479 29),(R u29 Z1479 29)⟩,⟨(R u109 Z2318 109),Z5735,(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨(R u127 Z3042 127),Z6906,(R u127 Z3042 127),(R u127 Z3042 127)⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3427,Z7207,(R u1 Z89 1)⟩,⟨Z1118,Z4416,Z1118,Z1118⟩,⟨Z1788,Z5212,Z1788,Z1788⟩,⟨(R u49 Z2532 49),Z6114,(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨(R Z324 u8 8),Z3651,(R Z7526 u98 98),(R Z324 u8 8)⟩,⟨(R Z1249 u84 84),Z4650,(R Z1249 u84 84),(R Z1249 u84 84)⟩,⟨(R Z1973 u98 98),(R (R Z5392 u84 84) u103 103),(R Z1973 u98 98),(R Z1973 u98 98)⟩,⟨Z2763,Z6486,Z2763,Z2763⟩⟩,⟨⟨Z564,(R (R Z3991 u8 8) u72 72),(R Z7754 u98 98),Z564⟩,⟨Z1396,(R (R (R Z4788 u8 8) u72 72) u84 84),Z1396,Z1396⟩,⟨(R u44 Z2191 44),Z5604,(R u44 Z2191 44),(R u44 Z2191 44)⟩,⟨Z2962,Z6801,Z2962,Z2962⟩⟩,⟨⟨(R Z930 u84 84),(R Z4190 u84 84),(R Z930 u84 84),(R Z930 u84 84)⟩,⟨(R u29 Z1503 29),(R (R Z4857 u8 8) u72 72),(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R u45 Z2338 45),Z5783,(R u45 Z2338 45),(R u45 Z2338 45)⟩,⟨(R u64 Z3070 64),Z6956,(R u64 Z3070 64),(R u64 Z3070 64)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3489,Z7280,(R u65 Z127 65)⟩,⟨Z1142,Z4498,Z1142,Z1142⟩,⟨Z1825,(R Z5269 u103 103),Z1825,Z1825⟩,⟨(R u113 Z2603 113),Z6190,(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨(R u65 Z446 65),Z3719,Z7572,(R u65 Z446 65)⟩,⟨Z1307,Z4687,Z1307,Z1307⟩,⟨(R Z2003 u55 55),Z5436,(R Z2003 u55 55),(R Z2003 u55 55)⟩,⟨Z2782,Z6590,Z2782,Z2782⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),(R (R Z4010 u8 8) u72 72),(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨Z1418,(R (R (R Z4805 u8 8) u72 72) u103 103),Z1418,Z1418⟩,⟨(R Z2240 u108 108),Z5643,(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨Z2986,(R Z6829 u98 98),Z2986,Z2986⟩⟩,⟨⟨Z980,Z4243,Z980,Z980⟩,⟨(R u93 Z1535 93),(R (R (R Z4876 u8 8) u72 72) u103 103),(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u45 Z2393 45),(R Z5833 u103 103),(R u45 Z2393 45),(R u45 Z2393 45)⟩,⟨Z3158,Z6987,Z3158,Z3158⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R u64 Z3283 64),Z7057,(R u65 Z25 65)⟩,⟨Z1003,(R Z4306 u84 84),Z1003,Z1003⟩,⟨Z1606,(R (R Z4901 u8 8) u72 72),Z1606,Z1606⟩,⟨(R u49 Z2497 49),Z5978,(R u49 Z2497 49),(R u49 Z2497 49)⟩⟩,⟨⟨(R u65 Z239 65),Z3563,Z7347,(R u65 Z239 65)⟩,⟨(R u119 Z1178 119),Z4546,(R u119 Z1178 119),(R u119 Z1178 119)⟩,⟨(R Z1867 u98 98),(R Z5325 u84 84),(R Z1867 u98 98),(R Z1867 u98 98)⟩,⟨Z2659,Z6354,Z2659,Z2659⟩⟩,⟨⟨(R Z507 u76 76),Z3823,(R Z7643 u98 98),(R Z507 u76 76)⟩,⟨Z1348,(R (R Z4758 u8 8) u72 72),Z1348,Z1348⟩,⟨(R Z2077 u103 103),Z5499,(R Z2077 u103 103),(R Z2077 u103 103)⟩,⟨(R u64 Z2858 64),Z6723,(R u64 Z2858 64),(R u64 Z2858 64)⟩⟩,⟨⟨(R u80 Z756 80),(R (R Z4035 u8 8) u72 72),(R u80 Z756 80),(R u80 Z756 80)⟩,⟨(R Z1461 u84 84),(R (R Z4827 u8 8) u72 72),(R Z1461 u84 84),(R Z1461 u84 84)⟩,⟨(R u44 Z2263 44),Z5713,(R u44 Z2263 44),(R u44 Z2263 44)⟩,⟨(R Z3024 u63 63),Z6875,(R Z3024 u63 63),(R Z3024 u63 63)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3339,Z7125,(R u1 Z42 1)⟩,⟨Z1091,Z4371,Z1091,Z1091⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5145,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2519 113),Z6058,(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨Z293,Z3616,Z7504,Z293⟩,⟨Z1210,Z4611,Z1210,Z1210⟩,⟨Z1945,(R Z5370 u84 84),Z1945,Z1945⟩,⟨(R u113 Z2714 113),Z6418,(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨Z550,Z3878,Z7707,Z550⟩,⟨Z1382,(R (R Z4775 u8 8) u72 72),Z1382,Z1382⟩,⟨(R u44 Z2151 44),Z5569,(R u44 Z2151 44),(R u44 Z2151 44)⟩,⟨(R u49 Z2901 49),Z6768,(R u49 Z2901 49),(R u49 Z2901 49)⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z4146,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u93 Z1486 93),(R (R Z4844 u8 8) u72 72),(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u109 Z2324 109),Z5745,(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z3052,Z6912,Z3052,Z3052⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3452,Z7216,(R u1 Z99 1)⟩,⟨Z1122,(R Z4439 u103 103),Z1122,Z1122⟩,⟨(R Z1812 u103 103),Z5236,(R Z1812 u103 103),(R Z1812 u103 103)⟩,⟨(R u113 Z2553 113),Z6126,(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨(R Z347 u72 72),Z3675,Z7534,(R Z347 u72 72)⟩,⟨(R (R Z1253 u72 72) u84 84),Z4662,(R (R Z1253 u72 72) u84 84),(R (R Z1253 u72 72) u84 84)⟩,⟨Z1978,(R Z5400 u84 84),Z1978,Z1978⟩,⟨Z2770,Z6510,Z2770,Z2770⟩⟩,⟨⟨(R u44 (R u12 Z574 12) 44),(R (R Z3996 u8 8) u72 72),Z7789,(R u44 (R u12 Z574 12) 44)⟩,⟨Z1406,(R (R (R Z4792 u8 8) u72 72) u84 84),Z1406,Z1406⟩,⟨(R u44 Z2199 44),Z5610,(R u44 Z2199 44),(R u44 Z2199 44)⟩,⟨Z2969,(R Z6808 u98 98),Z2969,Z2969⟩⟩,⟨⟨Z936,Z4202,Z936,Z936⟩,⟨(R u29 Z1507 29),(R (R Z4862 u8 8) u72 72),(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u109 Z2358 109),Z5797,(R u109 Z2358 109),(R u109 Z2358 109)⟩,⟨Z3082,Z6963,Z3082,Z3082⟩⟩⟩,⟨⟨⟨Z139,Z3496,Z7309,Z139⟩,⟨Z1146,Z4518,Z1146,Z1146⟩,⟨(R u44 Z1829 44),Z5275,(R u44 Z1829 44),(R u44 Z1829 44)⟩,⟨(R u119 (R u113 Z2613 113) 119),Z6210,(R u119 (R u113 Z2613 113) 119),(R u119 (R u113 Z2613 113) 119)⟩⟩,⟨⟨Z459,Z3735,Z7580,Z459⟩,⟨Z1323,Z4702,Z1323,Z1323⟩,⟨Z2033,Z5459,Z2033,Z2033⟩,⟨Z2786,Z6618,Z2786,Z2786⟩⟩,⟨⟨(R Z694 u16 16),(R (R Z4014 u8 8) u72 72),(R Z694 u16 16),(R Z694 u16 16)⟩,⟨Z1422,(R (R Z4809 u8 8) u72 72),Z1422,Z1422⟩,⟨(R u44 Z2245 44),Z5659,(R u44 Z2245 44),(R u44 Z2245 44)⟩,⟨Z2990,Z6834,Z2990,Z2990⟩⟩,⟨⟨(R Z985 u84 84),(R Z4255 u84 84),(R Z985 u84 84),(R Z985 u84 84)⟩,⟨(R u29 Z1554 29),(R (R (R Z4880 u8 8) u72 72) u103 103),(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u127 (R u109 Z2411 109) 127),Z5848,(R u127 (R u109 Z2411 109) 127),(R u127 (R u109 Z2411 109) 127)⟩,⟨Z3183,(R Z6996 u98 98),Z3183,Z3183⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R u64 (R Z3289 u63 63) 64),(R Z7085 u98 98),(R u65 Z29 65)⟩,⟨Z1007,Z4326,Z1007,Z1007⟩,⟨(R u80 Z1640 80),(R Z5078 u84 84),(R u80 Z1640 80),(R u80 Z1640 80)⟩,⟨(R u113 Z2507 113),Z5994,(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨Z264,Z3572,Z7383,Z264⟩,⟨(R u119 Z1184 119),Z4556,(R u119 Z1184 119),(R u119 Z1184 119)⟩,⟨Z1871,(R Z5343 u84 84),Z1871,Z1871⟩,⟨Z2668,Z6366,Z2668,Z2668⟩⟩,⟨⟨(R Z511 u76 76),Z3848,Z7661,(R Z511 u76 76)⟩,⟨Z1354,(R (R Z4762 u8 8) u72 72),Z1354,Z1354⟩,⟨(R Z2082 u72 72),Z5522,(R Z2082 u72 72),(R Z2082 u72 72)⟩,⟨(R u119 Z2869 119),Z6734,(R u119 Z2869 119),(R u119 Z2869 119)⟩⟩,⟨⟨(R u80 Z807 80),(R (R Z4040 u8 8) u72 72),(R u80 Z807 80),(R u80 Z807 80)⟩,⟨(R (R Z1465 u76 76) u84 84),(R (R Z4831 u8 8) u72 72),(R (R Z1465 u76 76) u84 84),(R (R Z1465 u76 76) u84 84)⟩,⟨(R u45 Z2303 45),Z5721,(R u45 Z2303 45),(R u45 Z2303 45)⟩,⟨(R u127 Z3030 127),Z6887,(R u127 Z3030 127),(R u127 Z3030 127)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3357,Z7174,(R u65 Z62 65)⟩,⟨Z1107,Z4383,Z1107,Z1107⟩,⟨Z1735,Z5158,Z1735,Z1735⟩,⟨(R u49 Z2523 49),Z6078,(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨(R Z297 u72 72),Z3635,(R Z7512 u98 98),(R Z297 u72 72)⟩,⟨Z1219,(R Z4626 u103 103),Z1219,Z1219⟩,⟨Z1950,(R Z5375 u84 84),Z1950,Z1950⟩,⟨Z2737,Z6442,Z2737,Z2737⟩⟩,⟨⟨Z556,(R (R Z3978 u8 8) u72 72),Z7724,Z556⟩,⟨Z1388,(R (R Z4779 u8 8) u72 72),Z1388,Z1388⟩,⟨Z2172,Z5584,Z2172,Z2172⟩,⟨(R u113 Z2933 113),Z6776,(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨Z894,Z4162,Z894,Z894⟩,⟨(R u93 Z1491 93),(R (R Z4849 u8 8) u72 72),(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u45 Z2330 45),Z5754,(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨(R u64 Z3057 64),Z6946,(R u64 Z3057 64),(R u64 Z3057 64)⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3458,Z7233,(R u1 Z103 1)⟩,⟨Z1132,Z4459,Z1132,Z1132⟩,⟨(R Z1817 u103 103),Z5248,(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨Z2575,Z6146,Z2575,Z2575⟩⟩,⟨⟨(R (R Z351 u72 72) u103 103),Z3684,Z7541,(R (R Z351 u72 72) u103 103)⟩,⟨(R u29 Z1261 29),Z4667,(R u29 Z1261 29),(R u29 Z1261 29)⟩,⟨Z1986,(R Z5408 u84 84),Z1986,Z1986⟩,⟨Z2774,(R Z6538 u98 98),Z2774,Z2774⟩⟩,⟨⟨(R u44 (R u12 Z581 12) 44),(R (R Z4001 u8 8) u72 72),Z7846,(R u44 (R u12 Z581 12) 44)⟩,⟨Z1410,(R (R (R Z4796 u8 8) u72 72) u84 84),Z1410,Z1410⟩,⟨Z2229,Z5618,Z2229,Z2229⟩,⟨Z2975,Z6815,Z2975,Z2975⟩⟩,⟨⟨Z953,Z4211,Z953,Z953⟩,⟨(R u93 Z1527 93),(R (R Z4866 u8 8) u72 72),(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u109 Z2362 109),Z5811,(R u109 Z2362 109),(R u109 Z2362 109)⟩,⟨(R Z3100 u128 128),(R Z6972 u98 98),(R Z3100 u128 128),(R Z3100 u128 128)⟩⟩⟩,⟨⟨⟨(R (R (R Z188 u72 72) u76 76) u84 84),Z3505,Z7314,(R (R (R Z188 u72 72) u76 76) u84 84)⟩,⟨Z1151,Z4526,Z1151,Z1151⟩,⟨(R u44 Z1833 44),Z5294,(R u44 Z1833 44),(R u44 Z1833 44)⟩,⟨(R u113 Z2617 113),Z6238,(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨(R u12 Z472 12),Z3741,Z7599,(R u12 Z472 12)⟩,⟨Z1330,Z4714,Z1330,Z1330⟩,⟨Z2041,(R Z5465 u103 103),Z2041,Z2041⟩,⟨(R u119 Z2820 119),Z6666,(R u119 Z2820 119),(R u119 Z2820 119)⟩⟩,⟨⟨(R u80 Z709 80),(R (R (R Z4019 u8 8) u72 72) u103 103),(R u80 Z709 80),(R u80 Z709 80)⟩,⟨Z1426,(R (R Z4814 u8 8) u72 72),Z1426,Z1426⟩,⟨(R u44 (R u12 Z2249 12) 44),Z5668,(R u44 (R u12 Z2249 12) 44),(R u44 (R u12 Z2249 12) 44)⟩,⟨Z2994,(R Z6842 u98 98),Z2994,Z2994⟩⟩,⟨⟨Z991,(R Z4266 u84 84),Z991,Z991⟩,⟨(R u29 Z1565 29),(R (R Z4885 u8 8) u72 72),(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u127 (R u109 Z2424 109) 127),Z5866,(R u127 (R u109 Z2424 109) 127),(R u127 (R u109 Z2424 109) 127)⟩,⟨(R (R Z3208 u125 125) u128 128),Z7010,(R (R Z3208 u125 125) u128 128),(R (R Z3208 u125 125) u128 128)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),(R u64 Z3276 64),Z7037,(R u1 Z18 1)⟩,⟨Z996,(R Z4280 u84 84),Z996,Z996⟩,⟨(R u127 (R u93 Z1583 93) 127),(R (R Z4891 u8 8) u72 72),(R u127 (R u93 Z1583 93) 127),(R u127 (R u93 Z1583 93) 127)⟩,⟨(R u80 Z2476 80),Z5935,(R u80 Z2476 80),(R u80 Z2476 80)⟩⟩,⟨⟨(R (R (R Z193 u72 72) u76 76) u84 84),Z3533,Z7326,(R (R (R Z193 u72 72) u76 76) u84 84)⟩,⟨Z1169,Z4532,Z1169,Z1169⟩,⟨(R u44 Z1838 44),Z5310,(R u44 Z1838 44),(R u44 Z1838 44)⟩,⟨Z2648,Z6258,Z2648,Z2648⟩⟩,⟨⟨Z492,Z3773,Z7621,Z492⟩,⟨Z1337,(R (R Z4751 u8 8) u72 72),Z1337,Z1337⟩,⟨(R Z2053 u8 8),Z5471,(R Z2053 u8 8),(R Z2053 u8 8)⟩,⟨Z2840,Z6713,Z2840,Z2840⟩⟩,⟨⟨Z724,(R (R Z4026 u8 8) u72 72),Z724,Z724⟩,⟨(R u12 Z1432 12),(R (R Z4819 u8 8) u72 72),(R u12 Z1432 12),(R u12 Z1432 12)⟩,⟨(R u44 Z2254 44),Z5693,(R u44 Z2254 44),(R u44 Z2254 44)⟩,⟨Z2999,Z6850,Z2999,Z2999⟩⟩⟩,⟨⟨⟨Z35,Z3325,Z7092,Z35⟩,⟨(R u29 Z1056 29),(R Z4340 u103 103),(R u29 Z1056 29),(R u29 Z1056 29)⟩,⟨(R Z1654 u128 128),(R Z5107 u103 103),(R Z1654 u128 128),(R Z1654 u128 128)⟩,⟨(R u113 Z2512 113),Z6022,(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨(R Z273 u8 8),Z3591,Z7492,(R Z273 u8 8)⟩,⟨Z1195,Z4579,Z1195,Z1195⟩,⟨(R u109 Z1906 109),(R Z5352 u84 84),(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨(R Z2678 u84 84),Z6390,(R Z2678 u84 84),(R Z2678 u84 84)⟩⟩,⟨⟨(R u12 Z519 12),Z3857,(R Z7691 u98 98),(R u12 Z519 12)⟩,⟨Z1359,(R (R (R Z4768 u8 8) u72 72) u84 84),Z1359,Z1359⟩,⟨(R u109 Z2121 109),Z5540,(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨Z2878,Z6742,Z2878,Z2878⟩⟩,⟨⟨(R u80 (R Z826 u76 76) 80),(R Z4126 u84 84),(R u80 (R Z826 u76 76) 80),(R u80 (R Z826 u76 76) 80)⟩,⟨(R u29 Z1474 29),(R (R Z4836 u8 8) u72 72),(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R u109 Z2314 109),(R Z5729 u103 103),(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z3035,Z6896,Z3035,Z3035⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3382,Z7203,(R u65 Z69 65)⟩,⟨Z1114,Z4407,Z1114,Z1114⟩,⟨Z1782,Z5187,Z1782,Z1782⟩,⟨(R u49 Z2529 49),Z6106,(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨(R Z321 u8 8),Z3645,Z7519,(R Z321 u8 8)⟩,⟨Z1236,(R Z4639 u103 103),Z1236,Z1236⟩,⟨Z1966,(R Z5385 u84 84),Z1966,Z1966⟩,⟨Z2750,Z6470,Z2750,Z2750⟩⟩,⟨⟨(R Z561 u76 76),(R (R (R Z3986 u8 8) u72 72) u84 84),(R Z7738 u98 98),(R Z561 u76 76)⟩,⟨Z1393,(R (R (R Z4785 u8 8) u72 72) u84 84),Z1393,Z1393⟩,⟨(R Z2187 u98 98),Z5599,(R Z2187 u98 98),(R Z2187 u98 98)⟩,⟨Z2953,Z6797,Z2953,Z2953⟩⟩,⟨⟨Z926,Z4179,Z926,Z926⟩,⟨Z1500,(R (R Z4854 u8 8) u72 72),Z1500,Z1500⟩,⟨(R u45 Z2335 45),Z5772,(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨(R u64 Z3065 64),Z6951,(R u64 Z3065 64),(R u64 Z3065 64)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3465,(R Z7249 u98 98),(R u65 Z118 65)⟩,⟨Z1137,Z4490,Z1137,Z1137⟩,⟨Z1822,Z5265,Z1822,Z1822⟩,⟨(R u49 Z2590 49),Z6178,(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨(R u65 Z434 65),Z3710,Z7567,(R u65 Z434 65)⟩,⟨(R u93 Z1292 93),Z4683,(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨(R Z2000 u55 55),Z5428,(R Z2000 u55 55),(R Z2000 u55 55)⟩,⟨Z2779,Z6570,Z2779,Z2779⟩⟩,⟨⟨(R u45 (R u29 Z634 29) 45),(R (R Z4007 u8 8) u72 72),(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨Z1415,(R (R Z4802 u8 8) u72 72),Z1415,Z1415⟩,⟨(R Z2237 u108 108),Z5634,(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨Z2983,Z6823,Z2983,Z2983⟩⟩,⟨⟨Z960,Z4231,Z960,Z960⟩,⟨(R u93 Z1532 93),(R (R Z4872 u8 8) u72 72),(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u45 Z2383 45),(R Z5821 u103 103),(R u45 Z2383 45),(R u45 Z2383 45)⟩,⟨(R u45 (R u29 Z3115 29) 45),(R Z6982 u98 98),(R u45 (R u29 Z3115 29) 45),(R u45 (R u29 Z3115 29) 45)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R u64 Z3280 64),Z7054,(R u65 Z22 65)⟩,⟨Z1000,(R Z4292 u84 84),Z1000,Z1000⟩,⟨(R u93 Z1593 93),(R (R Z4896 u8 8) u72 72),(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u49 Z2493 49),Z5962,(R u49 Z2493 49),(R u49 Z2493 49)⟩⟩,⟨⟨(R u65 Z226 65),Z3543,Z7337,(R u65 Z226 65)⟩,⟨(R Z1173 u55 55),Z4542,(R Z1173 u55 55),(R Z1173 u55 55)⟩,⟨Z1863,(R Z5318 u84 84),Z1863,Z1863⟩,⟨Z2652,Z6282,Z2652,Z2652⟩⟩,⟨⟨Z504,Z3799,Z7637,Z504⟩,⟨Z1345,(R (R Z4755 u8 8) u72 72),Z1345,Z1345⟩,⟨Z2068,(R Z5482 u103 103),Z2068,Z2068⟩,⟨(R u64 Z2855 64),Z6720,(R u64 Z2855 64),(R u64 Z2855 64)⟩⟩,⟨⟨(R Z748 u16 16),(R (R Z4031 u8 8) u72 72),(R Z748 u16 16),(R Z748 u16 16)⟩,⟨Z1446,(R (R Z4823 u8 8) u72 72),Z1446,Z1446⟩,⟨(R u44 (R u12 Z2260 12) 44),Z5708,(R u44 (R u12 Z2260 12) 44),(R u44 (R u12 Z2260 12) 44)⟩,⟨(R Z3021 u63 63),Z6858,(R Z3021 u63 63),(R Z3021 u63 63)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3333,Z7101,(R u1 Z39 1)⟩,⟨(R u93 Z1077 93),Z4359,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5125,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2516 113),Z6046,(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨Z290,Z3613,Z7498,Z290⟩,⟨Z1205,Z4606,Z1205,Z1205⟩,⟨Z1937,(R Z5363 u84 84),Z1937,Z1937⟩,⟨(R Z2705 u55 55),Z6407,(R Z2705 u55 55),(R Z2705 u55 55)⟩⟩,⟨⟨Z528,Z3873,Z7700,Z528⟩,⟨Z1369,(R (R Z4772 u8 8) u72 72),Z1369,Z1369⟩,⟨(R u44 Z2138 44),(R Z5559 u103 103),(R u44 Z2138 44),(R u44 Z2138 44)⟩,⟨(R Z2892 u128 128),Z6752,(R Z2892 u128 128),(R Z2892 u128 128)⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z4138,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u29 Z1483 29),(R (R (R Z4841 u8 8) u72 72) u103 103),(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨(R u109 Z2319 109),Z5739,(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨(R u127 Z3043 127),(R Z6907 u98 98),(R u127 Z3043 127),(R u127 Z3043 127)⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3433,Z7210,(R u1 Z90 1)⟩,⟨Z1119,Z4422,Z1119,Z1119⟩,⟨Z1789,Z5216,Z1789,Z1789⟩,⟨(R u113 Z2549 113),Z6115,(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨(R Z325 u8 8),Z3671,(R Z7528 u98 98),(R Z325 u8 8)⟩,⟨(R (R Z1250 u72 72) u84 84),Z4651,(R (R Z1250 u72 72) u84 84),(R (R Z1250 u72 72) u84 84)⟩,⟨Z1974,(R (R Z5393 u84 84) u103 103),Z1974,Z1974⟩,⟨Z2764,(R Z6494 u98 98),Z2764,Z2764⟩⟩,⟨⟨(R u12 Z567 12),(R (R Z3992 u8 8) u72 72),(R Z7761 u98 98),(R u12 Z567 12)⟩,⟨Z1400,(R (R (R Z4789 u8 8) u72 72) u84 84),Z1400,Z1400⟩,⟨(R u44 Z2192 44),Z5605,(R u44 Z2192 44),(R u44 Z2192 44)⟩,⟨Z2964,Z6803,Z2964,Z2964⟩⟩,⟨⟨(R Z931 u84 84),Z4194,(R Z931 u84 84),(R Z931 u84 84)⟩,⟨(R u29 Z1504 29),(R (R Z4859 u8 8) u72 72),(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R u45 Z2339 45),Z5784,(R u45 Z2339 45),(R u45 Z2339 45)⟩,⟨(R u64 (R u44 Z3071 44) 64),Z6957,(R u64 (R u44 Z3071 44) 64),(R u64 (R u44 Z3071 44) 64)⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3491,Z7285,(R u65 Z128 65)⟩,⟨Z1143,Z4506,Z1143,Z1143⟩,⟨(R u44 Z1826 44),Z5270,(R u44 Z1826 44),(R u44 Z1826 44)⟩,⟨(R u113 Z2604 113),(R Z6194 u98 98),(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨(R u65 Z447 65),Z3721,Z7573,(R u65 Z447 65)⟩,⟨Z1316,Z4694,Z1316,Z1316⟩,⟨Z2030,Z5438,Z2030,Z2030⟩,⟨Z2783,Z6594,Z2783,Z2783⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),(R (R Z4011 u8 8) u72 72),(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u12 Z1419 12),(R (R Z4806 u8 8) u72 72),(R u12 Z1419 12),(R u12 Z1419 12)⟩,⟨Z2241,Z5647,Z2241,Z2241⟩,⟨Z2987,Z6830,Z2987,Z2987⟩⟩,⟨⟨Z981,Z4246,Z981,Z981⟩,⟨(R u93 Z1536 93),(R (R (R Z4877 u8 8) u72 72) u103 103),(R u93 Z1536 93),(R u93 Z1536 93)⟩,⟨(R u45 Z2395 45),(R Z5835 u103 103),(R u45 Z2395 45),(R u45 Z2395 45)⟩,⟨(R u64 Z3169 64),Z6989,(R u64 Z3169 64),(R u64 Z3169 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R u64 Z3284 64),Z7082,(R u65 Z26 65)⟩,⟨Z1004,Z4314,Z1004,Z1004⟩,⟨(R u64 Z1624 64),Z5070,(R u64 Z1624 64),(R u64 Z1624 64)⟩,⟨(R u49 Z2498 49),Z5982,(R u49 Z2498 49),(R u49 Z2498 49)⟩⟩,⟨⟨Z244,Z3564,Z7348,Z244⟩,⟨Z1179,Z4547,Z1179,Z1179⟩,⟨(R (R Z1868 u98 98) u108 108),(R Z5328 u84 84),(R (R Z1868 u98 98) u108 108),(R (R Z1868 u98 98) u108 108)⟩,⟨Z2662,Z6358,Z2662,Z2662⟩⟩,⟨⟨(R Z508 u76 76),Z3830,(R Z7644 u98 98),(R Z508 u76 76)⟩,⟨Z1349,(R (R Z4759 u8 8) u72 72),Z1349,Z1349⟩,⟨(R (R Z2079 u72 72) u103 103),Z5503,(R (R Z2079 u72 72) u103 103),(R (R Z2079 u72 72) u103 103)⟩,⟨Z2859,Z6725,Z2859,Z2859⟩⟩,⟨⟨(R u80 Z757 80),(R (R Z4036 u8 8) u72 72),(R u80 Z757 80),(R u80 Z757 80)⟩,⟨(R Z1462 u76 76),(R (R Z4828 u8 8) u72 72),(R Z1462 u76 76),(R Z1462 u76 76)⟩,⟨(R u45 Z2297 45),Z5715,(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨(R u127 Z3026 127),Z6876,(R u127 Z3026 127),(R u127 Z3026 127)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3351,(R Z7129 u98 98),(R u1 Z43 1)⟩,⟨Z1095,Z4374,Z1095,Z1095⟩,⟨Z1723,Z5148,Z1723,Z1723⟩,⟨(R u113 Z2520 113),(R Z6062 u98 98),(R u113 Z2520 113),(R u113 Z2520 113)⟩⟩,⟨⟨(R Z294 u72 72),Z3620,Z7506,(R Z294 u72 72)⟩,⟨Z1212,Z4614,Z1212,Z1212⟩,⟨Z1946,(R Z5371 u84 84),Z1946,Z1946⟩,⟨(R u119 (R u113 Z2719 113) 119),Z6426,(R u119 (R u113 Z2719 113) 119),(R u119 (R u113 Z2719 113) 119)⟩⟩,⟨⟨Z551,Z3879,Z7709,Z551⟩,⟨Z1383,(R (R (R Z4776 u8 8) u72 72) u103 103),Z1383,Z1383⟩,⟨(R u44 Z2152 44),Z5570,(R u44 Z2152 44),(R u44 Z2152 44)⟩,⟨(R u113 Z2921 113),(R Z6769 u98 98),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z4147,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u93 Z1487 93),(R (R Z4845 u8 8) u72 72),(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u109 Z2326 109),Z5747,(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨(R u64 Z3053 64),Z6918,(R u64 Z3053 64),(R u64 Z3053 64)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3454,Z7227,(R u1 Z100 1)⟩,⟨Z1124,Z4442,Z1124,Z1124⟩,⟨(R Z1813 u103 103),Z5243,(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨(R u113 Z2555 113),(R Z6130 u98 98),(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨(R (R Z348 u72 72) u103 103),Z3677,Z7536,(R (R Z348 u72 72) u103 103)⟩,⟨Z1254,Z4663,Z1254,Z1254⟩,⟨Z1981,(R Z5401 u84 84),Z1981,Z1981⟩,⟨Z2771,Z6514,Z2771,Z2771⟩⟩,⟨⟨(R u44 (R u12 Z575 12) 44),(R (R Z3998 u8 8) u72 72),Z7809,(R u44 (R u12 Z575 12) 44)⟩,⟨Z1407,(R (R (R Z4793 u8 8) u72 72) u84 84),Z1407,Z1407⟩,⟨Z2204,Z5612,Z2204,Z2204⟩,⟨Z2970,Z6810,Z2970,Z2970⟩⟩,⟨⟨Z941,Z4203,Z941,Z941⟩,⟨(R u29 Z1508 29),(R (R Z4863 u8 8) u72 72),(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u109 Z2359 109),Z5798,(R u109 Z2359 109),(R u109 Z2359 109)⟩,⟨Z3087,Z6965,Z3087,Z3087⟩⟩⟩,⟨⟨⟨Z141,Z3498,(R Z7310 u98 98),Z141⟩,⟨Z1147,Z4519,Z1147,Z1147⟩,⟨Z1830,Z5279,Z1830,Z1830⟩,⟨(R u119 (R u113 Z2614 113) 119),Z6214,(R u119 (R u113 Z2614 113) 119),(R u119 (R u113 Z2614 113) 119)⟩⟩,⟨⟨Z465,Z3737,Z7582,Z465⟩,⟨Z1327,Z4703,Z1327,Z1327⟩,⟨Z2035,Z5460,Z2035,Z2035⟩,⟨(R u127 (R u119 Z2815 119) 127),Z6622,(R u127 (R u119 Z2815 119) 127),(R u127 (R u119 Z2815 119) 127)⟩⟩,⟨⟨(R Z695 u16 16),(R (R Z4015 u8 8) u72 72),(R Z695 u16 16),(R Z695 u16 16)⟩,⟨(R u12 Z1423 12),(R (R Z4810 u8 8) u72 72),(R u12 Z1423 12),(R u12 Z1423 12)⟩,⟨(R u44 (R u12 Z2246 12) 44),Z5660,(R u44 (R u12 Z2246 12) 44),(R u44 (R u12 Z2246 12) 44)⟩,⟨Z2991,Z6836,Z2991,Z2991⟩⟩,⟨⟨(R Z986 u84 84),(R Z4256 u84 84),(R Z986 u84 84),(R Z986 u84 84)⟩,⟨(R u29 Z1555 29),(R (R (R Z4881 u8 8) u72 72) u103 103),(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u109 Z2412 109),Z5858,(R u109 Z2412 109),(R u109 Z2412 109)⟩,⟨(R (R Z3205 u125 125) u128 128),Z7001,(R (R Z3205 u125 125) u128 128),(R (R Z3205 u125 125) u128 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3317,Z7086,(R u65 Z30 65)⟩,⟨Z1008,Z4327,Z1008,Z1008⟩,⟨Z1643,(R Z5079 u84 84),Z1643,Z1643⟩,⟨(R u113 Z2508 113),Z5998,(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨Z267,Z3574,Z7390,Z267⟩,⟨(R u119 Z1187 119),(R Z4558 u103 103),(R u119 Z1187 119),(R u119 Z1187 119)⟩,⟨(R u45 Z1873 45),(R Z5345 u84 84),(R u45 Z1873 45),(R u45 Z1873 45)⟩,⟨Z2671,Z6367,Z2671,Z2671⟩⟩,⟨⟨Z512,Z3852,Z7673,Z512⟩,⟨Z1355,(R (R Z4763 u8 8) u72 72),Z1355,Z1355⟩,⟨Z2083,Z5525,Z2083,Z2083⟩,⟨(R u119 Z2870 119),Z6735,(R u119 Z2870 119),(R u119 Z2870 119)⟩⟩,⟨⟨(R u80 Z813 80),(R (R Z4042 u8 8) u72 72),(R u80 Z813 80),(R u80 Z813 80)⟩,⟨(R u29 Z1469 29),(R (R Z4832 u8 8) u72 72),(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨(R u45 Z2304 45),Z5722,(R u45 Z2304 45),(R u45 Z2304 45)⟩,⟨(R u127 Z3031 127),Z6888,(R u127 Z3031 127),(R u127 Z3031 127)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3359,Z7175,(R u65 Z63 65)⟩,⟨Z1108,Z4388,Z1108,Z1108⟩,⟨Z1736,(R Z5165 u103 103),Z1736,Z1736⟩,⟨(R u49 Z2524 49),Z6081,(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨Z298,Z3639,Z7513,Z298⟩,⟨(R Z1224 u8 8),(R Z4627 u103 103),(R Z1224 u8 8),(R Z1224 u8 8)⟩,⟨Z1953,(R Z5376 u84 84),Z1953,Z1953⟩,⟨Z2742,Z6450,Z2742,Z2742⟩⟩,⟨⟨Z557,(R (R Z3979 u8 8) u72 72),Z7725,Z557⟩,⟨Z1389,(R (R Z4780 u8 8) u72 72),Z1389,Z1389⟩,⟨(R (R Z2183 u98 98) u108 108),Z5587,(R (R Z2183 u98 98) u108 108),(R (R Z2183 u98 98) u108 108)⟩,⟨(R u113 Z2934 113),Z6793,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨Z905,Z4163,Z905,Z905⟩,⟨(R u93 Z1493 93),(R (R Z4850 u8 8) u72 72),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u45 Z2331 45),Z5757,(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨(R u64 (R u44 Z3058 44) 64),Z6947,(R u64 (R u44 Z3058 44) 64),(R u64 (R u44 Z3058 44) 64)⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3460,Z7235,(R u1 Z104 1)⟩,⟨Z1133,Z4462,Z1133,Z1133⟩,⟨Z1818,Z5249,Z1818,Z1818⟩,⟨(R u49 Z2577 49),Z6150,(R u49 Z2577 49),(R u49 Z2577 49)⟩⟩,⟨⟨(R Z352 u103 103),Z3688,Z7543,(R Z352 u103 103)⟩,⟨(R u29 Z1267 29),Z4676,(R u29 Z1267 29),(R u29 Z1267 29)⟩,⟨Z1990,(R Z5412 u84 84),Z1990,Z1990⟩,⟨Z2775,(R Z6546 u98 98),Z2775,Z2775⟩⟩,⟨⟨(R u44 (R u12 Z585 12) 44),(R (R Z4002 u8 8) u72 72),(R u44 (R u12 Z585 12) 44),(R u44 (R u12 Z585 12) 44)⟩,⟨Z1411,(R (R (R Z4797 u8 8) u72 72) u84 84),Z1411,Z1411⟩,⟨Z2230,Z5620,Z2230,Z2230⟩,⟨Z2976,Z6818,Z2976,Z2976⟩⟩,⟨⟨Z954,Z4215,Z954,Z954⟩,⟨(R u93 Z1528 93),(R (R (R Z4868 u8 8) u72 72) u103 103),(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u109 Z2363 109),Z5812,(R u109 Z2363 109),(R u109 Z2363 109)⟩,⟨(R (R Z3101 u108 108) u128 128),Z6973,(R (R Z3101 u108 108) u128 128),(R (R Z3101 u108 108) u128 128)⟩⟩⟩,⟨⟨⟨(R (R Z189 u72 72) u76 76),Z3506,Z7315,(R (R Z189 u72 72) u76 76)⟩,⟨Z1153,Z4527,Z1153,Z1153⟩,⟨Z1834,Z5295,Z1834,Z1834⟩,⟨Z2628,Z6242,Z2628,Z2628⟩⟩,⟨⟨(R u12 Z475 12),Z3756,Z7606,(R u12 Z475 12)⟩,⟨Z1332,Z4715,Z1332,Z1332⟩,⟨Z2042,Z5466,Z2042,Z2042⟩,⟨(R u127 (R u119 Z2822 119) 127),Z6678,(R u127 (R u119 Z2822 119) 127),(R u127 (R u119 Z2822 119) 127)⟩⟩,⟨⟨(R u80 Z712 80),(R (R (R Z4020 u8 8) u72 72) u103 103),(R u80 Z712 80),(R u80 Z712 80)⟩,⟨(R u12 Z1427 12),(R (R Z4815 u8 8) u72 72),(R u12 Z1427 12),(R u12 Z1427 12)⟩,⟨(R u44 Z2250 44),Z5670,(R u44 Z2250 44),(R u44 Z2250 44)⟩,⟨Z2995,(R Z6843 u98 98),Z2995,Z2995⟩⟩,⟨⟨Z992,(R Z4270 u84 84),Z992,Z992⟩,⟨(R u29 Z1567 29),(R (R Z4886 u8 8) u72 72),(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨Z2435,Z5869,Z2435,Z2435⟩,⟨(R Z3209 u125 125),Z7011,(R Z3209 u125 125),(R Z3209 u125 125)⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p33070 ok33070)
