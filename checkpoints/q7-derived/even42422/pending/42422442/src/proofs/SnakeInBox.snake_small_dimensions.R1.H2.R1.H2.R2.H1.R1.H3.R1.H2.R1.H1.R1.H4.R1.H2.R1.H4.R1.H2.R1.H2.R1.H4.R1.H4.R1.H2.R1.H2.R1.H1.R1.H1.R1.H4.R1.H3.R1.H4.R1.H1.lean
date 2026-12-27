import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H4_R1_H3_R1_H4_R1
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
private def s35865 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3522861) (lf 1071975467697684488) (lf 57349)) (node (lf 999903581552459926) (lf 963882476215304259) (lf 8781713156148537688168) (lf 999903581552459926)) (node (lf 57729259987013) (lf 900819985864507432) (lf 57729259987013) (lf 57729259987013)) (node (lf 1990819) (lf 1130531059751780372) (lf 1990819) (lf 1990819))) (node (node (lf 40134926082057) (lf 3440993) (lf 1071971070456479764) (lf 40134926082057)) (node (lf 11068532865973856059404) (lf 900803493189976088) (lf 11068532865973856059404) (lf 11068532865973856059404)) (node (lf 1504262754990112838) (lf 900818886352863278) (lf 1504262754990112838) (lf 1504262754990112838)) (node (lf 8389501035) (lf 882795697320525860) (lf 8389501035) (lf 8389501035))) (node (node (lf 14161191059) (lf 1134990677303123992) (lf 1044943972181000224) (lf 14161191059)) (node (lf 93696104730988573316399126) (lf 9371657643955939688476) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 9076798002144061571270) (lf 8265105215404137693238) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 1135041812513980628) (lf 1130531062973005892) (lf 1135041812513980628) (lf 1135041812513980628))) (node (node (lf 7896026205551489900690) (lf 1335336) (lf 8560118003799113007142) (lf 7896026205551489900690)) (node (lf 8389107757) (lf 819741997224230942) (lf 8389107757) (lf 8389107757)) (node (lf 16980353237) (lf 1130494775062216712) (lf 16980353237) (lf 16980353237)) (node (lf 17249067233) (lf 1153059509154873452) (lf 17249067233) (lf 17249067233)))) (node (node (node (lf 1597587) (lf 3359035) (lf 936838891842076684) (lf 1597587)) (node (lf 1368227) (lf 14362632278) (lf 1368227) (lf 1368227)) (node (lf 128107132035269) (lf 14362001448) (lf 128107132035269) (lf 128107132035269)) (node (lf 15638241445) (lf 118757322350614) (lf 15638241445) (lf 15638241445))) (node (node (lf 9597722763) (lf 3482023) (lf 936838892513165334) (lf 9597722763)) (node (lf 12148170899) (lf 819738698689396760) (lf 12148170899) (lf 12148170899)) (node (lf 8929188018558074372242) (lf 954875276826345518) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 1135037413930598604) (lf 1130534359360454692) (lf 1135037413930598604) (lf 1135037413930598604))) (node (node (lf 117108257235091) (lf 918841536836894748) (lf 1108013059601661984) (lf 117108257235091)) (node (lf 9076653869361651925142) (lf 1008892084880769052) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1008925627905638600) (lf 9371954905720602493000) (lf 1008925627905638600) (lf 1008925627905638600)) (node (lf 140204310323383) (lf 1044943975603830854) (lf 140204310323383) (lf 140204310323383))) (node (node (lf 10330428896601853558792) (lf 360483) (lf 1062963873617641528) (lf 10330428896601853558792)) (node (lf 1564831) (lf 918821190502826014) (lf 1564831) (lf 1564831)) (node (lf 8523603999) (lf 1130534357481406472) (lf 8523603999) (lf 8523603999)) (node (lf 3178761) (lf 675614713043927048) (lf 3178761) (lf 3178761)))) (node (node (node (lf 13221568645) (lf 3342663) (lf 1044913185855111182) (lf 13221568645)) (node (lf 25841275035655) (lf 16913031292) (lf 25841275035655) (lf 25841275035655)) (node (lf 630859) (lf 138546786975788) (lf 630859) (lf 630859)) (node (lf 7986798631) (lf 138001057775648) (lf 7986798631) (lf 7986798631))) (node (node (lf 13758472325) (lf 3391869) (lf 747687700647411744) (lf 13758472325)) (node (lf 93091568025196665124454420) (lf 9371765728147973521432) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 121510599237781) (lf 16912449582) (lf 121510599237781) (lf 121510599237781)) (node (lf 7449976937) (lf 1130534359494672422) (lf 7449976937) (lf 7449976937))) (node (node (lf 7822230220957885309074) (lf 107212987236382) (lf 8781397866791225835556) (lf 7822230220957885309074)) (node (lf 12416622745) (lf 8264952078723155656732) (lf 12416622745) (lf 12416622745)) (node (lf 104576584825608356753915930) (lf 9298122900026426048596) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 70926889558125) (lf 138004682899566) (lf 70926889558125) (lf 70926889558125))) (node (node (lf 1269787) (lf 900818886352986164) (lf 1153040265017032772) (lf 1269787)) (node (lf 680003) (lf 8265060166213724373022) (lf 680003) (lf 680003)) (node (lf 123710025179345) (lf 1062934733606715404) (lf 123710025179345) (lf 123710025179345)) (node (lf 3326231) (lf 1071931485487104008) (lf 3326231) (lf 3326231)))) (node (node (node (lf 2617434119) (lf 3539285) (lf 118757188173844) (lf 2617434119)) (node (lf 57727112241161) (lf 85772107743256) (lf 57727112241161) (lf 57727112241161)) (node (lf 121510062301381) (lf 963882476215304236) (lf 121510062301381) (lf 121510062301381)) (node (lf 13282128667113555558440) (lf 130852286480416) (lf 13282128667113555558440) (lf 13282128667113555558440))) (node (node (lf 14026924173) (lf 878288798956634136) (lf 114361557778464) (lf 14026924173)) (node (lf 9002839869819446395028) (lf 9298167903037351002136) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 52232641372183) (lf 9298113875234985246772) (lf 52232641372183) (lf 52232641372183)) (node (lf 16577880243) (lf 1130534360702631992) (lf 16577880243) (lf 16577880243))) (node (node (lf 87421443301523) (lf 10603749406) (lf 1071971071530221604) (lf 87421443301523)) (node (lf 2056381) (lf 9298077833243826683932) (lf 2056381) (lf 2056381)) (node (lf 1810525) (lf 137999849668635) (lf 1810525) (lf 1810525)) (node (lf 115457138711704186097745982) (lf 1130533264412213352) (lf 115457138711704186097745982) (lf 115457138711704186097745982))) (node (node (lf 85837127663780156267462668) (lf 12215148598) (lf 129756869296236) (lf 85837127663780156267462668)) (node (lf 117111747289221) (lf 98959536521256) (lf 117111747289221) (lf 117111747289221)) (node (lf 843843) (lf 1153059502846640142) (lf 843843) (lf 843843)) (node (lf 3211553) (lf 972878683709046792) (lf 3211553) (lf 3211553))))) (node (node (node (node (lf 1138821) (lf 3457327) (lf 8781713103371979554824) (lf 1138821)) (node (lf 53328528793629) (lf 1135019267223158860) (lf 9076870070726705397868) (lf 53328528793629)) (node (lf 1477220814650114056) (lf 1144014369366392872) (lf 1477220814650114056) (lf 1477220814650114056)) (node (lf 7852597349) (lf 1130534358286712852) (lf 7852597349) (lf 7852597349))) (node (node (lf 79791760605869319544422404) (lf 3162467) (lf 9076861015148939018260) (lf 79791760605869319544422404)) (node (lf 34637770711055) (lf 1143997876691861528) (lf 34637770711055) (lf 34637770711055)) (node (lf 1504262754990080014) (lf 1135006070465789998) (lf 1504262754990080014) (lf 1504262754990080014)) (node (lf 68726792478765) (lf 114360215437339) (lf 68726792478765) (lf 68726792478765))) (node (node (lf 1220629) (lf 878288799225069596) (lf 127557308317728) (lf 1220629)) (node (lf 105015777091751) (lf 819740897712603164) (lf 105015777091751) (lf 105015777091751)) (node (lf 9076798002144061472918) (lf 123157516910646) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 9298262528114529304756) (lf 1098986069003108379) (lf 9298262528114529304756) (lf 9298262528114529304756))) (node (node (lf 1253401) (lf 139648916504616) (lf 1062963872409681958) (lf 1253401)) (node (lf 2072765) (lf 10603528222) (lf 2072765) (lf 2072765)) (node (lf 16980353181) (lf 1130511267736879112) (lf 16980353181) (lf 16980353181)) (node (lf 3187075) (lf 1153059509289091182) (lf 3187075) (lf 3187075)))) (node (node (node (lf 1409359877) (lf 3522875) (lf 1044949472155336716) (lf 1409359877)) (node (lf 29140078370853) (lf 1144031961552699459) (lf 29140078370853) (lf 29140078370853)) (node (lf 128106595131529) (lf 1144037459110920232) (lf 128106595131529) (lf 128106595131529)) (node (lf 16443547845) (lf 1130531059885998102) (lf 16443547845) (lf 16443547845))) (node (node (lf 13624270987) (lf 3195253) (lf 936849887629606934) (lf 13624270987)) (node (lf 8929043885775664726162) (lf 1143997876691910680) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 64327135043605) (lf 1135019264605519918) (lf 64327135043605) (lf 64327135043605)) (node (lf 1040495) (lf 828753601303609382) (lf 1040495) (lf 1040495))) (node (node (lf 86321931657349) (lf 963856087936163868) (lf 1108015258624950304) (lf 86321931657349)) (node (lf 1515577) (lf 819740897712652316) (lf 1515577) (lf 1515577)) (node (lf 1008925627905540248) (lf 116561923440716) (lf 1008925627905540248) (lf 1008925627905540248)) (node (lf 1144050111280234678) (lf 1130534361642156102) (lf 1144050111280234678) (lf 1144050111280234678))) (node (node (lf 101715094462601) (lf 138551552344108) (lf 9003074058645175894072) (lf 101715094462601)) (node (lf 17114325151) (lf 7527082316872943042590) (lf 17114325151) (lf 17114325151)) (node (lf 17114587351) (lf 1130538755527983112) (lf 17114587351) (lf 17114587351)) (node (lf 3293449) (lf 8559964864919107715080) (lf 3293449) (lf 3293449)))) (node (node (node (lf 11074183301) (lf 3440973) (lf 1071971070053826574) (lf 11074183301)) (node (lf 88859811120682653817520134) (lf 1144052854756982908) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 1053954476615417994) (lf 963869282075574316) (lf 1053954476615417994) (lf 1053954476615417994)) (node (lf 15638257863) (lf 138001863180320) (lf 15638257863) (lf 15638257863))) (node (node (lf 1171471) (lf 3506557) (lf 1062939679260966944) (lf 1171471)) (node (lf 134702591025331) (lf 7822338305145354944536) (lf 134702591025331) (lf 134702591025331)) (node (lf 134705007206597) (lf 8264961099116549947444) (lf 134705007206597) (lf 134705007206597)) (node (lf 1657395038999380072) (lf 891813891691561016) (lf 1657395038999380072) (lf 1657395038999380072))) (node (node (lf 1237015) (lf 810737553727979550) (lf 8707691955289546227748) (lf 1237015)) (node (lf 499739) (lf 7527091322972686172188) (lf 499739) (lf 499739)) (node (lf 2056413) (lf 9372081013107238862932) (lf 2056413) (lf 2056413)) (node (lf 114852565098911132447113276) (lf 127557845606504) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 221195) (lf 954870335466537012) (lf 9076861041537218084932) (lf 221195)) (node (lf 1728707) (lf 116558836432926) (lf 1728707) (lf 1728707)) (node (lf 141302345474265) (lf 137998239006734) (lf 141302345474265) (lf 141302345474265)) (node (lf 3375389) (lf 936838891573641224) (lf 3375389) (lf 3375389)))) (node (node (node (lf 10134560903) (lf 3473751) (lf 1153002877057499156) (lf 10134560903)) (node (lf 57728185999369) (lf 711652306961285144) (lf 57728185999369) (lf 57728185999369)) (node (lf 130306960629957) (lf 963886874261880876) (lf 130306960629957) (lf 130306960629957)) (node (lf 128108541542600) (lf 135247849324571) (lf 128108541542600) (lf 128108541542600))) (node (node (lf 1155209) (lf 900803493190197272) (lf 1071957873766367264) (lf 1155209)) (node (lf 31339772796967) (lf 9372080980121890029592) (lf 31339772796967) (lf 31339772796967)) (node (lf 12618104422856248672278) (lf 9298167918430513791028) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 68727329169461) (lf 891820483057057819) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 100615985504407) (lf 2953117731) (lf 1044953871812460580) (lf 100615985504407)) (node (lf 2056383) (lf 9371900838335818137628) (lf 2056383) (lf 2056383)) (node (lf 6510321693) (lf 698134917183275016) (lf 6510321693) (lf 6510321693)) (node (lf 9445881521099734106334) (lf 1130537662458789992) (lf 9445881521099734106334) (lf 9445881521099734106334))) (node (node (lf 990878240020267148) (lf 1135007169977540662) (lf 1071984268622545000) (lf 990878240020267148)) (node (lf 8412670170696942895236) (lf 117653515894824) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 1925349) (lf 1130493676355878932) (lf 1925349) (lf 1925349)) (node (lf 3260709) (lf 9445561702846107680776) (lf 3260709) (lf 3260709))))) (node (node (node (node (lf 1138823) (lf 3424565) (lf 9076870015751124008968) (lf 1138823)) (node (lf 10625756950164884652056) (lf 1144026468625399884) (lf 10625756950164884652056) (lf 10625756950164884652056)) (node (lf 110514274869385) (lf 1135017065582231592) (lf 110514274869385) (lf 110514274869385)) (node (lf 7315693637) (lf 85222217744406) (lf 7315693637) (lf 7315693637))) (node (node (lf 13490004103) (lf 3178857) (lf 828744798566613014) (lf 13490004103)) (node (lf 11142328842320922066958) (lf 900803493190008856) (lf 11142328842320922066958) (lf 11142328842320922066958)) (node (lf 15101206733) (lf 963870381587218478) (lf 15101206733) (lf 15101206733)) (node (lf 7315497005) (lf 118758262923300) (lf 7315497005) (lf 7315497005))) (node (node (lf 46731190542357) (lf 89620667023388) (lf 140751448047648) (lf 46731190542357)) (node (lf 135802102669479) (lf 10469310492) (lf 135802102669479) (lf 135802102669479)) (node (lf 119311441764505) (lf 139650191573046) (lf 119311441764505) (lf 119311441764505)) (node (lf 65428660084791) (lf 1153029267149291588) (lf 65428660084791) (lf 65428660084791))) (node (node (lf 18143619768329) (lf 100066497314860) (lf 9445777892120896274470) (lf 18143619768329)) (node (lf 1564735) (lf 918821190502809630) (lf 1564735) (lf 1564735)) (node (lf 794719) (lf 138002669043720) (lf 794719) (lf 794719)) (node (lf 3293443) (lf 1153059509825962102) (lf 3293443) (lf 3293443)))) (node (node (node (lf 2483134469) (lf 3195205) (lf 8707908114877520871436) (lf 2483134469)) (node (lf 125906229436549) (lf 1135030262339436640) (lf 125906229436549) (lf 125906229436549)) (node (lf 128107668906121) (lf 98959536537644) (lf 128107668906121) (lf 128107668906121)) (node (lf 7449944167) (lf 1130538756467507222) (lf 7449944167) (lf 7449944167))) (node (node (lf 24740957888517) (lf 3252619) (lf 1071971070590697494) (lf 24740957888517)) (node (lf 31339638464533) (lf 7896017195049270280216) (lf 31339638464533) (lf 31339638464533)) (node (lf 12544308434414017740820) (lf 1135023662652096558) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 7449960495) (lf 114360350629926) (lf 7449960495) (lf 7449960495))) (node (node (lf 117108257235077) (lf 10469531676) (lf 1108019656671526944) (lf 117108257235077)) (node (lf 31339638497305) (lf 1008892084880785436) (lf 31339638497305) (lf 31339638497305)) (node (lf 761931) (lf 9371909871923351961676) (lf 761931) (lf 761931)) (node (lf 2056315) (lf 1153030364848939078) (lf 2056315) (lf 2056315))) (node (node (lf 119307280490633) (lf 98960543219758) (lf 936857587298123844) (lf 119307280490633)) (node (lf 1548473) (lf 9297969747952281223198) (lf 1548473) (lf 1548473)) (node (lf 70925010329633) (lf 738675560435449868) (lf 70925010329633) (lf 70925010329633)) (node (lf 3162383) (lf 747672307484590088) (lf 3162383) (lf 3162383)))) (node (node (node (lf 1105927) (lf 3408207) (lf 9076870019049658892302) (lf 1105927)) (node (lf 126455045701766) (lf 702645107438092312) (lf 126455045701766) (lf 126455045701766)) (node (lf 12249124504285601153092) (lf 918834384642424876) (lf 12249124504285601153092) (lf 12249124504285601153092)) (node (lf 16040911015) (lf 13959913504) (lf 16040911015) (lf 16040911015))) (node (node (lf 3154239495) (lf 3408255) (lf 828753594659684384) (lf 3154239495)) (node (lf 103916265447573) (lf 9371864807339775852568) (lf 103916265447573) (lf 103916265447573)) (node (lf 9003002018649834406036) (lf 9298059832039456702516) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 202318730330216) (lf 118759605100600) (lf 202318730330216) (lf 202318730330216))) (node (node (lf 47832447000599) (lf 918821190502998046) (lf 972885282657959972) (lf 47832447000599)) (node (lf 516123) (lf 100066027552796) (lf 516123) (lf 516123)) (node (lf 2056415) (lf 138552827412566) (lf 2056415) (lf 2056415)) (node (lf 9445872513900345131196) (lf 138004682965102) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 1269899) (lf 12080144436) (lf 1071971073811923014) (lf 1269899)) (node (lf 97926090784102505085681668) (lf 117658348077086) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 1153045214564942040) (lf 114359612325902) (lf 1153045214564942040) (lf 1153045214564942040)) (node (lf 3490077) (lf 9445471630853560107016) (lf 3490077) (lf 3490077)))) (node (node (node (lf 11208351879) (lf 3391835) (lf 972878684514353172) (lf 11208351879)) (node (lf 7181033515) (lf 7822131139562495524888) (lf 7181033515) (lf 7181033515)) (node (lf 8707800064226900869260) (lf 1135024762163740716) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 7449976939) (lf 140747891277856) (lf 7449976939) (lf 7449976939))) (node (node (lf 114358739894408) (lf 954846689523949592) (lf 114362363183136) (lf 114358739894408)) (node (lf 65424633258023) (lf 6641539521041959993372) (lf 65424633258023) (lf 65424633258023)) (node (lf 135804250415315) (lf 109963377180726) (lf 135804250415315) (lf 135804250415315)) (node (lf 13724904574675183108148) (lf 114362363183131) (lf 13724904574675183108148) (lf 13724904574675183108148))) (node (node (lf 118209782161559) (lf 13086605352) (lf 9445777891021384646692) (lf 118209782161559)) (node (lf 2056363) (lf 123155772080156) (lf 2056363) (lf 2056363)) (node (lf 8389369933) (lf 1130484879457419272) (lf 8389369933) (lf 8389369933)) (node (lf 9408965512754617893054) (lf 1071986464089030764) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 1302559) (lf 954873085252239432) (lf 1108015264664830060) (lf 1302559)) (node (lf 98531217821732469624815622) (lf 123151745138728) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 1925351) (lf 1130511268542185492) (lf 1925351) (lf 1925351)) (node (lf 3260711) (lf 972886380290555912) (lf 3260711) (lf 3260711))))) (node (node (node (node (lf 1204363) (lf 3473719) (lf 1062926485121400844) (lf 1204363)) (node (lf 319523) (lf 14227767363) (lf 319523) (lf 319523)) (node (lf 128107668906183) (lf 13690830888) (lf 128107668906183) (lf 128107668906183)) (node (lf 6778560549) (lf 1130504671606538262) (lf 6778560549) (lf 6778560549))) (node (node (lf 13490135177) (lf 3285391) (lf 1062931982679539734) (lf 13490135177)) (node (lf 3691421747) (lf 1008889885857513496) (lf 3691421747) (lf 3691421747)) (node (lf 5839167571) (lf 918844280247222318) (lf 5839167571) (lf 5839167571)) (node (lf 1135037413930598604) (lf 1130533259848810532) (lf 1135037413930598604) (lf 1135037413930598604))) (node (node (lf 83418980840614172431630340) (lf 878300893853155356) (lf 135254426697760) (lf 83418980840614172431630340)) (node (lf 135802505322663) (lf 810733698323677212) (lf 135802505322663) (lf 135802505322663)) (node (lf 123709622493385) (lf 116561655005256) (lf 123709622493385) (lf 123709622493385)) (node (lf 113039213249465437307715638) (lf 138002669551686) (lf 113039213249465437307715638) (lf 113039213249465437307715638))) (node (node (lf 31338296188949) (lf 112163272884268) (lf 9076870032243798425638) (lf 31338296188949)) (node (lf 4228243487) (lf 10603560990) (lf 4228243487) (lf 4228243487)) (node (lf 8523604055) (lf 1130531058946473992) (lf 8523604055) (lf 8523604055)) (node (lf 3449251) (lf 6789068426640514777096) (lf 3449251) (lf 3449251)))) (node (node (node (lf 4630814725) (lf 3162439) (lf 675618011578810382) (lf 4630814725)) (node (lf 1026919682161262724) (lf 1144037459110920259) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 8560262138234951729288) (lf 116553870065708) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 7986864231) (lf 137999715434528) (lf 7986864231) (lf 7986864231))) (node (node (lf 10537246859) (lf 3449251) (lf 8781695096670051434518) (lf 10537246859)) (node (lf 64324987297813) (lf 7896026202248525037592) (lf 64324987297813) (lf 64324987297813)) (node (lf 119311307530389) (lf 1144031961552699438) (lf 119311307530389) (lf 119311307530389)) (node (lf 16040935654) (lf 1044926383417786406) (lf 16040935654) (lf 16040935654))) (node (node (lf 117110136348821) (lf 1144000075715338268) (lf 936839992964333604) (lf 117110136348821)) (node (lf 1405154423310975000) (lf 6715425576528734748700) (lf 1405154423310975000) (lf 1405154423310975000)) (node (lf 778267) (lf 138552156323916) (lf 778267) (lf 778267)) (node (lf 2089211) (lf 127557308735592) (lf 2089211) (lf 2089211))) (node (node (lf 972861642219094152) (lf 1335342) (lf 1062963874422947908) (lf 972861642219094152)) (node (lf 1597507) (lf 8265042151815214858270) (lf 1597507) (lf 1597507)) (node (lf 12987084341976450695200) (lf 118757658820620) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 3277077) (lf 114358336356360) (lf 3277077) (lf 3277077)))) (node (node (node (lf 4764803079) (lf 3375445) (lf 936831195797438484) (lf 4764803079)) (node (lf 22542605918217) (lf 6715317487938654404632) (lf 22542605918217) (lf 22542605918217)) (node (lf 100344827939107644646129676) (lf 1135007169977434156) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 9076870068535266164902) (lf 127553751547936) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 10671480967) (lf 3539327) (lf 1062940778772611104) (lf 10671480967)) (node (lf 134702322458773) (lf 117657945423896) (lf 134702322458773) (lf 134702322458773)) (node (lf 1761367) (lf 112162266251316) (lf 1761367) (lf 1761367)) (node (lf 16577896691) (lf 1062950677531951160) (lf 16577896691) (lf 16577896691))) (node (node (lf 47832447049751) (lf 1008893184392585246) (lf 8781541981979301953572) (lf 47832447049751)) (node (lf 1564861) (lf 7822338307344378200092) (lf 1564861) (lf 1564861)) (node (lf 1728667) (lf 139653010145376) (lf 1728667) (lf 1728667)) (node (lf 2089087) (lf 140751985139840) (lf 2089087) (lf 2089087))) (node (node (lf 51129505521677) (lf 900819985864613942) (lf 9003074066341757288518) (lf 51129505521677)) (node (lf 117111747322053) (lf 9371954882630858309662) (lf 117111747322053) (lf 117111747322053)) (node (lf 843877) (lf 1130531059349127182) (lf 843877) (lf 843877)) (node (lf 3440927) (lf 8560036922513145774088) (lf 3440927) (lf 3440927)))) (node (node (node (lf 13356032135) (lf 3539291) (lf 972885281584218132) (lf 13356032135)) (node (lf 59926403915789) (lf 9297870665461944008728) (lf 59926403915789) (lf 59926403915789)) (node (lf 7449698375) (lf 1144037459110920236) (lf 7449698375) (lf 7449698375)) (node (lf 16040943819) (lf 747687706351681572) (lf 16040943819) (lf 16040943819))) (node (node (lf 5570224147) (lf 10939990040) (lf 1107993268392067104) (lf 5570224147)) (node (lf 93696104730989123407855654) (lf 7895918118056491204636) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 135804250415303) (lf 112162400469046) (lf 135804250415303) (lf 135804250415303)) (node (lf 139104664461525) (lf 118760410406980) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 118208171532423) (lf 112155286634531) (lf 9445795905419894161444) (lf 118208171532423)) (node (lf 4094074925) (lf 139648446742556) (lf 4094074925) (lf 4094074925)) (node (lf 15101305037) (lf 137997836353544) (lf 15101305037) (lf 15101305037)) (node (lf 8658083937) (lf 1108015258624950299) (lf 8658083937) (lf 8658083937))) (node (node (lf 86441664369572064459407374) (lf 1135017070347386952) (lf 1071984269159415912) (lf 86441664369572064459407374)) (node (lf 1035937878814244998) (lf 918833285130780712) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 1990891) (lf 118757188132884) (lf 1990891) (lf 1990891)) (node (lf 3391789) (lf 1062963870396416008) (lf 3391789) (lf 3391789)))))) (node (node (node (node (node (lf 155653) (lf 3359023) (lf 8707908112678497615880) (lf 155653)) (node (lf 999903581552459918) (lf 1008918473160097859) (lf 9076861061328427384936) (lf 999903581552459918)) (node (lf 40136939708425) (lf 963870381587218472) (lf 40136939708425) (lf 40136939708425)) (node (lf 8929278100447367282850) (lf 1062934734143586324) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 9740061028098481635332) (lf 3473761) (lf 1153035863749296148) (lf 9740061028098481635332)) (node (lf 90673421238057828838834188) (lf 963853888912687128) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 1504253957554880526) (lf 918833285130780718) (lf 1504253957554880526) (lf 1504253957554880526)) (node (lf 7315742797) (lf 1130511269615927332) (lf 7315742797) (lf 7315742797))) (node (node (lf 12013723795) (lf 1144003925751349272) (lf 1107994367903711264) (lf 12013723795)) (node (lf 101717107957927) (lf 85764860084252) (lf 101717107957927) (lf 101717107957927)) (node (lf 8191327264458147414166) (lf 117659958689846) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 1135041812513980596) (lf 1062957274601717828) (lf 1135041812513980596) (lf 1135041812513980596))) (node (node (lf 7896026202252887867526) (lf 1597480) (lf 8707691956389057855526) (lf 7896026202252887867526)) (node (lf 8389107741) (lf 900806791724859422) (lf 8389107741) (lf 8389107741)) (node (lf 14832803997) (lf 828747552714588168) (lf 14832803997) (lf 14832803997)) (node (lf 17249050849) (lf 1130537662861443182) (lf 17249050849) (lf 17249050849)))) (node (node (node (lf 7158066364012550996100) (lf 3391803) (lf 8781388846397831544844) (lf 7158066364012550996100)) (node (lf 1400995) (lf 14362001475) (lf 1400995) (lf 1400995)) (node (lf 114912455598217) (lf 1144031961552699432) (lf 114912455598217) (lf 114912455598217)) (node (lf 16443613413) (lf 118757658902550) (lf 16443613413) (lf 16443613413))) (node (node (lf 11476770955) (lf 3506545) (lf 8707601875600417259542) (lf 11476770955)) (node (lf 16308936883) (lf 918817891967942680) (lf 16308936883) (lf 16308936883)) (node (lf 1744981) (lf 963882476215304238) (lf 1744981) (lf 1744981)) (node (lf 138554371768524) (lf 1130537657895387172) (lf 138554371768524) (lf 138554371768524))) (node (node (lf 99516339626131) (lf 954852741669879836) (lf 1153049056546455584) (lf 99516339626131)) (node (lf 9076626847213796245654) (lf 10469343260) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 8265118743802991411352) (lf 138551887888456) (lf 8265118743802991411352) (lf 8265118743802991411352)) (node (lf 140204310192311) (lf 1130531063107223622) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 84122774184073) (lf 548908) (lf 1071971072872398904) (lf 84122774184073)) (node (lf 2089151) (lf 1008893184392413214) (lf 2089151) (lf 2089151)) (node (lf 15101321431) (lf 1098963530357309448) (lf 15101321431) (lf 15101321431)) (node (lf 3211529) (lf 6789077433839769534472) (lf 3211529) (lf 3211529)))) (node (node (node (lf 10000375941) (lf 3375433) (lf 1107963581577822222) (lf 10000375941)) (node (lf 56628003282983) (lf 17046986878) (lf 56628003282983) (lf 56628003282983)) (node (lf 614411) (lf 139646432821292) (lf 614411) (lf 614411)) (node (lf 6912794663) (lf 107756703186971) (lf 6912794663) (lf 6912794663))) (node (node (lf 13758603405) (lf 3416479) (lf 828752495148040224) (lf 13758603405)) (node (lf 93091568025198314593222676) (lf 7527172385566955733016) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 134704738771141) (lf 17046683694) (lf 134704738771141) (lf 134704738771141)) (node (lf 8657952877) (lf 1130537658029604902) (lf 8657952877) (lf 8657952877))) (node (node (lf 7822230218758660702340) (lf 89620801224734) (lf 9445480653445977653284) (lf 7822230218758660702340)) (node (lf 101717040857240) (lf 98966515908636) (lf 101717040857240) (lf 101717040857240)) (node (lf 1827037) (lf 123159530176596) (lf 1827037) (lf 1827037)) (node (lf 114852675792889672658419804) (lf 138005085552756) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 237595) (lf 918841538447507508) (lf 8707908145663846449220) (lf 237595)) (node (lf 1614019) (lf 112160789856286) (lf 1614019) (lf 1614019)) (node (lf 141302345490649) (lf 1153059502712422412) (lf 141302345490649) (lf 141302345490649)) (node (lf 3375385) (lf 1107960283042938888) (lf 3375385) (lf 3375385)))) (node (node (node (lf 4764917767) (lf 3359063) (lf 1062930883167911956) (lf 4764917767)) (node (lf 31338833158153) (lf 9297861658262689251352) (lf 31338833158153) (lf 31338833158153)) (node (lf 130306155323589) (lf 1008918473160097836) (lf 130306155323589) (lf 130306155323589)) (node (lf 128108541542600) (lf 138004682096672) (lf 128108541542600) (lf 128108541542600))) (node (node (lf 1171593) (lf 107212584615960) (lf 118759604289568) (lf 1171593)) (node (lf 9002857884217955877012) (lf 9371954879332323426328) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 65426780905495) (lf 8265105214304626065460) (lf 65426780905495) (lf 65426780905495)) (node (lf 2007157) (lf 1130537659237564472) (lf 2007157) (lf 2007157))) (node (node (lf 100615582834835) (lf 1134996726899245086) (lf 1098992669294493732) (lf 100615582834835)) (node (lf 1564851) (lf 9371864809538799108124) (lf 1564851) (lf 1564851)) (node (lf 6510321749) (lf 16846094363) (lf 6510321749) (lf 6510321749)) (node (lf 115457101795695841518534718) (lf 1071984265065775208) (lf 115457101795695841518534718) (lf 115457101795695841518534718))) (node (node (lf 103914386137229) (lf 12214362166) (lf 130856380924014) (lf 103914386137229)) (node (lf 8412670172896167502018) (lf 109955994976296) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 843811) (lf 698140415546802196) (lf 843811) (lf 843811)) (node (lf 3244321) (lf 8560117987306438590472) (lf 3244321) (lf 3244321))))) (node (node (node (node (lf 1204357) (lf 3506479) (lf 9003074032256896827400) (lf 1204357)) (node (lf 53328528793625) (lf 1135019264605519939) (lf 9445804952201567518828) (lf 53328528793625)) (node (lf 114912455614661) (lf 918844280247222312) (lf 114912455614661) (lf 114912455614661)) (node (lf 7047258181) (lf 1130537656821645332) (lf 7047258181) (lf 7047258181))) (node (node (lf 9740205152083657170950) (lf 3195235) (lf 9445795896623801139220) (lf 9740205152083657170950)) (node (lf 61026049777679) (lf 83565971079192) (lf 61026049777679) (lf 61026049777679)) (node (lf 12322920488879004368910) (lf 1144013269854748718) (lf 12322920488879004368910) (lf 12322920488879004368910)) (node (lf 7315693613) (lf 114360216412196) (lf 7315693613) (lf 7315693613))) (node (node (lf 29138736029715) (lf 89620666974236) (lf 129756331606048) (lf 29138736029715)) (node (lf 105015777091735) (lf 954848888546983964) (lf 105015777091735) (lf 105015777091735)) (node (lf 9076798001593970114710) (lf 9298167919530025418806) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 1135041811574325428) (lf 1130537660042870852) (lf 1135041811574325428) (lf 1135041811574325428))) (node (node (lf 18143619768341) (lf 139646432993320) (lf 1153035864957255718) (lf 18143619768341)) (node (lf 12685058205) (lf 1134993975837786142) (lf 12685058205) (lf 12685058205)) (node (lf 9298167940976408625308) (lf 891797947497889800) (lf 9298167940976408625308) (lf 9298167940976408625308)) (node (lf 3195139) (lf 1130538762775740532) (lf 3195139) (lf 3195139)))) (node (node (node (lf 2483101701) (lf 3350935) (lf 1062963870664851468) (lf 2483101701)) (node (lf 88255274378863047984037892) (lf 15033720928) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 128107668971721) (lf 16912449576) (lf 128107668971721) (lf 128107668971721)) (node (lf 16443547813) (lf 1062934734277804054) (lf 16443547813) (lf 16443547813))) (node (node (lf 7453250302387237781643) (lf 3277173) (lf 8707691947592964833302) (lf 7453250302387237781643)) (node (lf 1482805) (lf 6715425574329711493144) (lf 1482805) (lf 1482805)) (node (lf 12544308438262509879364) (lf 1144026463994478638) (lf 12544308438262509879364) (lf 12544308438262509879364)) (node (lf 8523735087) (lf 1130504672680280102) (lf 8523735087) (lf 8523735087))) (node (node (lf 99516339658901) (lf 963877533110681628) (lf 1153051255569743904) (lf 99516339658901)) (node (lf 31339772813353) (lf 918820090991198236) (lf 31339772813353) (lf 31339772813353)) (node (lf 1008925627771322520) (lf 9298113888429124780108) (lf 1008925627771322520) (lf 1008925627771322520)) (node (lf 1112522164304265398) (lf 1130537660177088582) (lf 1112522164304265398) (lf 1112522164304265398))) (node (node (lf 119307280507017) (lf 139646432993324) (lf 9076861034940148318264) (lf 119307280507017)) (node (lf 1564857) (lf 7896017198347805163550) (lf 1564857) (lf 1564857)) (node (lf 14967038111) (lf 1153006725885853704) (lf 14967038111) (lf 14967038111)) (node (lf 3326217) (lf 8707538817509052563464) (lf 3326217) (lf 3326217)))) (node (node (node (lf 13221666949) (lf 3457357) (lf 8781695092272004923406) (lf 13221666949)) (node (lf 88859811120685952352403462) (lf 1144052852273938499) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 1679437) (lf 1008905279020367916) (lf 1679437) (lf 1679437)) (node (lf 15638257831) (lf 108856349032475) (lf 15638257831) (lf 15638257831))) (node (node (lf 25840603750411) (lf 3539325) (lf 1071946878649925664) (lf 25840603750411)) (node (lf 134702322573477) (lf 7896125281440327368728) (lf 134702322573477) (lf 134702322573477)) (node (lf 134704470204565) (lf 100067638165556) (lf 134704470204565) (lf 134704470204565)) (node (lf 202317522370664) (lf 1130512370469748792) (lf 202317522370664) (lf 202317522370664))) (node (node (lf 47830433718291) (lf 810734798842003486) (lf 8781478931584518651940) (lf 47830433718291)) (node (lf 1007677) (lf 7822239228152575868956) (lf 1007677) (lf 1007677)) (node (lf 1810587) (lf 123159664394326) (lf 1810587) (lf 1810587)) (node (lf 141304224719085) (lf 138004280311912) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 1286299) (lf 963869282075697204) (lf 118761216065606) (lf 1286299)) (node (lf 1613893) (lf 9298113863140357341214) (lf 1613893) (lf 1613893)) (node (lf 141302345474257) (lf 738675560569667598) (lf 141302345474257) (lf 141302345474257)) (node (lf 3391773) (lf 972867688592605192) (lf 3391773) (lf 3391773)))) (node (node (node (lf 11208302727) (lf 3490135) (lf 936838892378947604) (lf 11208302727)) (node (lf 1400875) (lf 711652307095502872) (lf 1400875) (lf 1400875)) (node (lf 130305886822541) (lf 14227767340) (lf 130305886822541) (lf 130305886822541)) (node (lf 15638249672) (lf 135250333057056) (lf 15638249672) (lf 15638249672))) (node (node (lf 14026907785) (lf 900827138058944536) (lf 1107986671322202144) (lf 14026907785)) (node (lf 31339772698647) (lf 711654505716105244) (lf 31339772698647) (lf 31339772698647)) (node (lf 12618104419007622332438) (lf 9371954894725486215220) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 13724936101522781798484) (lf 891820488761327684) (lf 13724936101522781798484) (lf 13724936101522781798484))) (node (node (lf 118208171548823) (lf 10939105320) (lf 1062968270321975332) (lf 118208171548823)) (node (lf 1466539) (lf 117658213859356) (lf 1466539) (lf 1466539)) (node (lf 6241820749) (lf 698136016694919176) (lf 6241820749) (lf 6241820749)) (node (lf 9445881521099734106302) (lf 1130538761970434152) (lf 9445881521099734106302) (lf 9445881521099734106302))) (node (node (lf 990895282651873428) (lf 1144014371850010678) (lf 1108013065641574504) (lf 990895282651873428)) (node (lf 8412670172895966150788) (lf 123151745122344) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 1990885) (lf 1130494775867523092) (lf 1990885) (lf 1990885)) (node (lf 3309861) (lf 936856483759947784) (lf 3309861) (lf 3309861))))) (node (node (node (node (lf 1204359) (lf 3359031) (lf 9445804897225986129928) (lf 1204359)) (node (lf 1297089471455674392) (lf 963886874261880899) (lf 1297089471455674392) (lf 1297089471455674392)) (node (lf 119311039013063) (lf 1144024264971190312) (lf 119311039013063) (lf 119311039013063)) (node (lf 7315693605) (lf 137998775877654) (lf 7315693605) (lf 7315693605))) (node (node (lf 10268778629) (lf 3211625) (lf 891795194289324054) (lf 10268778629)) (node (lf 11142328850567594852366) (lf 918817891967926296) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 15101206729) (lf 1008906378532012078) (lf 15101206729) (lf 15101206729)) (node (lf 68726792233005) (lf 138003206144036) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 46732801155093) (lf 85766403637276) (lf 127557845188640) (lf 46732801155093)) (node (lf 135802102669463) (lf 1134992876326158364) (lf 135802102669463) (lf 135802102669463)) (node (lf 123709622509769) (lf 9372080996614564446262) (lf 123709622509769) (lf 123709622509769)) (node (lf 69826975031351) (lf 1153029265337311300) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 31338296188951) (lf 100060054863916) (lf 8781713119864653971494) (lf 31338296188951)) (node (lf 4228309039) (lf 954849988058644510) (lf 4228309039) (lf 4228309039)) (node (lf 8523620447) (lf 118757658787848) (lf 8523620447) (lf 8523620447)) (node (lf 3318163) (lf 8559928836122088685576) (lf 3318163) (lf 3318163)))) (node (node (node (lf 4630618117) (lf 3260741) (lf 8781713105571002810380) (lf 4630618117)) (node (lf 98967120789636) (lf 1135030259721961539) (lf 98967120789636) (lf 98967120789636)) (node (lf 8560262142083443769540) (lf 100059182383148) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 7986815079) (lf 1153059503383511062) (lf 7986815079) (lf 7986815079))) (node (node (lf 42334217805837) (lf 3277175) (lf 1153035863883513878) (lf 42334217805837)) (node (lf 64325255864357) (lf 98966247473176) (lf 64325255864357) (lf 64325255864357)) (node (lf 12544308438262509764628) (lf 1144030862041055278) (lf 12544308438262509764628) (lf 12544308438262509764628)) (node (lf 8523735087) (lf 138002669289510) (lf 8523735087) (lf 8523735087))) (node (node (lf 117110136316053) (lf 13087506460) (lf 1153055653616320544) (lf 117110136316053)) (node (lf 11511025036863824265240) (lf 10469359644) (lf 11511025036863824265240) (lf 11511025036863824265240)) (node (lf 761883) (lf 123158993305676) (lf 761883) (lf 761883)) (node (lf 1024123) (lf 1153059506604736582) (lf 1024123) (lf 1024123))) (node (node (lf 119309428007061) (lf 109964249595950) (lf 972886384317087812) (lf 119309428007061)) (node (lf 2105533) (lf 7527091324072197799966) (lf 2105533) (lf 2105533)) (node (lf 70925010313249) (lf 882790748511567884) (lf 70925010313249) (lf 70925010313249)) (node (lf 3211535) (lf 828737101985218568) (lf 3211535) (lf 3211535)))) (node (node (node (lf 1006706695) (lf 3457359) (lf 9445840929321540042766) (lf 1006706695)) (node (lf 1035927981061849222) (lf 702645107706527768) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 12249052438445024641036) (lf 954863182198259756) (lf 12249052438445024641036) (lf 12249052438445024641036)) (node (lf 16577781959) (lf 16846028832) (lf 16577781959) (lf 16577781959))) (node (node (lf 3154370575) (lf 3441023) (lf 114360349671456) (lf 3154370575)) (node (lf 101716973625493) (lf 116558433779736) (lf 101716973625493) (lf 101716973625493)) (node (lf 9002984002601856041108) (lf 9371846808334429126708) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 1990771) (lf 138003206307896) (lf 1990771) (lf 1990771))) (node (node (lf 30238650327059) (lf 954849988058832926) (lf 8707745998485074772004) (lf 30238650327059)) (node (lf 1007679) (lf 9297978754052024352796) (lf 1007679) (lf 1007679)) (node (lf 1826971) (lf 139652339056726) (lf 1826971) (lf 1826971)) (node (lf 9445872513900345000124) (lf 134154915373172) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 1286173) (lf 13087703092) (lf 1044953874094161990) (lf 1286173)) (node (lf 97926681079912863791333380) (lf 9371909846634584522782) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1153045214564942032) (lf 138002669092878) (lf 1153045214564942032) (lf 1153045214564942032)) (node (lf 3522845) (lf 6789149491433807593480) (lf 3522845) (lf 3522845)))) (node (node (node (lf 13355835527) (lf 3440987) (lf 8560117993903508357140) (lf 13355835527)) (node (lf 128654337392778) (lf 7895918115857467949080) (lf 128654337392778) (lf 128654337392778)) (node (lf 8707854109071898132620) (lf 1144031961552699436) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 16040960235) (lf 140746079297568) (lf 16040960235) (lf 16040960235))) (node (node (lf 1204243) (lf 954870333587488792) (lf 118760409694240) (lf 1204243)) (node (lf 65424633258007) (lf 6715326497336932417564) (lf 65424633258007) (lf 65424633258007)) (node (lf 119311441748119) (lf 7822338321638029361206) (lf 119311441748119) (lf 119311441748119)) (node (lf 13724936101521842143284) (lf 114362363895876) (lf 13724936101521842143284) (lf 13724936101521842143284))) (node (node (lf 100615985488019) (lf 109955994943523) (lf 8781713118765142343716) (lf 100615985488019)) (node (lf 2056347) (lf 9298167905236374257692) (lf 2056347) (lf 2056347)) (node (lf 6241755165) (lf 698140414741495816) (lf 6241755165) (lf 6241755165)) (node (lf 2105473) (lf 1130534364192292972) (lf 2105473) (lf 2105473))) (node (node (lf 18144022421519) (lf 963880284506996808) (lf 1153051260938616940) (lf 18144022421519)) (node (lf 118210990497927) (lf 376872) (lf 118210990497927) (lf 118210990497927)) (node (lf 1990887) (lf 1130512368053829652) (lf 1990887) (lf 1990887)) (node (lf 3309863) (lf 8707754990291166740488) (lf 3309863) (lf 3309863))))) (node (node (node (node (lf 1335435) (lf 3178809) (lf 1071933684510359564) (lf 1335435)) (node (lf 352291) (lf 14228676692) (lf 352291) (lf 352291)) (node (lf 119310502125705) (lf 14227767336) (lf 119310502125705) (lf 119310502125705)) (node (lf 15906709733) (lf 882790749182656534) (lf 15906709733) (lf 15906709733))) (node (node (lf 900803497552822404) (lf 3375473) (lf 1071939182068498454) (lf 900803497552822404)) (node (lf 3557187603) (lf 10200907800) (lf 3557187603) (lf 3557187603)) (node (lf 14430150867) (lf 13422362670) (lf 14430150867) (lf 14430150867)) (node (lf 138554371817700) (lf 1071946878649925659) (lf 138554371817700) (lf 138554371817700))) (node (node (lf 83418980840616371656237060) (lf 819740898585133084) (lf 140751984918560) (lf 83418980840616371656237060)) (node (lf 135801968320663) (lf 918820090991181852) (lf 135801968320663) (lf 135801968320663)) (node (lf 123709622493337) (lf 117661166649416) (lf 123709622493337) (lf 123709622493337)) (node (lf 140204310421719) (lf 118760543928347) (lf 140204310421719) (lf 140204310421719))) (node (node (lf 31337759285257) (lf 116553870237740) (lf 9445804913718660546598) (lf 31337759285257)) (node (lf 8523341871) (lf 1134993975837818910) (lf 8523341871) (lf 8523341871)) (node (lf 6376054815) (lf 1062934733338279944) (lf 6376054815) (lf 6376054815)) (node (lf 3482023) (lf 936830095480487944) (lf 3482023) (lf 3482023)))) (node (node (node (lf 9463472261) (lf 3211591) (lf 738668406630514702) (lf 9463472261)) (node (lf 1026919682161262724) (lf 1144037463741677664) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 8560262142083443769480) (lf 117653515911212) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 7449927751) (lf 91269867290656) (lf 7449927751) (lf 7449927751))) (node (node (lf 13758472331) (lf 3187075) (lf 9076861016248450646038) (lf 13758472331)) (node (lf 93089501971846011145191444) (lf 8264961083723387158552) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 134704470319301) (lf 15033172014) (lf 134704470319301) (lf 134704470319301)) (node (lf 17047609578) (lf 1130531060959739942) (lf 17047609578) (lf 17047609578))) (node (node (lf 117110136283269) (lf 1144021518205829148) (lf 972868789983297572) (lf 117110136283269)) (node (lf 12416639157) (lf 7379508363183486566428) (lf 12416639157) (lf 12416639157)) (node (lf 680011) (lf 139651667968076) (lf 680011) (lf 680011)) (node (lf 2056435) (lf 138004280246376) (lf 2056435) (lf 2056435))) (node (node (lf 972878684850667668) (lf 548910) (lf 1071971073677705284) (lf 972878684850667668)) (node (lf 565315) (lf 109961766567966) (lf 565315) (lf 565315)) (node (lf 12987084341976450695200) (lf 138003205947404) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 3162391) (lf 118756382867464) (lf 3162391) (lf 3162391)))) (node (node (node (lf 1543626759) (lf 3391829) (lf 972859992816402452) (lf 1543626759)) (node (lf 57727112241189) (lf 7526974227183351070744) (lf 57727112241189) (lf 57727112241189)) (node (lf 12249124504285601103884) (lf 13422362668) (lf 12249124504285601103884) (lf 12249124504285601103884)) (node (lf 1908841) (lf 138004279394336) (lf 1908841) (lf 1908841))) (node (node (lf 86871016292486) (lf 702645109250031640) (lf 1071947978161569824) (lf 86871016292486)) (node (lf 6936804533563976614036) (lf 9298122867041077215256) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 65426781003847) (lf 9298077846437966217268) (lf 65426781003847) (lf 65426781003847)) (node (lf 16443662547) (lf 1130533261190987832) (lf 16443662547) (lf 16443662547))) (node (node (lf 84022336846697872777953286) (lf 1008913529518686238) (lf 118761215787044) (lf 84022336846697872777953286)) (node (lf 1548467) (lf 7896125283639350624284) (lf 1548467) (lf 1548467)) (node (lf 2056395) (lf 9372081019704308629600) (lf 2056395) (lf 2056395)) (node (lf 70927023792239) (lf 140751984918651) (lf 70927023792239) (lf 70927023792239))) (node (node (lf 85837127537679366701088780) (lf 918834384642531382) (lf 9076861042636729712710) (lf 85837127537679366701088780)) (node (lf 112713432342661) (lf 138549069316126) (lf 112713432342661) (lf 112713432342661)) (node (lf 942181) (lf 1062934733740933134) (lf 942181) (lf 942181)) (node (lf 3473695) (lf 8707610875103090622472) (lf 3473695) (lf 3473695)))) (node (node (node (lf 7305658333200028598407) (lf 3318163) (lf 936857584076898324) (lf 7305658333200028598407)) (node (lf 11068316684945203691532) (lf 9371657641756916432920) (lf 11068316684945203691532) (lf 11068316684945203691532)) (node (lf 5033746447) (lf 16912449580) (lf 5033746447) (lf 5033746447)) (node (lf 16040943787) (lf 1130494776941264932) (lf 16040943787) (lf 16040943787))) (node (node (lf 82814444134824463330082835) (lf 10201096216) (lf 1153029265336860704) (lf 82814444134824463330082835)) (node (lf 93696104730989123407855638) (lf 8264852999531353325596) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 119311441649815) (lf 9298077847537477845046) (lf 119311441649815) (lf 119311441649815)) (node (lf 139104664461493) (lf 118760410144836) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 118209782210711) (lf 112163272884264) (lf 9076870031144286797860) (lf 118209782210711)) (node (lf 4094074909) (lf 9372080982320913285148) (lf 4094074909) (lf 4094074909)) (node (lf 16980386013) (lf 738675560167014408) (lf 16980386013) (lf 16980386013)) (node (lf 8658067553) (lf 1108015261108060268) (lf 8658067553) (lf 8658067553))) (node (node (lf 122608365592727) (lf 1144024269602144328) (lf 1108015265201700972) (lf 122608365592727)) (node (lf 8486466154191170060422) (lf 954862082686615592) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 1925315) (lf 118757658886164) (lf 1925315) (lf 1925315)) (node (lf 3440941) (lf 1071971069651173384) (lf 3440941) (lf 3440941)))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 3408175) (lf 8781695088973470040072) (lf 77978150488493595035746308)) (node (lf 8191210140077751713934) (lf 13690830915) (lf 9445804950002544263272) (lf 8191210140077751713934)) (node (lf 57729259986953) (lf 1008906378532012072) (lf 57729259986953) (lf 57729259986953)) (node (lf 1876069) (lf 1130533258775068692) (lf 1876069) (lf 1876069))) (node (node (lf 9740205143286557491204) (lf 3490145) (lf 1153040261795807252) (lf 9740205143286557491204)) (node (lf 11068532865973856010252) (lf 1008889885857480728) (lf 11068532865973856010252) (lf 11068532865973856010252)) (node (lf 1504262753647902734) (lf 1008905279020367918) (lf 1504262753647902734) (lf 1504262753647902734)) (node (lf 7315742765) (lf 891802896575283236) (lf 7315742765) (lf 7315742765))) (node (node (lf 14161207443) (lf 1143997876692082712) (lf 1153030364848504864) (lf 14161207443)) (node (lf 101717107957911) (lf 85764994301980) (lf 101717107957911) (lf 101717107957911)) (node (lf 9076798002144061571222) (lf 9298122883533751631926) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 1135041812513849524) (lf 1130533261996294212) (lf 1135041812513849524) (lf 1135041812513849524))) (node (node (lf 7896026205551489900678) (lf 138549404860456) (lf 9445561719338782097446) (lf 7896026205551489900678)) (node (lf 1548469) (lf 918821190502776862) (lf 1548469) (lf 1548469)) (node (lf 16980353229) (lf 1130504670667014152) (lf 16980353229) (lf 16980353229)) (node (lf 141304291885280) (lf 1108016358136594459) (lf 141304291885280) (lf 141304291885280)))) (node (node (node (lf 1089541) (lf 3440955) (lf 8560036924712169029644) (lf 1089541)) (node (lf 1466531) (lf 14362894422) (lf 1466531) (lf 1466531)) (node (lf 128107668906181) (lf 15033172008) (lf 128107668906181) (lf 128107668906181)) (node (lf 15906676933) (lf 138003206029334) (lf 15906676933) (lf 15906676933))) (node (node (lf 13624254603) (lf 3539313) (lf 972868789043773462) (lf 13624254603)) (node (lf 12282388627) (lf 10200924184) (lf 12282388627) (lf 12282388627)) (node (lf 46734814781461) (lf 1008918473160097838) (lf 46734814781461) (lf 46734814781461)) (node (lf 1957999) (lf 1130538757407031332) (lf 1957999) (lf 1957999))) (node (node (lf 117108525670547) (lf 954848888547205148) (lf 1071986461069115424) (lf 117108525670547)) (node (lf 9076653869361651826838) (lf 1134992876326191132) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1008925627905638552) (lf 139651399532616) (lf 1008925627905638552) (lf 1008925627905638552)) (node (lf 1144050111280365782) (lf 1062958374113345606) (lf 1144050111280365782) (lf 1144050111280365782))) (node (node (lf 101715094462613) (lf 1597484) (lf 8707908139066776682552) (lf 101715094462613)) (node (lf 12819292319) (lf 10603577374) (lf 12819292319) (lf 12819292319)) (node (lf 17114603743) (lf 1130537656016338952) (lf 17114603743) (lf 17114603743)) (node (lf 3227913) (lf 936831194992132104) (lf 3227913) (lf 3227913)))) (node (node (node (lf 11074117765) (lf 3375437) (lf 936838891976294414) (lf 11074117765)) (node (lf 88858040197222780681601030) (lf 17046683715) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 15772262603) (lf 918833285130780716) (lf 15772262603) (lf 15772262603)) (node (lf 16040927463) (lf 107762541953056) (lf 16040927463) (lf 16040927463))) (node (node (lf 112710479093893) (lf 3441021) (lf 114360215437344) (lf 112710479093893)) (node (lf 101716973740197) (lf 109961363914776) (lf 101716973740197) (lf 101716973740197)) (node (lf 119311307415701) (lf 1144052852273938478) (lf 119311307415701) (lf 119311307415701)) (node (lf 8657952873) (lf 1153059504457252902) (lf 8657952873) (lf 8657952873))) (node (node (lf 7822230220957683957892) (lf 86865915248670) (lf 936849888569131044) (lf 7822230220957683957892)) (node (lf 516157) (lf 9297969746852769595420) (lf 516157) (lf 516157)) (node (lf 1810643) (lf 138552693194836) (lf 1810643) (lf 1810643)) (node (lf 114852675792889672658288700) (lf 138005219770486) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 253979) (lf 954862087988478004) (lf 8781695121958818873412) (lf 253979)) (node (lf 1630403) (lf 9298077834343338311710) (lf 1630403) (lf 1630403)) (node (lf 141302345490641) (lf 698140415144149006) (lf 141302345490641) (lf 141302345490641)) (node (lf 3424537) (lf 6125057697579801018376) (lf 3424537) (lf 3424537)))) (node (node (node (lf 4765048839) (lf 3408215) (lf 1071938082556870676) (lf 4765048839)) (node (lf 57728185999397) (lf 9371648634557661675544) (lf 57728185999397) (lf 57728185999397)) (node (lf 114912724033677) (lf 13690830892) (lf 114912724033677) (lf 114912724033677)) (node (lf 15638249700) (lf 134150821412896) (lf 15638249700) (lf 15638249700))) (node (node (lf 14026924169) (lf 810731500307120152) (lf 1044936275599491104) (lf 14026924169)) (node (lf 9002857885867424645268) (lf 138548666662936) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 12618104422856248672326) (lf 117659824472116) (lf 12618104422856248672326) (lf 12618104422856248672326)) (node (lf 68727329415253) (lf 1130538758749208632) (lf 68727329415253) (lf 68727329415253))) (node (node (lf 118207768879251) (lf 1134993975838007326) (lf 1107999868549251108) (lf 118207768879251)) (node (lf 1564843) (lf 116558702215196) (lf 1564843) (lf 1564843)) (node (lf 6510321741) (lf 129752774959212) (lf 6510321741) (lf 6510321741)) (node (lf 141304358953199) (lf 1130534363923857512) (lf 141304358953199) (lf 141304358953199))) (node (node (lf 121506572181645) (lf 13087719478) (lf 134154915807348) (lf 121506572181645)) (node (lf 7822338331541218279556) (lf 112155286667304) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 106994141370981130044981282) (lf 85222083526676) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3178789) (lf 8707691939896383438856) (lf 3178789) (lf 3178789))))) (node (node (node (node (lf 1335429) (lf 3522863) (lf 9076861008551869251592) (lf 1335429)) (node (lf 53328528777241) (lf 1135019269370642508) (lf 9076897092324469669996) (lf 53328528777241)) (node (lf 119310502125765) (lf 1008916274136809512) (lf 119310502125765) (lf 119310502125765)) (node (lf 7047258149) (lf 1153006726691160084) (lf 7047258149) (lf 7047258149))) (node (node (lf 9740205152083657170948) (lf 3309923) (lf 738672804677025814) (lf 9740205152083657170948)) (node (lf 11142112669538808283150) (lf 810731499300421656) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 123709085556937) (lf 900819985864507438) (lf 123709085556937) (lf 123709085556937)) (node (lf 8389501005) (lf 114360216150052) (lf 8389501005) (lf 8389501005))) (node (node (lf 46730922074131) (lf 107212853018652) (lf 130855843250208) (lf 46730922074131)) (node (lf 135802505339063) (lf 963856087935942684) (lf 135802505339063) (lf 135802505339063)) (node (lf 123709622509781) (lf 9371954895824997842998) (lf 123709622509781) (lf 123709622509781)) (node (lf 2023543) (lf 1130538759554515012) (lf 2023543) (lf 2023543))) (node (node (lf 13745439023113) (lf 139651063988264) (lf 1044953871946678310) (lf 13745439023113)) (node (lf 16980091061) (lf 1144001175226744862) (lf 16980091061) (lf 16980091061)) (node (lf 1826911) (lf 1130512367248523272) (lf 1826911) (lf 1826911)) (node (lf 3219847) (lf 1153055655428358260) (lf 3219847) (lf 3219847)))) (node (node (node (lf 4630585349) (lf 3547567) (lf 1071971069919608844) (lf 4630585349)) (node (lf 88255274414891845003001860) (lf 15033172035) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 119311039013001) (lf 17046683688) (lf 119311039013001) (lf 119311039013001)) (node (lf 15369543845) (lf 1071941933532561430) (lf 15369543845) (lf 15369543845))) (node (node (lf 1155085) (lf 3309941) (lf 8781478923887937257494) (lf 1155085)) (node (lf 29140480991253) (lf 7379508360984463310872) (lf 29140480991253) (lf 29140480991253)) (node (lf 12544200348022960848916) (lf 963886874261880878) (lf 12544200348022960848916) (lf 12544200348022960848916)) (node (lf 909359) (lf 1130511269750145062) (lf 909359) (lf 909359))) (node (node (lf 117108525703317) (lf 1008892084880957468) (lf 1108016358136594464) (lf 117108525703317)) (node (lf 31339772813337) (lf 954848888547033116) (lf 31339772813337) (lf 31339772813337)) (node (lf 778333) (lf 117661435084876) (lf 778333) (lf 778333)) (node (lf 1144050110474928310) (lf 1130538759688732742) (lf 1144050110474928310) (lf 1144050110474928310))) (node (node (lf 119309428007063) (lf 139651063988268) (lf 9076870042139403075640) (lf 119309428007063)) (node (lf 17248542905) (lf 8264952079822667284510) (lf 17248542905) (lf 17248542905)) (node (lf 17114587295) (lf 1153059502443986952) (lf 17114587295) (lf 17114587295)) (node (lf 3178765) (lf 8781325793804024987656) (lf 3178765) (lf 3178765)))) (node (node (node (lf 13221798021) (lf 3490125) (lf 9003074035555431710734) (lf 13221798021)) (node (lf 100066766635142) (lf 1144052856904466556) (lf 100066766635142) (lf 100066766635142)) (node (lf 42336231399437) (lf 12080021548) (lf 42336231399437) (lf 42336231399437)) (node (lf 16577847527) (lf 108862053597216) (lf 16577847527) (lf 16577847527))) (node (node (lf 2080497675) (lf 3359103) (lf 1107975676205760544) (lf 2080497675)) (node (lf 134702322573461) (lf 112160387203096) (lf 134702322573461) (lf 134702322573461)) (node (lf 9003002018649834406084) (lf 9297978767246163886132) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 202318730346604) (lf 114361558589496) (lf 202318730346604) (lf 202318730346604))) (node (node (lf 30238650343447) (lf 819741998096760862) (lf 9445561718239270469668) (lf 30238650343447)) (node (lf 516147) (lf 7896026204447548293148) (lf 516147) (lf 516147)) (node (lf 1827027) (lf 9298167937122211463254) (lf 1827027) (lf 1827027)) (node (lf 139104664527037) (lf 129756868862060) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 1302683) (lf 1008905279020490804) (lf 1044949476047650886) (lf 1302683)) (node (lf 46734412161093) (lf 9371900839435329765406) (lf 46734412161093) (lf 46734412161093)) (node (lf 141302345441489) (lf 828747553117241358) (lf 141302345441489) (lf 141302345441489)) (node (lf 3440925) (lf 8560027915313891016712) (lf 3440925) (lf 3440925)))) (node (node (node (lf 13355786375) (lf 3539287) (lf 8560036929110215540756) (lf 13355786375)) (node (lf 3154485291) (lf 6641539518842936737816) (lf 3154485291) (lf 3154485291)) (node (lf 8707854109071898132676) (lf 1144030862041055276) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 15638233288) (lf 135248185573408) (lf 15638233288) (lf 15638233288))) (node (node (lf 1712269) (lf 918817891968114712) (lf 1153022668266995744) (lf 1712269)) (node (lf 65424767508519) (lf 711654505984540700) (lf 65424767508519) (lf 65424767508519)) (node (lf 103367511432038389123694614) (lf 138550545711156) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 13724936101522781798452) (lf 891820486613844036) (lf 13724936101522781798452) (lf 13724936101522781798452))) (node (node (lf 100615582834823) (lf 13086588968) (lf 1153040262869549092) (lf 100615582834823)) (node (lf 1466523) (lf 9298122869240100470812) (lf 1466523) (lf 1466523)) (node (lf 8389369941) (lf 1130481580922486792) (lf 8389369941) (lf 8389369941)) (node (lf 9445881521099733975230) (lf 1153049058358591592) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 990895282651873420) (lf 1144014369366499382) (lf 1153049061915361384) (lf 990895282651873420)) (node (lf 1630279) (lf 360488) (lf 1630279) (lf 1630279)) (node (lf 1876163) (lf 1130504671472320532) (lf 1876163) (lf 1876163)) (node (lf 3162407) (lf 972885280778911752) (lf 3162407) (lf 3162407))))) (node (node (node (node (lf 1335431) (lf 3408183) (lf 8781289767206029213708) (lf 1335431)) (node (lf 1297089471455658008) (lf 1008922871206674499) (lf 1297089471455658008) (lf 1297089471455658008)) (node (lf 128107132035271) (lf 954875276826345512) (lf 128107132035271) (lf 128107132035271)) (node (lf 7852564549) (lf 747682760361295894) (lf 7852564549) (lf 7852564549))) (node (node (lf 13490004101) (lf 3309929) (lf 118757322391574) (lf 13490004101)) (node (lf 11142328850567594819598) (lf 954846689523761176) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 123159329734856) (lf 12214255662) (lf 123159329734856) (lf 123159329734856)) (node (lf 139104127639757) (lf 1044925283906158628) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 46732801187861) (lf 810737553593761820) (lf 129756868476960) (lf 46732801187861)) (node (lf 135801968418983) (lf 1144000075715117084) (lf 135801968418983) (lf 135801968418983)) (node (lf 123709622509721) (lf 112163608428616) (lf 123709622509721) (lf 123709622509721)) (node (lf 13798732086116386390070) (lf 1153059506470518852) (lf 13798732086116386390070) (lf 13798732086116386390070))) (node (node (lf 31337759301641) (lf 109964249595948) (lf 9076861025044543668262) (lf 31337759301641)) (node (lf 4228309023) (lf 963857187447603230) (lf 4228309023) (lf 4228309023)) (node (lf 6510338079) (lf 138003205914632) (lf 6510338079) (lf 6510338079)) (node (lf 3326211) (lf 5534689829625983565832) (lf 3326211) (lf 3326211)))) (node (node (node (lf 2483200005) (lf 3293509) (lf 9076861010750892507148) (lf 2483200005)) (node (lf 125356406513826) (lf 1135030264486920288) (lf 125356406513826) (lf 125356406513826)) (node (lf 7969930299079227113608) (lf 109955994992684) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 7047274567) (lf 90170355646496) (lf 7047274567) (lf 7047274567))) (node (node (lf 9887797112474035109892) (lf 3309943) (lf 1071975468637208598) (lf 9887797112474035109892)) (node (lf 64325255864341) (lf 9297969744653746339864) (lf 64325255864341) (lf 64325255864341)) (node (lf 119311307530437) (lf 14362001454) (lf 119311307530437) (lf 119311307530437)) (node (lf 139654017663206) (lf 118758397141030) (lf 139654017663206) (lf 139654017663206))) (node (node (lf 99516339626117) (lf 1134996726765027356) (lf 1153056753127964704) (lf 99516339626117)) (node (lf 11511025036863824265240) (lf 1134992876326207516) (lf 11511025036863824265240) (lf 11511025036863824265240)) (node (lf 778323) (lf 9298167931624653324364) (lf 778323) (lf 778323)) (node (lf 1040507) (lf 14497218587) (lf 1040507) (lf 1040507))) (node (node (lf 119309428007049) (lf 116553870237742) (lf 118761216049220) (lf 119309428007049)) (node (lf 2105529) (lf 8264961087021922041886) (lf 2105529) (lf 2105529)) (node (lf 1585337444088922204) (lf 114359612309516) (lf 1585337444088922204) (lf 1585337444088922204)) (node (lf 3391763) (lf 882780298318970888) (lf 3391763) (lf 3391763)))) (node (node (node (lf 1543577607) (lf 3490127) (lf 675621310113693716) (lf 1543577607)) (node (lf 1035927981061849222) (lf 702645107840745496) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 12249124496039062568972) (lf 1008906378532012076) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 16577781927) (lf 14495776795) (lf 16577781927) (lf 16577781927))) (node (node (lf 9961448981879698046982) (lf 3473791) (lf 118758396182560) (lf 9961448981879698046982)) (node (lf 134702591025317) (lf 9371900836136794882072) (lf 134702591025317) (lf 134702591025317)) (node (lf 9003002017000365523092) (lf 7822338320538517733428) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 7986913395) (lf 1044936279022436408) (lf 7986913395) (lf 7986913395))) (node (node (lf 47830836371475) (lf 954870333990141982) (lf 936857585150640164) (lf 47830836371475)) (node (lf 417835) (lf 9371765730346996776988) (lf 417835) (lf 417835)) (node (lf 1728715) (lf 9372081014206750490710) (lf 1728715) (lf 1728715)) (node (lf 9445872513899808129212) (lf 138005085618292) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 18143888187405) (lf 1135006070465912884) (lf 1071975471858434118) (lf 18143888187405)) (node (lf 97926681115941660810297348) (lf 123155906297886) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 1153045214564909264) (lf 118757658837006) (lf 1153045214564909264) (lf 1153045214564909264)) (node (lf 3359007) (lf 936839991085285384) (lf 3359007) (lf 3359007)))) (node (node (node (lf 11208417415) (lf 3473755) (lf 8707691946493453205524) (lf 11208417415)) (node (lf 24741897609229) (lf 8264852997332330070040) (lf 24741897609229) (lf 24741897609229)) (node (lf 8707854107422429315212) (lf 15033172012) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 15906726091) (lf 140754333728800) (lf 15906726091) (lf 15906726091))) (node (node (lf 1543675923) (lf 963853888912908312) (lf 1044942872669356064) (lf 1543675923)) (node (lf 65424633159703) (lf 7526983236581629083676) (lf 65424633159703) (lf 65424633159703)) (node (lf 122610110881991) (lf 7896125297933001785398) (lf 122610110881991) (lf 122610110881991)) (node (lf 139104664576213) (lf 138002669535300) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 118208171532435) (lf 109955995164712) (lf 9003074047650059616292) (lf 118208171532435)) (node (lf 9224227824150015983770) (lf 9371954881531346681884) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 8389369885) (lf 1130485978969063432) (lf 8389369885) (lf 8389369885)) (node (lf 8658083965) (lf 1099008061853302892) (lf 8658083965) (lf 8658083965))) (node (node (lf 86441664369572614550798358) (lf 13423108168) (lf 1108016364176457838) (lf 86441664369572614550798358)) (node (lf 1035945575462789314) (lf 138546786975784) (lf 1035945575462789314) (lf 1035945575462789314)) (node (lf 1892547) (lf 114359612375060) (lf 1892547) (lf 1892547)) (node (lf 3326247) (lf 118761215557640) (lf 3326247) (lf 3326247))))) (node (node (node (node (lf 1597579) (lf 3277113) (lf 1107962482066194444) (lf 1597579)) (node (lf 417827) (lf 1135023662652096579) (lf 417827) (lf 417827)) (node (lf 128106595147913) (lf 1135023662652096552) (lf 128106595147913) (lf 128106595147913)) (node (lf 16443580645) (lf 891797948437413910) (lf 16443580645) (lf 16443580645))) (node (node (lf 1138699) (lf 3408241) (lf 1107967979624333334) (lf 1138699)) (node (lf 7717953587) (lf 1134990677302935576) (lf 7717953587) (lf 7717953587)) (node (lf 14295916691) (lf 1135017065582231598) (lf 14295916691) (lf 14295916691)) (node (lf 130307833233612) (lf 1071946881670430756) (lf 130307833233612) (lf 130307833233612))) (node (node (lf 86321931657363) (lf 900827138327379996) (lf 1062977062656868384) (lf 86321931657363)) (node (lf 7010591510958326464662) (lf 954848888547016732) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 119311307448473) (lf 123158724870216) (lf 119311307448473) (lf 119311307448473)) (node (lf 140204310421687) (lf 118760544624710) (lf 140204310421687) (lf 140204310421687))) (node (node (lf 31338296188937) (lf 123151745122339) (lf 8707755016679445807160) (lf 31338296188937)) (node (lf 8523341855) (lf 1144001175226777630) (lf 8523341855) (lf 8523341855)) (node (lf 1040479) (lf 1130533257969762312) (lf 1040479) (lf 1040479)) (node (lf 3514795) (lf 972858892499451912) (lf 3514795) (lf 3514795)))) (node (node (node (lf 10000343173) (lf 3260743) (lf 747675606019473422) (lf 10000343173)) (node (lf 1368103) (lf 16912769148) (lf 1368103) (lf 1368103)) (node (lf 8560262142083443753096) (lf 123151745138732) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 7449927719) (lf 137999849668640) (lf 7449927719) (lf 7449927719))) (node (node (lf 112710479093899) (lf 3219847) (lf 9445795897723312766998) (lf 112710479093899)) (node (lf 93091568025198314593337380) (lf 100065759117336) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 121510599237829) (lf 1135030259721961518) (lf 121510599237829) (lf 121510599237829)) (node (lf 17047609574) (lf 1062940781927301158) (lf 17047609574) (lf 17047609574))) (node (node (lf 6641530511650192507012) (lf 89620801191966) (lf 8560036937906308562980) (lf 6641530511650192507012)) (node (lf 101717107974297) (lf 7527082315773431414812) (lf 101717107974297) (lf 101717107974297)) (node (lf 1007691) (lf 9372081008709192351820) (lf 1007691) (lf 1007691)) (node (lf 2056427) (lf 129756331991148) (lf 2056427) (lf 2056427))) (node (node (lf 972878684850667656) (lf 138546787147822) (lf 1153035866970521668) (lf 972878684850667656)) (node (lf 581699) (lf 7822338308443889827870) (lf 581699) (lf 581699)) (node (lf 1585337444088922144) (lf 1044920335097200652) (lf 1585337444088922144) (lf 1585337444088922144)) (node (lf 3211543) (lf 1044909887320227848) (lf 3211543) (lf 3211543)))) (node (node (node (lf 2617368583) (lf 3424597) (lf 828743699054985236) (lf 2617368583)) (node (lf 31338833174537) (lf 7822122132363240767512) (lf 31338833174537) (lf 31338833174537)) (node (lf 114912724082885) (lf 1144024264971190316) (lf 114912724082885) (lf 114912724082885)) (node (lf 57731139051561) (lf 129752774836256) (lf 57731139051561) (lf 57731139051561))) (node (node (lf 9597722761) (lf 878287699444989976) (lf 1107976775717404704) (lf 9597722761)) (node (lf 9002857885867424759972) (lf 9371909843336049639448) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 47834326425623) (lf 9371864822732938641460) (lf 47834326425623) (lf 47834326425623)) (node (lf 16443662515) (lf 1071957873766367259) (lf 16443662515) (lf 16443662515))) (node (node (lf 84023517438318590189256710) (lf 10603487262) (lf 1044949473765949476) (lf 84023517438318590189256710)) (node (lf 1548459) (lf 8265060165114212745244) (lf 1548459) (lf 1548459)) (node (lf 1663131) (lf 139654889193596) (lf 1663131) (lf 1663131)) (node (lf 115457138711704186634747998) (lf 140754334449792) (lf 115457138711704186634747998) (lf 115457138711704186634747998))) (node (node (lf 85837127663781805736280084) (lf 954863182198366262) (lf 9445840960107865620550) (lf 85837127663781805736280084)) (node (lf 117111478853765) (lf 139648580960286) (lf 117111478853765) (lf 117111478853765)) (node (lf 827459) (lf 1071941932995690510) (lf 827459) (lf 827459)) (node (lf 3490079) (lf 9445480638052814864392) (lf 3490079) (lf 3490079)))) (node (node (node (lf 1122313) (lf 3375457) (lf 1044949472692207636) (lf 1122313)) (node (lf 11068532865973856059428) (lf 83565836828696) (lf 11068532865973856059428) (lf 11068532865973856059428)) (node (lf 6375923727) (lf 17046683692) (lf 6375923727) (lf 6375923727)) (node (lf 15772246187) (lf 828752501791981604) (lf 15772246187) (lf 15772246187))) (node (node (lf 10134659219) (lf 13087473688) (lf 114362497417248) (lf 10134659219)) (node (lf 93696104703966975552176150) (lf 86871887822876) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 135804250415255) (lf 116560447045686) (lf 135804250415255) (lf 135804250415255)) (node (lf 139104664330421) (lf 138003206406212) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 6715326495144419672198) (lf 116553870016547) (lf 9445804912619148918820) (lf 6715326495144419672198)) (node (lf 8389107765) (lf 86864371712030) (lf 8389107765) (lf 8389107765)) (node (lf 15101304989) (lf 1130493675550572552) (lf 15101304989) (lf 15101304989)) (node (lf 141304359002337) (lf 1108015258960576620) (lf 141304359002337) (lf 141304359002337))) (node (node (lf 855771350710796430) (lf 954875276826345539) (lf 1108016364713328750) (lf 855771350710796430)) (node (lf 1035945575395639430) (lf 1008905279020367912) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 1925283) (lf 138003206012948) (lf 1925283) (lf 1925283)) (node (lf 3457325) (lf 1153035862943989768) (lf 3457325) (lf 3457325)))))) (node (node (node (node (node (lf 1106053) (lf 3440943) (lf 9445777875628221857800) (lf 1106053)) (node (lf 18144022470681) (lf 13691805772) (lf 9003083094431732973676) (lf 18144022470681)) (node (lf 57729259970569) (lf 12214255656) (lf 57729259970569) (lf 57729259970569)) (node (lf 7315726437) (lf 1071941933398343700) (lf 7315726437) (lf 7315726437))) (node (node (lf 9740205152082650513412) (lf 3514795) (lf 9003074038853966594068) (lf 9740205152082650513412)) (node (lf 25841409253391) (lf 10200875032) (lf 25841409253391) (lf 25841409253391)) (node (lf 1504262754990112782) (lf 12080021550) (lf 1504262754990112782) (lf 1504262754990112782)) (node (lf 68726792478797) (lf 1130512369127571492) (lf 68726792478797) (lf 68726792478797))) (node (node (lf 7748434236364146507923) (lf 711654507528044572) (lf 14497218592) (lf 7748434236364146507923)) (node (lf 135802102669491) (lf 810733698323644444) (lf 135802102669491) (lf 135802102669491)) (node (lf 9076770979996205891734) (lf 9371909859828724056118) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 1103514964915290292) (lf 1130534361507938372) (lf 1103514964915290292) (lf 1103514964915290292))) (node (node (lf 7896026205551422750854) (lf 138551552344104) (lf 1044949473900167206) (lf 7896026205551422750854)) (node (lf 1548445) (lf 1008893184392364062) (lf 1548445) (lf 1548445)) (node (lf 14832738461) (lf 882790748243132424) (lf 14832738461) (lf 14832738461)) (node (lf 3162371) (lf 1130538762373087342) (lf 3162371) (lf 3162371)))) (node (node (node (lf 872488965) (lf 3473723) (lf 8560117989505461846028) (lf 872488965)) (node (lf 1351717) (lf 1135024762163740739) (lf 1351717) (lf 1351717)) (node (lf 119310502109321) (lf 1135030259721961512) (lf 119310502109321) (lf 119310502109321)) (node (lf 15906676901) (lf 1044920335768289302) (lf 15906676901) (lf 15906676901))) (node (node (lf 11476787339) (lf 3178869) (lf 8707610882799672016918) (lf 11476787339)) (node (lf 16308953267) (lf 1134990677302951960) (lf 16308953267) (lf 16308953267)) (node (lf 51132995510293) (lf 13690830894) (lf 51132995510293) (lf 51132995510293)) (node (lf 8523735147) (lf 1153059504323035172) (lf 8523735147) (lf 8523735147))) (node (node (lf 117110136283283) (lf 954870333855924252) (lf 1099008059235991584) (lf 117110136283283)) (node (lf 9076653868811560468630) (lf 1144000075715149852) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 977398781112287384) (lf 9372081006510169096264) (lf 977398781112287384) (lf 977398781112287384)) (node (lf 1144050111280365750) (lf 1130533262130511942) (lf 1144050111280365750) (lf 1144050111280365750))) (node (node (lf 119307280507029) (lf 138549404860460) (lf 9445777902016500924472) (lf 119307280507029)) (node (lf 17114325175) (lf 1144001175226794014) (lf 17114325175) (lf 17114325175)) (node (lf 15101321375) (lf 1107970729612066824) (lf 15101321375) (lf 15101321375)) (node (lf 3260681) (lf 972859992011096072) (lf 3260681) (lf 3260681)))) (node (node (node (lf 13221601413) (lf 3391821) (lf 1044949472289554446) (lf 13221601413)) (node (lf 88859811084653856798556166) (lf 17047249022) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 13758980235) (lf 954862082686615596) (lf 13758980235) (lf 13758980235)) (node (lf 16577798375) (lf 107760394469408) (lf 16577798375) (lf 16577798375))) (node (node (lf 918820095354028164) (lf 3473789) (lf 1044925280483049504) (lf 918820095354028164)) (node (lf 101716973740181) (lf 9298059816646293913624) (lf 101716973740181) (lf 101716973740181)) (node (lf 134704738771093) (lf 7527091336166825705524) (lf 134704738771093) (lf 134704738771093)) (node (lf 8657936489) (lf 1130511270958104632) (lf 8657936489) (lf 8657936489))) (node (node (lf 7822230220957885309060) (lf 89620801241118) (lf 8560118002699601379364) (lf 7822230220957885309060)) (node (lf 499755) (lf 9371756723147742019612) (lf 499755) (lf 499755)) (node (lf 1810635) (lf 139652204838996) (lf 1810635) (lf 1810635)) (node (lf 114852675792889672121417788) (lf 140754334384256) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 221203) (lf 954862082686738484) (lf 9003074065242245660740) (lf 221203)) (node (lf 1663171) (lf 9371864810638310735902) (lf 1663171) (lf 1663171)) (node (lf 123709890961617) (lf 85221680873486) (lf 123709890961617) (lf 123709890961617)) (node (lf 3522841) (lf 6789140484234552836104) (lf 3522841) (lf 3522841)))) (node (node (node (lf 9597689991) (lf 3424599) (lf 1107966880112705556) (lf 9597689991)) (node (lf 57727112224777) (lf 711652306692849688) (lf 57727112224777) (lf 57727112224777)) (node (lf 130306155323533) (lf 1135019264605519916) (lf 130306155323533) (lf 130306155323533)) (node (lf 128108541542600) (lf 138005084799008) (lf 128108541542600) (lf 128108541542600))) (node (node (lf 1712271) (lf 819738699561877528) (lf 1062950674377408544) (lf 1712271)) (node (lf 1499191) (lf 139648178307096) (lf 1499191) (lf 1499191)) (node (lf 12617996332616565440534) (lf 123157382692916) (lf 12617996332616565440534) (lf 12617996332616565440534)) (node (lf 64329148440629) (lf 1153059505665212472) (lf 64329148440629) (lf 64329148440629))) (node (node (lf 87421443301511) (lf 1144001175226966046) (lf 1153035864823037988) (lf 87421443301511)) (node (lf 1564827) (lf 9298113862040845713436) (lf 1564827) (lf 1564827)) (node (lf 8389402717) (lf 138005084799003) (lf 8389402717) (lf 8389402717)) (node (lf 141304358953183) (lf 1099005862830047336) (lf 141304358953183) (lf 141304358953183))) (node (node (lf 846763051944411276) (lf 1135007172595253302) (lf 1062977069367787624) (lf 846763051944411276)) (node (lf 8412634141899923931268) (lf 116553870049320) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 1892581) (lf 137998641659924) (lf 1892581) (lf 1892581)) (node (lf 3195173) (lf 8781478916191355863048) (lf 3195173) (lf 3195173))))) (node (node (node (node (lf 1597573) (lf 3391797) (lf 9445795890026731372552) (lf 1597573)) (node (lf 1297054836638056472) (lf 1144026463994478659) (lf 9445840982098098176110) (lf 1297054836638056472)) (node (lf 128106595147973) (lf 13422362664) (lf 128106595147973) (lf 128106595147973)) (node (lf 7852630117) (lf 1153059503249293332) (lf 7852630117) (lf 7852630117))) (node (node (lf 10268778631) (lf 3342691) (lf 747680004065984534) (lf 10268778631)) (node (lf 11142328850567594852390) (lf 819738698689380376) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 14027432137) (lf 954863182198259758) (lf 14027432137) (lf 14027432137)) (node (lf 8389500973) (lf 138002669273124) (lf 8389500973) (lf 8389500973))) (node (node (lf 29139004497941) (lf 89620667007004) (lf 135253889826848) (lf 29139004497941)) (node (lf 101717107859607) (lf 1008892084880736284) (lf 101717107859607) (lf 101717107859607)) (node (lf 119311441764553) (lf 138550679928886) (lf 119311441764553) (lf 119311441764553)) (node (lf 69826975260759) (lf 1153029265336860699) (lf 69826975260759) (lf 69826975260759))) (node (node (lf 31337759301653) (lf 107214463729708) (lf 8707908129171172032550) (lf 31337759301653)) (node (lf 16980091037) (lf 810734797835304990) (lf 16980091037) (lf 16980091037)) (node (lf 6510338135) (lf 114359612276744) (lf 6510338135) (lf 6510338135)) (node (lf 3260675) (lf 1153059509691744372) (lf 3260675) (lf 3260675)))) (node (node (node (lf 1409392645) (lf 3178821) (lf 1153035863212425228) (lf 1409392645)) (node (lf 88255274414894044026257412) (lf 15033983072) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 128107132035209) (lf 1144052852273938472) (lf 128107132035209) (lf 128107132035209)) (node (lf 1892455) (lf 1130534358420930582) (lf 1892455) (lf 1892455))) (node (node (lf 24740957888523) (lf 3162487) (lf 1044949472826425366) (lf 24740957888523)) (node (lf 64324987412517) (lf 7527082313574408159256) (lf 64324987412517) (lf 64324987412517)) (node (lf 12544308438262509879316) (lf 14227767342) (lf 12544308438262509879316) (lf 12544308438262509879316)) (node (lf 8523735147) (lf 1130512369261789222) (lf 8523735147) (lf 8523735147))) (node (node (lf 99516071190661) (lf 1008913529384468508) (lf 1153052355081388064) (lf 99516071190661)) (node (lf 31339772715033) (lf 963856087935991836) (lf 31339772715033) (lf 31339772715033)) (node (lf 761939) (lf 9298122895628379537484) (lf 761939) (lf 761939)) (node (lf 9372058511608756486326) (lf 1153030366660919366) (lf 9372058511608756486326) (lf 9372058511608756486326))) (node (node (lf 101715094446217) (lf 98966985670702) (lf 9445804923614265196600) (lf 101715094446217)) (node (lf 2105535) (lf 98966650126366) (lf 2105535) (lf 2105535)) (node (lf 1843297) (lf 1130484879725854732) (lf 1843297) (lf 1843297)) (node (lf 3195149) (lf 738665108095631368) (lf 3195149) (lf 3195149)))) (node (node (node (lf 7231862348606289805445) (lf 3359055) (lf 9076861011850404134926) (lf 7231862348606289805445)) (node (lf 126456052375714) (lf 5829873772398985314328) (lf 126456052375714) (lf 126456052375714)) (node (lf 59928551661581) (lf 1135006070465789996) (lf 59928551661581) (lf 59928551661581)) (node (lf 16040911047) (lf 138001997414432) (lf 16040911047) (lf 16040911047))) (node (node (lf 3154239499) (lf 3383707) (lf 1153011673150554144) (lf 3154239499)) (node (lf 103916265447589) (lf 9298077831044803428376) (lf 103916265447589) (lf 103916265447589)) (node (lf 8117540287063797563540) (lf 109963242962996) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 202318730346600) (lf 138002669436984) (lf 202318730346600) (lf 202318730346600))) (node (node (lf 47830836387863) (lf 900827138461597726) (lf 936856485638996004) (lf 47830836387863)) (node (lf 516139) (lf 8264961085922410414108) (lf 516139) (lf 516139)) (node (lf 1827019) (lf 9371954913417183887446) (lf 1827019) (lf 1827019)) (node (lf 9445872513900345131228) (lf 138004548747372) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 1269907) (lf 12080930868) (lf 1062963874557165638) (lf 1269907)) (node (lf 46734412128261) (lf 8265105202209998159902) (lf 46734412128261) (lf 46734412128261)) (node (lf 1013431976714764496) (lf 882783600545136654) (lf 1013431976714764496) (lf 1013431976714764496)) (node (lf 3473693) (lf 8707601867903835865096) (lf 3473693) (lf 3473693)))) (node (node (node (lf 10134610055) (lf 3359067) (lf 936849887495389204) (lf 10134610055)) (node (lf 3154468875) (lf 7526983234382605828120) (lf 3154468875) (lf 3154468875)) (node (lf 8117504253868195217548) (lf 14362001452) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 1925227) (lf 138005219033120) (lf 1925227) (lf 1925227))) (node (node (lf 1712265) (lf 918841536568459288) (lf 891820483057057824) (lf 1712265)) (node (lf 65424767508503) (lf 711654506118758428) (lf 65424767508503) (lf 65424767508503)) (node (lf 119311441748167) (lf 139650057355316) (lf 119311441748167) (lf 119311441748167)) (node (lf 13724936101522781667380) (lf 1130512371275055172) (lf 13724936101522781667380) (lf 13724936101522781667380))) (node (node (lf 118207768879239) (lf 10939121704) (lf 8707908128071660404772) (lf 118207768879239)) (node (lf 2056371) (lf 9371909845535072895004) (lf 2056371) (lf 2056371)) (node (lf 6241820701) (lf 698139315229851656) (lf 6241820701) (lf 6241820701)) (node (lf 9445881521099197104318) (lf 1153059508886437992) (lf 9445881521099197104318) (lf 9445881521099197104318))) (node (node (lf 8117414155484147122316) (lf 918844288233209928) (lf 1071986467645800556) (lf 8117414155484147122316)) (node (lf 5839069255) (lf 100059182383144) (lf 5839069255) (lf 5839069255)) (node (lf 1876131) (lf 882786899080019988) (lf 1876131) (lf 1876131)) (node (lf 3211559) (lf 936857583271591944) (lf 3211559) (lf 3211559))))) (node (node (node (node (lf 1597575) (lf 3424567) (lf 114358604791820) (lf 1597575)) (node (lf 303139) (lf 14228414548) (lf 303139) (lf 303139)) (node (lf 114912455614601) (lf 1008918473160097832) (lf 114912455614601) (lf 114912455614601)) (node (lf 7852564517) (lf 1130494776001740822) (lf 7852564517) (lf 7852564517))) (node (node (lf 110511187370117) (lf 3342697) (lf 1044917583901622294) (lf 110511187370117)) (node (lf 1466419) (lf 963853888912719896) (lf 1466419) (lf 1466419)) (node (lf 1728595) (lf 1144014369366392878) (lf 1728595) (lf 1728595)) (node (lf 139104127590605) (lf 1062939682415673380) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 83418980732527781374738436) (lf 810733699330375708) (lf 130856380121120) (lf 83418980732527781374738436)) (node (lf 135801968418967) (lf 85764994334748) (lf 135801968418967) (lf 135801968418967)) (node (lf 119311441666201) (lf 9298077857433082495048) (lf 119311441666201) (lf 119311441666201)) (node (lf 13798700558169410289718) (lf 114362497417243) (lf 13798700558169410289718) (lf 13798700558169410289718))) (node (node (lf 18143619751945) (lf 112161125400620) (lf 9445795906519405789222) (lf 18143619751945)) (node (lf 8523341879) (lf 1008893184392396830) (lf 8523341879) (lf 8523341879)) (node (lf 778327) (lf 1044920334828765192) (lf 778327) (lf 778327)) (node (lf 3416479) (lf 666607513789169672) (lf 3416479) (lf 3416479)))) (node (node (node (lf 4630683653) (lf 3342661) (lf 9445795892225754628108) (lf 4630683653)) (node (lf 125355399856260) (lf 1144037461594194016) (lf 125355399856260) (lf 125355399856260)) (node (lf 8560226109437932765320) (lf 112155286683692) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 7047274535) (lf 90168208162848) (lf 7047274535) (lf 7047274535))) (node (node (lf 9887797121270128132100) (lf 3342711) (lf 1153040261930024982) (lf 9887797121270128132100)) (node (lf 64325524299797) (lf 9371756720948718764056) (lf 64325524299797) (lf 64325524299797)) (node (lf 134704738771155) (lf 1135024762163740718) (lf 134704738771155) (lf 134704738771155)) (node (lf 139654017663206) (lf 138003206160422) (lf 139654017663206) (lf 139654017663206))) (node (node (lf 117108525670533) (lf 1134992876326379548) (lf 6789149506826970382372) (lf 117108525670533)) (node (lf 1405154423445192728) (lf 1144000075715166236) (lf 1405154423445192728) (lf 1405154423445192728)) (node (lf 778315) (lf 9371954907919625748556) (lf 778315) (lf 778315)) (node (lf 2072827) (lf 16846094544) (lf 2072827) (lf 2072827))) (node (node (lf 828746454143238280) (lf 123156241842222) (lf 1044949475913433156) (lf 828746454143238280)) (node (lf 140750240579768) (lf 100066161770526) (lf 140750240579768) (lf 140750240579768)) (node (lf 1585320401457348640) (lf 138002669076492) (lf 1585320401457348640) (lf 1585320401457348640)) (node (lf 3195157) (lf 891787497707929608) (lf 3195157) (lf 3195157)))) (node (node (node (lf 2617319431) (lf 3539279) (lf 6789077440436839301140) (lf 2617319431)) (node (lf 31338833174565) (lf 6641530511643681980440) (lf 31338833174565) (lf 31338833174565)) (node (lf 12249124504285601153036) (lf 12214255660) (lf 12249124504285601153036) (lf 12249124504285601153036)) (node (lf 15503777959) (lf 14496784416) (lf 15503777959) (lf 15503777959))) (node (node (lf 10671480971) (lf 3506559) (lf 1044926379994693664) (lf 10671480971)) (node (lf 134702591025301) (lf 8265105198911463276568) (lf 134702591025301) (lf 134702591025301)) (node (lf 9003002018649834291348) (lf 8265060178308352278580) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 7852679251) (lf 1130531062167699512) (lf 7852679251) (lf 7852679251))) (node (node (lf 47832446984211) (lf 963857187447791646) (lf 8707755005684329529380) (lf 47832446984211)) (node (lf 94905178124558540946620442) (lf 109961632350236) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 2056403) (lf 138553498501216) (lf 2056403) (lf 2056403)) (node (lf 9335178535360133824700) (lf 138005219836022) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 33537319477261) (lf 1144013269854871604) (lf 8781695123058330501190) (lf 33537319477261)) (node (lf 97926681115943859833552900) (lf 9298167906335885885470) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 1153045214430691536) (lf 1044920335231418382) (lf 1153045214430691536) (lf 1153045214430691536)) (node (lf 3408159) (lf 972868788104249352) (lf 3408159) (lf 3408159)))) (node (node (node (lf 13355901063) (lf 3490139) (lf 936856484565254164) (lf 13355901063)) (node (lf 33538124849165) (lf 86871619387416) (lf 33538124849165) (lf 33538124849165)) (node (lf 8707854109071898083468) (lf 1135030259721961516) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 15906726059) (lf 747687708499165220) (lf 15906726059) (lf 15906726059))) (node (node (lf 3422740499) (lf 1008913529116033048) (lf 1071964470836232224) (lf 3422740499)) (node (lf 93694038668630720082395158) (lf 7822131141761518780444) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 122610110881943) (lf 8265060179407863906358) (lf 122610110881943) (lf 122610110881943)) (node (lf 139104664576181) (lf 118760409694235) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 100615985488007) (lf 109964249595944) (lf 9076861023945032040484) (lf 100615985488007)) (node (lf 1548349) (lf 138548935098396) (lf 1548349) (lf 1548349)) (node (lf 15101305045) (lf 85221278220296) (lf 15101305045) (lf 15101305045)) (node (lf 70927023841377) (lf 1130537662727225452) (lf 70927023841377) (lf 70927023841377))) (node (node (lf 86441664369572614550798350) (lf 13423370312) (lf 1153052360450244718) (lf 86441664369572614550798350)) (node (lf 963880284776317062) (lf 819754091852234792) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 1892515) (lf 138002669142036) (lf 1892515) (lf 1892515)) (node (lf 3375405) (lf 1044949471886901256) (lf 3375405) (lf 3375405))))) (node (node (node (node (lf 1335443) (lf 3309881) (lf 6125057699778824273932) (lf 1335443)) (node (lf 1351843) (lf 1144030862041055299) (lf 1351843) (lf 1351843)) (node (lf 119311039013061) (lf 1008923970718318632) (lf 119311039013061) (lf 119311039013061)) (node (lf 15638241477) (lf 138002669158422) (lf 15638241477) (lf 15638241477))) (node (node (lf 1006739467) (lf 3457393) (lf 1153003976569126934) (lf 1006739467)) (node (lf 12282405043) (lf 1143997876691894296) (lf 12282405043) (lf 12282405043)) (node (lf 14430134419) (lf 1144024264971190318) (lf 14430134419) (lf 14430134419)) (node (lf 138554371817676) (lf 1071946879522947108) (lf 138554371817676) (lf 138554371817676))) (node (node (lf 99516071190675) (lf 918820090991370268) (lf 1071984262045827104) (lf 99516071190675)) (node (lf 9076653869361651925158) (lf 963856087935975452) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 123709622395033) (lf 9298167929425630068808) (lf 123709622395033) (lf 123709622395033)) (node (lf 140204310323415) (lf 138003206422598) (lf 140204310323415) (lf 140204310323415))) (node (node (lf 10330428900450345598996) (lf 123156241842220) (lf 1044949475108126776) (lf 10330428900450345598996)) (node (lf 1564855) (lf 819741997224280094) (lf 1564855) (lf 1564855)) (node (lf 778271) (lf 1071941932593037320) (lf 778271) (lf 778271)) (node (lf 3547567) (lf 8707529810309797806088) (lf 3547567) (lf 3547567)))) (node (node (node (lf 11074084997) (lf 3293511) (lf 118756785520654) (lf 11074084997)) (node (lf 30239724216359) (lf 16912449603) (lf 30239724216359) (lf 30239724216359)) (node (lf 1663051) (lf 376876) (lf 1663051) (lf 1663051)) (node (lf 7986798663) (lf 101165472088096) (lf 7986798663) (lf 7986798663))) (node (node (lf 10537246853) (lf 3375485) (lf 9076870023447705403414) (lf 10537246853)) (node (lf 93091568025198314593337364) (lf 9297978751853001097240) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 134705007239381) (lf 1144037459110920238) (lf 134705007239381) (lf 134705007239381)) (node (lf 139654017663206) (lf 1130533259983028262) (lf 139654017663206) (lf 139654017663206))) (node (node (lf 7822122132367603810436) (lf 86865915215902) (lf 8707610890496253411364) (lf 7822122132367603810436)) (node (lf 12416639129) (lf 7896017197248293535772) (lf 12416639129) (lf 12416639129)) (node (lf 614427) (lf 117661971955796) (lf 614427) (lf 614427)) (node (lf 2072701) (lf 138004548681836) (lf 2072701) (lf 2072701))) (node (node (lf 972878684850651272) (lf 139648916504622) (lf 1044953873959944260) (lf 972878684850651272)) (node (lf 614467) (lf 7896125284738862252062) (lf 614467) (lf 614467)) (node (lf 1585337444088905760) (lf 1130531059214909452) (lf 1585337444088905760) (lf 1585337444088905760)) (node (lf 3277079) (lf 1062924286098145288) (lf 3277079) (lf 3277079)))) (node (node (node (lf 4764852231) (lf 3473749) (lf 114359141662740) (lf 4764852231)) (node (lf 57728185999399) (lf 7895909108658213191704) (lf 57728185999399) (lf 57728185999399)) (node (lf 130305886871749) (lf 954875276826345516) (lf 130305886871749) (lf 130305886871749)) (node (lf 7047028777) (lf 138004547862560) (lf 7047028777) (lf 7047028777))) (node (node (lf 1171597) (lf 711652308504789016) (lf 1153012772662198304) (lf 1171597)) (node (lf 9002857885867424759956) (lf 123155503644696) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 65427317907527) (lf 116560312827956) (lf 65427317907527) (lf 65427317907527)) (node (lf 16577880275) (lf 1071957876786708536) (lf 16577880275) (lf 16577880275))) (node (node (lf 84023517546404981246148614) (lf 10940039198) (lf 1062963872275464228) (lf 84023517546404981246148614)) (node (lf 1548443) (lf 112160655638556) (lf 1548443) (lf 1548443)) (node (lf 9224371956932425629850) (lf 137998775836694) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 115457138711704186634616894) (lf 1062977065811017832) (lf 115457138711704186634616894) (lf 115457138711704186634616894))) (node (node (lf 85837127663781805736280076) (lf 1008906378532118582) (lf 127557846040680) (lf 85837127663781805736280076)) (node (lf 125908377247941) (lf 9372080983420424912926) (lf 125908377247941) (lf 125908377247941)) (node (lf 827427) (lf 1130534357884059662) (lf 827427) (lf 827427)) (node (lf 3522847) (lf 936849886690082824) (lf 3522847) (lf 3522847)))) (node (node (node (lf 22541666164741) (lf 3408225) (lf 1062963871201722388) (lf 22541666164741)) (node (lf 11068532857727317475340) (lf 83565971046424) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 7449665551) (lf 1144052852273938476) (lf 7449665551) (lf 7449665551)) (node (lf 1941613) (lf 1130504672546062372) (lf 1941613) (lf 1941613))) (node (node (lf 12013707411) (lf 1134996726496591896) (lf 118760543928352) (lf 12013707411)) (node (lf 93696104730989123407757334) (lf 9297870667660967264284) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 135804116066455) (lf 9298113876334496874550) (lf 135804116066455) (lf 135804116066455)) (node (lf 134705544077493) (lf 1044942876092203076) (lf 134705544077493) (lf 134705544077493))) (node (node (lf 7895918115861830975622) (lf 123156241842216) (lf 936849888703348774) (lf 7895918115861830975622)) (node (lf 4094009373) (lf 86864505929758) (lf 4094009373) (lf 4094009373)) (node (lf 14832804045) (lf 747682759421771784) (lf 14832804045) (lf 14832804045)) (node (lf 17249067261) (lf 1130538762238869612) (lf 17249067261) (lf 17249067261))) (node (node (lf 999886538786652302) (lf 954875284275494988) (lf 1153052360987115630) (lf 999886538786652302)) (node (lf 1646665) (lf 12080021544) (lf 1646665) (lf 1646665)) (node (lf 1990851) (lf 1044920335634071572) (lf 1990851) (lf 1990851)) (node (lf 3506477) (lf 1044953869933412360) (lf 3506477) (lf 3506477)))))))
set_option maxRecDepth 524288 in
private def p35865 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x16c0f9815ca6e7016c04f8004a60b085c98253718e020a8c351536784324d9a9b7c4fb07f54db6005800702f94dae003817ea6d3086412e8247265a02229b3c63700c209229b2c3c507e94d8e10c80f5031e0bac124815f0fe24d8644c87be85cb01cc1fc42e185ca0d6c170535f8aee4d762d185cea4d301e4934535b82d616ac282535989f20fd29abc48d0e094d5621093538c3e198a871d0e3030b066c8304181830a004c0c05133a2664d4c863826321c94d4e1338269218544ce7de8fb304ca3eba834d133219e0ae48345351843e0114119470b81fa04f2382c5770a32173a351c70b0bd61c1205ec019017a48ca34fc6a30bd21a7a9a7c5d1085a174a9a4c48d0af211da98bc8c70ffb22843fe4801905a2002921c6350cc123061368292847718b411d430d852623044618804860f0c34183837484ab0e9412a522b8e6a1aa490e51a181fa05fa396d19f23461b048d0422b85261cd49154031842e00c413c822a8e531ca42f9872c91b30d5c98b88be8baf0734921855e824b04949a445d58bae150c2ea482991b20d5c4168828a69b0bec46988179172205a9a5c3c30c520fac2c184cb0b7d4d262c185bea68f11242af53458e4e1c9418d8502a6870c4c2815341839607b299fc5a70b9d4cf60528448a6770bb412453398ca21ae299bc3c307ce00242245335877a01941f848ab913222aa999c29f06e94cc6025813ea65f0924996c6bd0f414cae08284f309411f9e3f39329917a1e8a993c6bd11214c96043883911761e82705cee30562382a991c4ab118a217645c885ca6431ccc90e531f8786109c02083e88dbf180c39d86df0abd4c762128662a63719143325319800a1f9445d8786a62f233c410531590fe16e2989c3bb07a54c4645d8838a61f0824535530d8a961574237530b842e08aa82bc1970322067482b47438e661d0a984ce591bfe065c0c58d9700d2389a6f1cde31ae6062c6b74de3832e06446f146db8e761b6a983c2c906e91b6e36d855ea60b0ac4306803504594c0e10c806105d6091c980c3350fda22ec40d52ff8dfa1d4a97ec0fd027d4bee10083a90d754be6220856508a54bde2d683a90edd48b61d2922ca5eb1ce42d487230ed94bce0e28395029a07d2978c1c50732034c0fb46f58df21bd430152ed87021a4c3a34201839a08023aac739074616943c0876d0c9a0e242bd87550ce6051a22dc5a525d9115622a853108b54bbe2b8868d24394bb639c878125d70e8c3b752e989d24b9e3cc87d8a5cb1dd46ac52e38b0a1d52970c7790d5247da0a3c7370ea61d5436c86230c0505060a0800b028d4b7e10f803f0c560b5411c52dd80960f9296dc0050f1b1e343c552d98cf21122969c07725a54b5e2dd876125ab485443e47c591721f12969c3c509fe194c1fe52d18c3e0f8a967c60d04554b3611092cca53f0f1494f52cd861e094a965c3a724b14b262638524a58f12ec264855ea58b08843258250a5870c6c95252c18e2e176c33052bf8c3a1992153c2a706e94af62bf8472a5770a7c18f52b98096050a95bc8bb11214ad607e81828ee31ce43b8481d91322072951c3c525454ace1e1821f009a008a958c49b0abd4abe95686609bbf22f43db47938f2622b26eecddf1bba157a956d2a711254aae316804d07cd4aa643d8834a54f22f43f352a58db21caa951c4fb08260fda950c4150c924a5294fc4fb08260fea94ec0ff06e902ae0e880aaa5370f141fb5295878a0fe2945c3c525291f5694587d4a4531e6c3ed4853a452214a94cd275117d4a5e39c82550ca219543b852958cae0fe2949c65504a54a461108254a51f03f40be528d891a173a427c84f2517233c43e4137826e04940114131824204c401152898bf21c0a0f5c58303d54a1e2bf84cea50b0f141fe5283a4c616ea940c3c50cae0ff2930c1cb24c149fe2bc848d08dd49f633f827ca4f7126c26a52798efe34e292fc1cb24bd49de3fb9275919e213a939c8990f7149c636c8700a4df15e4237526d8e6e1d52935c8bd106149a632b825290c7233c43152678f9621fa3cdc79b10a5499613e887f0ff3230c3fc5263a43621fa435c88710d51e663cc8866a4ab072c92a52618b0e497e1c381eca4bb161423a525b902222e43e652558b12495292cc7390ed5495e3308831117a224a92ac38f03d9494e339869aa4a3492c366466d902222e4462466b8cd6179c336524f8bf21ad2926c5e70bd21ad244ec79d11911e5e460868f0f2e2274368524b919a233c44d489f8f36227a91cc37f2471492690a88bea48f1cd42ce86a90eb94916111822506e948c639992308f97230c3e55243820a0802407c8c3101d49061e383c90abd48fe24c84e8a47b042437184d0a4771a3c14052398aea1a3c3a35237838615d40ee5235871604ac2df523383da07a41c58142a46315d43a2522f826606fa916c1cd02d20802444c61d0cc5203631483e88d7b22ec3f646bb8d7617c435e479f8f3e20323c4c78911121792915d2250ec148a645088d4a44f0a4c912c8d5101322844044803919e200a911c0fd004548860e68202a43f126c268521d8d9a1d1c44e921b9186230290cc8cf0fa9485e46b87dd910e1f7290ac8cf11991f4629884868f3b1e743e852138b2216ea0f5c1cb025a07aa908c5f90be20734100816b02d21caa2dfc1cb03d516f62df852d0b79) (ReplayFast.packedGroup 6 0x45848ad93b5010e1ea443d87f30d5a091a307c6ad22c10cde30286648423457c308914f0786183c8b186051d1608442f9915b084a130c9d483e925a21c04383906b008e16141c6902103de2d5c0ea90c48423457c308914f0c0a4c748ad407fa2ba0cdc03f861b013a08423c9c82b116d084603f879322aa4f0c2f8864b0c8a44e48ad825d228a45848b28e8f042222bc11f83b50756459c3b5875b198522be8b091651d1e0ed41d591670ed61d6c68842118cd610948a793b50c3645841089164911722f444585e484230b9c10c863f00b20ef410883d308961a7238cc63f077a4dfc271883f0e3222a643d88b48f27186c9d547118f2620d2341c8bb115d01fe03f915a881f192420793528cdf08841284253a652021204ec6490cc901fe9dc915500b2457c337914504a644e404e86450c8e45843388683031201fc454871122b522a60c4916522c2457c747834307620ed41d590c522ce1dac0cb875b20d60b5c8b187510e823572388d15f0c8a45843218219077a0b9c388883b107e22f443d88310fe6092c14590450dda453c1e9844f01be4082388c6450c8e17c42fa85f30c860ef41f884d90dda453c8b0916526fe428417387110d86459a388c66b0c8608641de8711042320d443d87f304211c467478e8b276e0f4c28c85c30b92112c227932b0abe4cf481046ed884a19aa341d15b22ca4584321821900b20ef49da80850f461eac3d488bd105621ec44588410fe617941f8871104231ab4125409da2b6457c12991390c8601641de809d031208441a182ab076a43148b38191032e428483582d701fa458c0c1874109b213f41f8916510761b5445e88a90dd908468af809d276a094c89c8643043201641de821122ca19942f4861f0c3a453c8b186d50d0620d443d888d274d1a0e8b291630daa0b9c89c864304320ef48af83d3089e408434185e5111622f49e693c08d071a0c8af53d1a0d64f3e0cb90c4a79b190c10c87ef04960a2c06f904484230c4c9c390a0813b4ed412991390c8601641de80850f461eac3d087a5117a20ac45d88b1111620c43c588410f761f8c1f884d9013a0554395916526fe42840d68181276e07c42d78213218905562f58664813b0864173809d21420c4c8b286650bd2187435c916322c21b5433885e4813b136404e80f301ea055483581b327764edc29385af084a453c1e9844f2042010c09f81d304224312129c059077a088432592cd04a64284188916526fe20e445d87a122b601649da9387010919be12e92c522710cde8ae8337279219ba9e5c67322c14cee10c8057011b190499d408b8ce61a72000c08b000202329e4c64927854f1e1888252a75f0eec01683d48cdf45749e3866f22714ad633986b88cdf45549df866e8da7069495a466f8c86086402c83bd010e1e8c3d587a9117a20ac43d888b10821fcc1f8881b048e1b4c8b287110bca19bc35893ae8da7190c10c8247077a1b4a9e3d15d066e4f1632593c38c3619929d4c3c327511b4e32393ad0bf21b4c2f286b127831ae48b053bfa76a456a19bd15d066e4ee48ad53bd8f961f5a994d32910614ee632483c508320fe219bd15f22ba455419b915aa76f149429484a3084a4ee29d9c47f20894ea602593b2903f192c332481b8432190c124433780b24ed404387ab105621041de93a92272206c8b2937f21424edc32592cd228a01649da80870f5221ec40f93b1066d4eee25184c527730f548a753b7a7524edc89c481b80b24ed404387a910f6207c9d49139103642849db8311228a065419bc2e7066d02760ad800503e2027406680db20894ede32592909037192c110881aa75301649da808727524eda9dac025005a00a49da53b7a2ca190c10c83bd0f461eac3d488bd105621ec44588410fe60fc412487110bca19bc33893afa2c2191435c53a98c86086402c93af21424edc3d493a910f60b9c3f98248a76f022c043818d004a00b49dad06b229e13141e1861f276710941f4532f84320654175932f01154ebe02c84fd275e06b4189818301fa41ac01493a9010d4ebe321821900b245149d782e704921fb445d87a101164ec60ce90c4a75f451427e93af0312066c0c180fd20d54ebe02c808b2753191c9d453ad877a0864321824907e20b9c26c872aa753190c10c83bd0f461eac45e882b111621041f884d927514eae3238664a7531cac2fc86d3274f1ae42f2867122c1206e18d8252866b4e2c8b1806b227201a4850800700260bac0c9939f26ce41ac3f681b1098a22ec0a1881b05560cd29d2c3a9274716b410053a1912a19829cfc2eb056a4c049b3539d800e005c314939b89860fa29ccd26b10754e5e26382d702854e56394872b0c9a116a9a3c87b0fe507ee303866083cb13dc279855e83c703f42628143058e4bf40f181e5002a00441e18e8f1d16030c1f585eb0bd24cac0fd827306e907ee0088e8f1d1607ec9a35393843218dc2f245098d3617e438045078a0e1534284528b80f24a2a9c8c3bb00c610042719361a6fe4d840af538fa28a4e360c990c4a71718a4261931e901b0f0c406538980aa057c0018088a70f0644862538585ea4d9a9c1c3ff081a1984305914ea70300ac0139020a6c34d8441e537f8c7e138c1f8537da486016444a937b81124de643d87a8a6ef06ac034809a864b194c03683fa86470c8c1b18324a6eb)) (q (ReplayFast.packedGroup 6 0x9329dbc5290a4a130c21b4a838c1e45948aa81fb1f9201641de937f09c620e445d87a1270e02245418029036641aa307d15503f6183c18993b7275b19349d653d18da64f429dbc1fb06264edc39485ad1d1e0ea41da876e8c1f45540fd8fc921424ffc89c860f27e34e1c9fe460f84323f2402c807f0c6a1eac3d4882b10f6225c3f99367048e0b9c307864d254a4fc492153ff84424a4e1888655049d07ee9499139228a3f2402c93ff0f5207ec43d91650fe602329ffd14527633f249d893fd80023f220fdc21900fe18d43d587a9105621ec44b87f3048e07ec8af86ad22c24fee32692b4a52745147e4805900fe18d41de93fb228a3f249ff90a100ea0c6c8b293fd044201fc31a8897116e490c128824d0bb6194417392930e294ffe8a28fc9032a4ffc8b284e318414ffe7e493ff10561eac00053ff8caa088403f8635112e0944038904508fe45840fd92b522bd4fee26c83f1107222ec3d093faa7fb20ac3d593fba76200029c0d381010d4a4e3549160863701d4110831b25254ee61e1807f0c6a490c0fd86052772457a960c897116e4b029fac22127e90ff632983c507f94fe603b83f6a7ef015c9fb822122710ff603c83fc90cf219c45c8872a7ef015c02a913921424fd61879268a7e7182492153c78caa4f1a9f8c60922c54f3e33a855ea76b41ac01493cf011145763199382835f06bc9da407fa2ba4f7403f48af80ee22ba9f7c4b90abd13fe1e2807709fe0fea9b1c06126c50fe61e2807907f14fae0cd82b527d54fb630a84a90de14fae12e930185da4c0404653df81c641123d8c8bb0f614f761ff866aa76f06b49db53d38032036a9e5c1b1276b00f404d52338c3e48ca9d4c7ed11761e84041421180ca0842997c5a50ba548ce26293a89043233c410835680ff457403f915b0833106433547b784ba4cba03fd15d00fe1edc8ad4841875607f453b47b7886219aa2eec2f51151027619b931f229d01fe8ae809d00fd05762f88664813b0274037904522aa11fc9ee409d9f9242849c3915b218a3f249da85dd00f642840ae91552272190c1de8051000e004c74580850f461eac45e882b10621edc420937f07e2459426c809d20d6178c09f85250afa037c91953698db21c920aec15d26d206b48ad5369a2aa17747e4815d00a201ec8ad8189276a02140d9906b218a42840c483bd0f461eac45e882b0f6e21049bf9165013b191c07a93b501be40840ea81170cca187c30e809d229d17767e4915b00ea42849c3815d276a01d4850864b22aa014400a83bd010a1eac415884126fe4594188824e819b00a407a80cd010905560aa872a82bb0574048866a82bb45547e485dd02ba456a19cc2ab067105768a2805102ba01d40379139208a4ed49d8864304ba0ef49b4808905161eac3d49161105621ec32288410fe60fc4046881b09b2459417393ad8d7217e4395415da76a451402890a1275a057489c53ad832a4f7a0aed145214206549da83bd00a2001c0098071208a43140f980850f461e940ae88bd116220c43f185e3027e074c10745e3866e4eea0aed06b01ea01c4822864b228a0ef40288015002e1e8c3d588bd105620c43db884126fe45949d68425229e033426c93eb09460f5408c82b50c0a18448b1915f0db211fc9e58602819b1e8445d87bb0f5620ac42087a3117a1e2c1de83f102ba178c0668004a75b192c44493e48bbb455402893d300ea01bc89c91451f9241148ad864304ba08640c493b526d2022414587ab0f524584415887b0bba191442087f322ca4eb49f4c5f90d714d8627182ef26c14f4e8aa8051228a3f2485093e9227201c4822864b08fe4f4a9f5d06b27d6458c30a84a907a94fae30e86d90e0e1c04395829f071a0b6a9efc25d01124cb49ef53e984ba190c99753df85d6206a03fc07f1f9245749ef83c50c9210741fc53e7844249a226bc1a30135134e269854509ad4f96835914522c60b8415a8aaca7c741ac9f0c18b21894f7e8ae807f1f9245549d993dda2c219149e653db8c3a4c6a9ecc3c307d14f5e83581992189084640d808d05ce08448b253b381c64eca9eac58303d14f4e8b093cd8cca4f262f486b8a78322ec3dd45df85de1c5a2ecc5df0bb24efe1758248a77311ac1f543d18786011c1e848a9907e22a438b4337898a131c19b914ea76f13f41898180a7570b5c9d3c4c70e0d0b1e16882c706e9023610c808ca68f1b841ba532981ea057a457c649078a10649b7476b8bea17dc011474da68e20fa1e8c46b07cd084627e8182813b12a48b1407fa2ba01fc302809d115e08443a6913922aa4ca49e185f30bee17c4322915b22c209748a293290cd6459402b85db1d1e4ed4212914f0c2a458c1da91670eb60f449d3823f07561dac66153a7a2c245948b3875b1d1e1c6485081ad06860b5c1d5906b218a1dac0cb8ac087a318548b185df0bb617647478e8b05ce1c64850830506164e9c12587ef117a20c41e8837508fe4cf482253a79d1e3a2c1459045267a4d4e1d88374a67b029c1395329a2be18448a786ed22b522be30293aa8e9b181432586690e9a453c30893c322bd1d36212915a8bbb015c17682490fda22ec3d093bf010d0cde30a916286331b741ba421184224f2419b4315862a0c641ba43d18c0a17743a6870109461a7c22583d0866f177c2ec915500b20cdc32586452272) (q (ReplayFast.packedGroup 6 0x4b5c28c82e706262b7c12591650d5a1b543a1939327da1bac34082b70ace4872744c041084e4dda3a1c6d50c1218d41de803709520f5441a887b115a22d437587750e290ff60f18003036a2b141fe8ad909ee13f42898adf1d1e0ed41d591670eda129e3bc8ae687fb01fc001938b229e455431a81e3249e44e40da906b00d2086474784d925ae0b9c189830b22ca136c26f83fd0496129c56f85250d5a43148b086bb076a1db42d68a7702fe0ec4104812514c1129e0018e8b0d5a458435d85a501c6411410180d314ed0ff601b807f0c160ef40018e8d1d121fbc45e883107a60f542258441094e03a42a0902110ee113c443915f1192188c3a183fd0d394b5e5438abd258308fc55247438dc61dcc3a5874315c9493e8ad800303c601ac8aa807f036a493c1ff8401013601048a7524f83c641ac8aa800300d60fd48b28221077a4b0485080f509c64dfc41e88990f7e493a960c00300d61f06110830f0499078e0f1915a8f2719cc30144a58b264b5a0f1d14520d601fc8aa86350006078c200914f2716458c25281ab214203d43c991650f8244e444bc25f273d1f0693480028f271b5417784e302be1c5c3c987c0894b41ac8a2800300fe4554200914f2716458c15a82e11565078e8a2906b00fe455431a80031d1a3a240f190a10356225c8a7860b258244e412f808d248600dc1de8893112222f445d883110720f4c1ea83f1094e12942cb844110cf150443384e8811b097c0469327a64e1982960c00303c64284034915525824a4e9499044a583038c0015293844211fc128865122c1225e001938b084e4f920f1d14520d6455400180f5112e45940f1913924d301ac7e441e380fe097c0f14fc98caa19ba44bc3bd26c1078e03f80030c1e4e7c3fa916310564e2c44b914f0c16490a001c07f1f92078c1349145000601649fb9154916f195c128400380fe3f240f182612272000c459c079019b195c337400380fe3f240f182612272088413491450006500485040039f924e1c03f91550c6a0ef47e48405019a13641f8883d11321efc41c88bb0f42078c1309139116e01c48228085000622ca45bc07f22aa18d41de8fc9080a033426c83f1107a22643df81e304c244e411088b70006493e0af82e7049922de8aa807f0c6a0ef47e48405019a136442d83f091674dd486240cd80fe3f240f182612272088413491452802456c7e490a1270e01fc85080cd20d63f240f18269228a06cc8aa826122724ffc8b284e315b102f62c380bc819b455445980cd116e4592066c07f1f92078c130913900e241140c6840509c6033245bc07f1f92078c1309139044209a4949914491673f240c6802900fe455420283bd03c6098489c8269228a0fd48b2937f10b720e445d87a101090fd611093c683c73f2403f81e307fe101c202914f22aa456c1e183f500a2015c02a91392142195c9b743f59f9201fc0f18407229e0f0c8ad840522aa0ffc42d84c500960fa42f785e70c52458c1fa84d909f213ec8b290a10c6622dc36a8717116622643f89367227201e4128485b9f9201fc0f18407229e456c202915507fe216c27d83c327f1216e7e4906b005201fc0f1915b080a45541ff90a101ea063442d84d909f2459445b815f0f7e22643f89367251644e242dc07f1f92078c8ad840522aa101c8a783ff10b64594927807922724ea49c2524f80fe3f240f1840522aa0ffc203914f07860fda42dc3c30ca64d623d4c87f0db7230c42d41e383c6456a1fec67322ce1b148b041058db6157c08284a0866f493c39241e39f9201fc0f1833709b213e427d9165214222dc1fe882b0f561f043d448b785ce0bd49f391388f534e1c9c443fd8c664b0219bc1e31f920ff49fb83fd03c63f2403f926921421ea445b91650c664ed403b81ad00fe1b4c173830f2272086412487f51056225c3309383066e149a45bc7a903c649a4850807707fa3f2418993d127f91ea60f19269214201dc1fe81ad078a01fc3d587a9116e20ac43d9139112e1fcc10c863704920b9c0c1800b0cc24e0c30286090c16458c9cd914ea70312a499ec3bb07a949a67e493f103c601fc3d587a9105621ec44b87f3116e44e431b938526ce45941738653254a458c8aec6090cc122de3d5882b112e0ff40f183c500fe088403c865707f649a418888b687fb45149d881e3078a3f2403f87ab07fa20ac028805700aa225c89c90a10cae0fec18d88b687fb078c1e2807f0f561ea4415887b112e1fcc1fe807722ba4594319808d270644e432b83faa2bb01fc32984ff270618dc18d91389507086412443fd8f5221ec3f987ab1056225c0f183c500fe4284307913900f2195c1fe83fb116f45748b2460f843218dc9df43fd87fa078e7e4807f22aa0ef431a805903c613641f8883f107221ec45d88950f42490c304860b22c6453c26193b9270107ee33b933c83c745547e480590c1e459454190a1280644e49db88b703f606b40c08fc900b24e040438025005a00a48a7906b03c61b4a9dcc047277122de03f863505ce206c3fa882b112e22dc92185db0e2a1d6435486bb22c14fce1c68374a76f500c89c821922aa07ec54190a1035a183c7e4805900fe18d432d8e8f0f561ea4415887b112e1fcc9f98249048e458c17386ad276e06048b085a70d760ea41da876ca80745540fd8a8321420884a00c30f00ea) (ReplayFast.packedGroup 6 0x204a3f1c8b10fc51ebe45e87ae8f0f22ec3c345e5911e17923f6c88d0bc9150643c85408f8721cc2a047bf90ea15023ddc86f0a811ed643b85408f6721c42a04357904a0d5a3cac82706ad1e3e411835681f71ed407d40058f1e00123c3c78700091e463c880048f1b1e5400245098e96188c284478b83964f523b7c50d26bd184e032881a85cb0f1417242558442095211dc21f047500c630980308edb0f249954769878e4b623abc73725c51d4e2cf92f08ea30994982474f87864b723a1c73925d51c5603b92a28dd70f0c96845e380ea4b322eec077253d041e0e7810684e7088c13944ff8e721da227bc7390ed9137e39c876e849f08841274449878e11220f3c1cb03cd07a60e581e883df072c0f74239843e08e211ac21f046908de10f8236849b088412643e587860f921f5c3c307d5128639b875288371cdc3a843fd8e6e1d3a1fdc3c507f50aa611282a887ef0f242504233843e08ca0ffc1cd03fd08160e6820483fb07340fe43e98e6e1d5a1f3c38324610f8e1e183e687ab0f0c1f143d38ca613fa0fdc22303f50f4603892c4864b0e9c97a409d8e724bda03fc3c32555017e23283e68007000c03f9155013a017c9ef4251804617d4128430b89361402108c161004501fe10883c5000601fc03483f709f6456a124c63704324c9c12442118006106c8ad420380d619ba086c65708364a5203fd0a1021a01fc001822100d6018c45b9154821b000c03f8221013a01ac45b407fa14244e403f810d22b5057e0369284821b000c030809d00da106c0868003035e4f8a086c00327be000c030809d021a459417a8219000606d404e841b00da06bc04d80e920d6009402090c5204203d48a781f30776056c9b9878d0f7901fe8ad90a122724514175807f04be4d9c3f888990f7e018404e8003021a0c8c9c782030362431483580f502be056a101d139228a0bac55e41ed80da078e3279294821b106c1e284f90649027604e915a81e718d407992b724850276001807f22aa0434200914f00820f0c1ff81e3013a06247458e89013603a48508013218a062c83584c525720f94295813f05a215e40f6414b8c4a0f42086d0c50006080c85081e31d12453c0a5906b0e86084410c809d031201fc8aa8635077a3a2c9d980e901c64584810904503aa027c08688bd0f661fbc41d889307e2198426c830b03020d0c0f8838501aa079c11f8b5086174314835902103aa4114108821900fe455431a8e8f1d160b9c189830b0496034c35d83b507621db40f385ad15f9043601b88310f160f5408680048407052c83593e10139052e001803d013a06240f1814b214203f49cb916300d2038c03f91550c6a0ef474584f705ce0c4c8b286d5040622a41f84203800600f404e818903c6052c85080fd272e458c745806901c613dc18991650daa0c2c1738e89229e03a48108033208a0ca4084807d03421f0c46788cd22aa01fc31a821127661d0c10c83bd1d1a136426f91a10406169c29284a30bc620d443d87f3115a22d412586eb0e2a0a243ba8760829702740c480031d1605240a58067208a024486281f3177607fc2d585a70a51052e0f180030e86084410c809d00fe455431a83bd2796109c9d980e901c6453c8b09021208a00cc1f492b522be113c1e9882f11761e1c0a543e980fe18d41de85f30bce19349d583fc829720e49b9814b07e1078e04e915500fe45140f183ff0802453c9eb800300820f0c8a28189098a0fa41f285ef0c4a17743dd41e38422451404e915503c64f5a108d139000601ac10891548f774e3485047b98556050a3a1c00300fe182430591632716453a307c82b0fe9027604e915a866b097c307415f83e64f7a08bc68d15c903ce10c83bd0fda20e412483f105ce13640c1409d8006045c03f9155036202741ff8401229e0f0c26292dd263e17bc31285dd0e86000c08b803d0362455404e83ff00fe10048a784c5263e189429587b92272149c2d184d907864b742bc85ef0bba42847478e8b228a097c175860f157a1fc41918899218a13c43df83350abe057c22380f300451ee6001879380d6026a2eec03d00d203f497e80230186161c2238472813b000c0d885dd2272078c8a2809d0e87000c8508e8b01c6431482281f3108102762ee913903c6451400181b1158a109c8a7809d007a0ef4745806901fa4ecc07480e322c2408401984f706161d0c41d88bd10624eec19d81428e87000c034807f0c6a0ef474583f109b2468410185ad0d7513de369928f09ee0eac101468186060dd22eec00300d60846071929283c7027400181b100fe18d412f8661112222ec3f6860f214201a407e8210813b000c03f86050c16027208bc00322b601fc08b81e3036a0ade32f8a86822f000c0f1915b036a493c89c906b22aa0ef403f82b7214203d45628427229e182c01b86810bba458c25483d515a620bc41985191176226456f87bb0f72045c08c82ab06860b9c0ad820921891a0603f8a8701ea18d41de83f1107a22643df92c102bd1776001915b036a01fc47c88fd09c6459436c85dd22ce1b14363916122be193431187928bbb138c8b2800309b24ecc8b0864d0eca0cda1fed16522c61b5427185dd26fd0ade8aa906b03c6493c89c8003036a086403f8635077a3a341fe91630c123a248a7803709520f5441a887b111a1fcc4568ac515a6)))) (q (q (ReplayFast.packedGroup 6 0x1da27bdc27306e90c0e7bd83029eff19ec1394f7b819a19449e480cd0ca219bc00392a3201a3dec9018267046e45da7bdd31b01990c0e06686510606480c98d83f9a7920332181c0cd0ca2413c951900d06063dec1ff840507f2476a7bdd2a3201a014c9d090351ef645dc01580869ef7033432892a3201a3dfc7bd80450cde08dc97180750c5a46ac85d91c9032a18f6016808886070334328830322ee19bc00386b90bd208da181c0cd25464034328860d00561e8c953822d05560c0c8d59373241a1d4484480cd0d7217e42f493a723f512f62fc85e90e0d0c0e06686511efe3dec127830906061ae433d9352819b482431e90bb254640349cf92a3201a03349779035097a4e5a904d209019a12f49789203273645dc30686310cc14ec60138086a7534e4c9d0c02700a6021a9cdd2f124064e848e4860b097a4e6c06692090c624e4a9d0d20925e2480c8f891fb27364de444a84bd0c620334316804d083e4f64261915d24194e6e31e90bb254640349cd939f80ae01648ca91db23e2195c2ee91faa73712f4951900d25de40d401380cd010d4e6616a8238a6ab01349ec463da41247c431e9354a72f009c9c6c89526f2021a31ed1fb08264a8c8068055097a4bbc81a8027019a021c3d086bd271a12f49779035019a4824951900d252a195c07391950c7a413a25ed2f124064e5c85d939922ee183425e5399a54640349cb90bb00aa4bbc81a83ff25e2480c8f8840523b647ec20391c9004e03347bf8f7b0c5a01fc026845d08c24f6427784c521120634041929b0f421af49c65397a5e2480c951900d23e210148ed871523f512f697790352546403401380cd00aa12f49758082a66f117423084ee897b4a8c80692f12406101c8e491fb080a476c8f883ff25de40d401380cd1efe3dec3d187a1254e1af4116938d272e12f4277845d252a179c2f89336897b118425e83d50e9e18a484482b924194e36978920324124a8c806807900e64e329cbd2a3201a4bc4901840523b60ffc94d538da32a4e3482744ef89ea13bc2af5393a6f24e829c7d2a326b240329c6c28b102922a602588a8a713011c02f5387a67a4c4c2b5938389324e0622b937f90261efa9bec62126eb0b4c11c537385664dca97bc619262518f631e802725ed4dce30b822ca5e319ac8f8841523b64bc4904536f8842199a9b3c6490ccd4d8614f8320a6bf0674894532d8c3e4c7297bc28b010e4cb412340cda412033497b52a18c4219a2066c0cd2406001c95091f0a6b3065c89452a1a5424d5697891daa68b10ac33552f5a54640340c690bb115f22bc8fd40cd800e033497a91daa6574e0490652f7a5ee4822982d2a3201a100c8f892ffa6aa472297bd2a3201a4bd48ed92f7240609844599194a5ef4a8c80692cd22ee09648ca807925410336951900d04c203348ca52f5a3e24bc623f80e7209d4bbe07691f0a5db4a8c80692eb832244a2971c7ad046e4d442f385e9058a19bc008824f04e60c241ba47ad859e08ca05bc7870f5a02da96ec037056208b296cc06105d62a0a96bc85d0f854b0e01c8401258608b294bd29711254b462f39294a43f04cc90f52cf82ca041a966c621046d4b0e953889324854a8695091f0a5834dd489452b788ca47c2955c62d046d4a8e07791f0a53f00fc1195297a54e08b2949c8930cc14a3e095838b0b0e16fa939c60d0cc11ee601c933d045a128c3dc48158c6e098412344778f461e8495386bd045a4c2c1238a8306f20ab413683930f1e205417d43ad8f0a0eb43b8447188e2151c23b524f89824fba0adc0f5031e056a91dc4a30556050291cc655258548c633b80a2a43b16e43d9887ea2cf0a7c16d516589960b728b1c4cb07d5458633d80a3814609ca8afc4a30a490cde3268336a2b719149e15155874e0dd28a7c6250d3145161ae9340a2730c140c150c580c20cd2850c64f250941ae1d490458b5a4882810c60b0cc1407e2bc846c9d1f049c0834e8d8c2a4cf2745c15107e123e626293d8919f010430f83e2919b153c2e948c38c8e19a245ec3870b7d22ee1d081fc91730a8408348b7a7320fc2458c55508dd22b603588769153132c40648a180da4a6a44ccd1b02b233c2438c06d10e1223e2d68204911b3a14743855e8e9b1d3430948878c36198a442c62507c521ee05c802290f3169c91048778ca219ba43ac1d5203d0016939800490e7195c1fd48718c920fea437c0cb25b50416920810490ab19549a2484d880a4df2425c73325dd023631b808c8e33018c38c484784424a5a420c3812475017e1e1805e907f1914333483d80ae4faa2ecc0610bb120e61de937e906b085c9674185833a0612418c73325d920b639b92fe8eab1d5422d41dd838607720fbc1c503ed1d263998748845f085c117422d842e08b20efc1c303bd07860e181e083b7070c0ed43d787760f5a0fcc1c503f107d60e281f4849708641254245843209121f8c3bd07e1091e10c82468ec71cd43b1475f8e6a1d7a3aec7350eb920ae39992388e8b1ccc3a247478e661d1a3b0c7350ec11f7e41687de8fa720b43e947c7905a1f1a3dac8870f69209e4438884904b221c42a4823910e21323c6c82b0f191eae41587aa8f2321ec3c8481b90f620fa409c8a11095204645c88108f67230c3d9478f91861e3a07dc8c301f51fd646188468f77233c3dd47f1919e) (ReplayFast.packedGroup 6 0x9d63838701053e4fca08dc0ff055103ce03793d3030d033602b808680030b6408d80c9019a1a94951900d1ef23df4181919500ae00048bb802b01e6021c3d187a1254e1af406f9035115e480c31b860d106a2054541822d04ee09d414c839302b71e3c402829281e7046c06692a3201a0ffc0ad91db080a03cc901415b80e6078a079c0cd0c8a4c12000c0cd2546403400080f307fe078c8ed84052406191495040f3800203cc8ed80cd03c647ec20991f081e70334079815a82af12a474640f3a546403416c80f3088611dc844804927360b4c90682390c12055a23bc44301e6033408d8303232a4a8c806805705b200a404487a308ee0b549068609109911de951900d005249ac9958239008a4e7c81a444381e6033408d8303232a4a8c806805705b211dc2219089005202243d1926b2656137430591c9009a08da26ec2d925464034079847708864224014884c8887000416c811b254640349cd80fd241a1824426802d004e472481a80a1256503ce951900d01e64d7c8d540f3a546403407982d326b24222079c18925da42ec079938f211103ce00092a3201a033408d8303232a015c16c804901fa08e430280f280034a8c806811b00de42ec975800123e1055e31691c9005a2132000d2a3201a046c03991db276e480c20280cd0606465432183bd00de42ec02b82d901921a947bc8f7d0bb21fcc30980010f461e8498883f123f6138426e815702b2110c8e4841f01b22e0a221d26b00ae0864016860b25b64cf498984430ad6121c3d3c79b0f7d176616c92a3201a4de4044802d004e47ec8e490350c5a107c9c44477819a046c18191950c8642ec951900d00ae1edc8d542d982360334951900d0606465412c82d922ed0c0e038887685b30334951900d04c2056e9da920282374a8c8068303232a046c0ad825908ee01248bb415b82360b640ad81b323f50fe631b866082b74adc951900d209e014c0ad91c9005a021c9bc889507f2176481092028bb30c0c8ca92a3201a413c02992b702b6472401680870f421af41fc8a8305ce0b643d192a702364ecc8bb83430c320aac11643f98606465431b92030c5e0fe433243338bf21c1a16cc0cd05b20e8c35d42d9a3560ccc16c91290606465482785d921760c8c0fe82eb03e62e022ecc5d902350cce951900d235644a40ce92b7209e014c0ad91c9005a021c3d287e30236074c10781f321760ccc2ecc1a723f50cce82780d314fd0b6695b92a3201a413c029815b239200b404387a3254e49ac08d82d9009245dc30c933d247608b216cd2b725464034827805302b6472401680870f4e20743d192a724d6046c18191950bb20aac19990bb01fa4bf43dc84a322ee4cf416c861524190cce0ca82eb0665176695b92a3201a413c029815b239200b404387a10d7a1e8c935811b060646540a0870b094642ec2ec933ca56f4a8c806815b2392101c90188afa3e24d148fd415b82360c0c8ca92a3201a413c0298f791efa012c0ad903508ee47ec91984c5240622bc8bb802b25b2021c1ff92b70e9d4b66306802b0c6e014c3d187a1254e1af441a822d102a2a0c14c8379050e0a246efc8210fee0a02457c11b23f613140ad9035256e4b8a23bc11b06064654951900d04b20974130917723564df4901415ba3f6046c025815b019a13149ec83398bce4f220adc303232a4a8c806815b2406413c13083ff27424de444a8338883317cc9f443398606465431b92a3201a098408d804b0cc21814306860922ee4e5c906415b82b610848f8415b8c3e20fc066411b86064654951900d209e014c8448029083246ac12e819b0106056c85d811b0c8618dc8ed88af2405046e82792a3201a014c1819195211200a420c91ab04ba066c04187a31bbe0ce490184772392046c8f8486f808a08da08dc0cd254640340cd802901da44a481a81d502364f6c906411b89520ad408d4477a1120c0c8ca92a3201a00a4827841923560974029819b01064b648bb847723e10ce61819195083246ac951900d209e014c844802904ba066c04187a7103a1e8c953875122ee21bc19c91c8a5b34a8c806802900a6066c04187a7103a0ce2437c303232a4a8c8068419235609748448029209e014c0cd808326f2225497a415b8f424f0435e87a304324b6417580f50bc20914437815aa5eb101c8104339809a0ce411d44778f464a9c951900d005203341588751045a480c30c864525fd106684491fb0832480c18191950c6e4a8c80682610052413c0298477010e4de444a902123921984302860d0c1245dc906804d27314b06316935488ef4a8c806802900a603341ff840523e2476c32785dd26ca42ec26c80f5031a020c3d093c125811066951900d08ee4bd48ed8303232a4edc8bb8259019a1914014904f00a64c1420c808688ef0c0c8ca92a3201a4edc8bb82590052413c029841927ba022220cc0cd0f421af43d18303232a4a8c80693b722ee096432283290052086482780531ef23df420c91db077a190c12391f1019e1ae496d85e901ea4dbc23b86192391106620c91faa76f03349dac62126354ece024937c8f7318643dc53a78b56488236ec6dd05514e7e93592a3201a009c11a932b8c0a18b4315932b23914e6e024862b272f0b6411c535390ca139247cc40d11f14bc630492ef8052066c42652e38c5a01341f55209814a)) (q (ReplayFast.packedGroup 6 0x35eaa41cd87007e3a02994c4d905ce01540c69328a90313e4190482d8b020e34416547f85aa08d2a3ec0b303bd51ee2b280b303be3df4a3654798c4a188c26646798e7a19e42af54778ad24b62a3ad255008650f2a39c17502f2008aa38c5070a16126c295546f87860f1c236546d8aca4a8237bc6f70df6180aa35c3a50b5605ec10054698be6179c3835467874a05a40fe54658b5605ac0ff4483890621a63cd8868a8c716ac0b58200a8c30e6c359822aa8bf0e940bb81fca8bb499c2dc545b83ee0a163ea85b884ff0a141a3827ea8b346dc7fb84032399515e1c784a0a8ab1264257541b873a506a9fcc58927f150f62c4943ca8a74dc416d545182560b82a27cfcf22de098489f544d8c461a6c2fc8708a8831624a2042c186aa0b02a25c5a909ed5126096878aa01b0e2c80648318aca4d54418544789321eea83cc72320f151160769254a887234c3af5441825650f2a1fc0c324a91df62bd85a50efa174aa1ec38f0b7d50ee1c7925508ce1d5aa1cc0d3286f1acc1495435818607a2a19c5a30a2a173aa18c3a30f0250a2a0ac57b2829489e35992270ec550be32a824ea85b0e243c184dc8fef200c3fb542b871249b2a0ec5a1073a1c4ca0e53c78afa0e1c2df83a30f0216949e383b6a8530e141a083b6a83f01c412653fd84da1a44140c0b305014fc6136823f051d4fbe13680d305254dfe1e98873063d4df69f788c4a38f1aac828507982e20c82828c39d0b421d8280ac5a50ba10af640882bc9a330e8c3bf83b69a2f16a43a140859a2e2eec0428c5b1a3a4dfc2ca838703d6498468c8d150d2241442c492550b7e02b4084812b199e41e4692839d0ef2405283cc77f09ba33c43fd8c0ea0a3347468a8c5b0d22158c2ca8d2307021dec9aa8746a02b4d6464d500d8256079a44cc627046d07862ba868f0eea502c3a340859a2e2eec0428c9b03c20e243c1857b09ba403499785d50d76145444c8d1b0e5233c4692871320a140360f08c5b0af60e243c1926d0942188c248869d0ce6124407680e716ae345406986ad2029377e06989f58526403424341e198b62d5c69181e1016627d20f0c1e113eb34542bc8491265e34943ba94251055078634785750e660dfc0e281e1199e085468c851b0aee167c2208457108a204c3dd88c7092e4ff4371907883c31a3c2ba873306fe07141c2834119360e6413694011bbe1ffc3fe82970f3a231c0f093fd119704249be421586fe46ac37487d311964ff2042c5af0312074c1c381eb24c215f43dc82150b7e02e405f87e3023a04ac3a787a51a2a0f3c62d86910d3e02121e7c783094249b4199c62306661a72042c18913ee27d468c8d150d46333c69180230dd2014404791c720160f3c0424d179776507c1c38ac50416347462d857d0f72498489485bf1a2e345469293f11a460e042b88775284f1d1ca12c8bf242a4f829f8c783094203b49f854158f0649b268bc57d070e1a3c34894150f06345aa11c5710e8d44a62be9129265d5086370811aa83f2eec562820716ad50760ac87632837485c0fc532f8f024cbaa0cc8210fee09f2a0bd4110525505633f868f0d2249b40618d16a82701d412647fb86f20a64195822905761fec142539f8c4e08d23cac395038a0d5c3ca881710124e7aa08c7dd1015503e1c284dc855b0ab40f0504f8aee413aa06c4570a6e16d2a05c26d117e231c40187fd113e0a3c13e86c984b61b22a04c235280f18ac31383e8a4c3030c93054058d764812a01c7fb058550061368280a7fb1a4c2b88748a7f30e3c93653f78ae220c2407c38f03d51fee40887fa857f1fe440782bea7e7168c2e942bf85020d5415f53f18ba617542d184c70a4d4fbe42e84aea76b16749da4b8389222e0a9f5c37d0dd21d129f4c86b09d14f9607180aaa7c712442bc85cea7c3167c1ce93b4a7bf153c23953db88de4f5e31293d8a7ab1aa492853d39ef211429e8c44108a14f262d2877d0ba14f1e0d985d08cdb0df43368744a77f205c3ec53bb8ca2093a9dcc49d020d4ede3e98860a76b1aa43b0539f85ee07cc14653978b3e034c0fc538f8936140a9bfcd1d04122d5a9bec6e305bd0be611f82f8a6df1104243535f82660b7a9acc6ab24a120664048818a6ab232441385b4a4a349443b05229a452121a995c5a724594c1698b827ca5ff0a6411f879510120a3a901c7350e260a6490152f5a42e07da976c85309014bae2ce92e388824a8a85fc6b30ec1414635980d3217e03cc82852d9821e077295bc5f10cc519b633682bea5471d844298486a543110422b525ba72a19349f44139827216fa91dc863108940560599014a447208c46b47b58f6a235a906c85d0955480e4148762896f12dc2af51fb8afa22f28f8c7130ebd476e2a684cca09f168c8275079899a13441e5810920f211528e4d37f08a146ae1bc856b0166465608a81e0a2ef146c2bb85d0a25315f485dc38701da4d02844c45720f33df40f0504f8a1a174281ac64b049d40363cf88569efb204c3e7486b90d6235a7bcc82311913a363158234970711242af4b8180962212457d0f303aa41e2438d25b058520d626386a2903b0124119481582921c3419047f38c4208d23dcc57d24bd1ede11a82330bce001c33745d98afa4d02270c077253513761cf833f076d11de01f82368887107443842d980de488a13bc643048d) (q (ReplayFast.packedGroup 6 0x11fc22147a1839a02143d08267080e3a023d0c1cd010a075c77f928b0806110a2f0c41d000e2264a4985e1268a07340eb828700f202142218403080a3bfa2f0c41d000e2264073842b0826075c221847b1d3a11fc23ecdd704ce372a221cf2104ce3a1220ec0e7007635ac9a28d97083a104c2478d8b088635ec12d8d7f0076362c23f8d9f08f7194495a44438076189c045847f1b3d107601d93451b2e35dc0bec1cd0cbe021206ac0d502f90a26144826304ba39da144cea904b239f2143ce3504ce3962109ced504ce39f2043c269010d075e0eb8eb904b23a520ebc26104ce39da0beced504c23aa20b8cd7f04b635ea0a9c36706da0ca4134825d1d72195c9f380790bba52041fd410d9e42100c77f40d584d2097475c40b584ca09a46bd40879b2e098c74a403b838200ec04380b501aa03bc79c8265000503de0b881ba816b192c443403b810e03540e0803b012e19ac05a408781aa070401d80f7012e02d421784290aba152c0748091010d03de035828681ab00ec0778ecc816b3a5412b8eb8812f025c132825f1ced025e73e825b1d5100ee2a98559039a00ec0da81a9021a025c11083f5125e14149e2809910e63c740428e56812f00ec0d481b50aa6156404b80b50c361074a568442816b043404b83c502a600ec0da80d51d21025e086803b016a186c33580970ed6199205ac03b013200ec05a81b5021a073c0e881cd010a3c7421192b301ed0436047803a816b02d40e08e348077070401d805f81de000a01dc05f0076019c035806d00d2371470a8e1d04b6389c8ad847f1c59021e237809503ae084c34e405f8076017c144847b02fa043418780ef010d04362a985591c4e096c70a83f50a160434282417d839e154c2ac81cd02fa389c12d8e1507ea4f9c285447b839e07340bf8e2704b638549408221125e386c0e68e1d08020214143c28704050a2630d866b0cca0a1e04a876a80bf070401d81cf039a3844034817f02fa0c4c1878e3500be02d20e0c03f1131017e33585530ab2107421885008077070414380ef007600f4071805e850f03bc72842458c361a7202fcdf50316072c0e68db500be37420ecc61b26cd0706077889903821dac0ec4213839e0744a4841d98cde4f0c07b41d7839e07442fd85fd00450706035889901de024433580f7810e000a06acf4904b63ad205ace3b04b63962043ceb104b63ce2041c64d0d71017e0ea9496804f3cf406a805f1e06020c74b8619004e0ffc79e80b51e4a021c9bc88951e9a10ac7af82672485021e05a8f2500b2017c78180831d2e00e401383ff1e7a021c13385e0816b009c05a8f3c81073cf401380831ebe10ac7a64083804e3cf40418d9b085a3d32041c0271e7a020c79280b588263d32041c05f00fa196c01383ed0872020ca6182691db252ac70180b51ee211fc12240e18c564e6205ac05f1e0621dc3288075049e4ffc71582e7000203d40c69390810718d402f8f030c16009c1ff808327523cf40738dda81073cf46e0808301c2376a041c05f1e06009c1ff8d650382016401680870f461e8423e847b24d64c449c3949c80bf3cf4013841f1e99009e79e80b52912009c6ed807300ce017a013d489016a3cf40138e2b00d201dc02fcd9b1e4a10142f040278f623c0c05a80071e7a020c3d78d9b0056009c74b8dc10c5a017a041cf3d010603560778d9a81073dd40a480b5019201f403d87b11e06020c20794c281073dd475e82190f623c0c05a80511e7a35940e0835f0396152c0e680ed1cba37040c881f3013e020c49f8aeb0f461e843d281d703aa076496d80d50fc6380c07b8289050e22a441083e9117e2e2c3a3877b04253dd6a4487b11e0602d403c806b1e4a366c2028f5f1e9a187c325931c8f630734a438f3d0f5e366c20385e18bc23d7a3d7c0ef1e7902d6a648dc10f623d7c79e81cf03a2073407780e71b3639746ed8db1010a027c0298405080e3c947818f4d25663a5c3068267298a012c701819703aa020c3d187af254e02d4116844b05723dd4a65c629294153260768f3c9b67130c38347b19e7a17869a28f4c848b52f46ed4153839e07446d940d584321ec435e8247048a03542f081530f0d531e28f851526c953163b59294a9873af41308f5ea983001c06d54bf839a35dc6cb8ef3010952f60e881cd00e2036aa5dc25b000552e62ba83830e8d52de2038ef8a96b3ae41458f629d3b3a741338f6297df52946c794931b2504661758bee800b001408c54b3889a1eeaa58d4a51b2d52be0f98d769e3b3be47a484011e3952462f685ef0045108e312804108465242726ce4d1c89256e2fd85ed091e1a72497c1cf03a20f0c020802291ef23dc497820712b536ce10f803f004536c60e781d11b624acc6d954ad91861412a55c1cf0396012416981b30279528620f94a09b67009c0168db2a5134a2434d54a982ae37ea6d8c02b004e36c2a53c3ff0806078c79054a59b1610046c34ef39b1e101c7795021a6f22254810532580b24c94a4e54a3883e118ca50c4c307a9527e28883faa93b01641f8549b8c4a5242a4cc85b1071525e0f98a4ea92b18cc33054938c4a107ca48c46307c51dae0e781d10ed5523e30d842b0cc552361768bf6a917073c1b3836d039a05fc0c381ad063d52260e69487810a3972a42c41303c5393672684011cb1520ea41804d0082) (ReplayFast.packedGroup 6 0x4da447c39d0ebd1fae1c185750f96486c0ee88cb07cd1fa62b68111070607723f1c59923e11ec62c785690b711ebe6dd8db90abd1e9697481f4800b027c01780048f43166c0a781f48f0f16e496a875e8ed716b41d484f68e3305a41d2831c8dbb488404246838aea077a2f0c587268111a61d4888e869b011411c42ff88be11a42af42fd85fe0d3417e425584aa08021a4c34b06921efa241c5970932120c27345df80561834426455981fe1b72233c04b22c5105601c861926790fd603480fd0346060a1ebc14f02a22eda19ac64f0d69076620284071dd5075e15c822c82331894a5140e183b2365c01d80270232362c1eb800717de03849218893066a363a070c1d91b2e009c07085f10bce182c0eb43d7823203842f885e703b2365c0138d8f07ae5294231869c87af07646cb80e10ed60f5c6c7862f00760cd494943d78c161834a41433581c217c42f381d91b2e009c93584670d39046607081190c9e367c1b385530ca61dc46d386571afe0db403980771ad635cc193828b05ea1aa464b411981c2194c32b81190f42364a0ebc69d1b0e118c6c7411981c2193c1b386531b4e195c1b68d73064e046420a8d6a823335fc17a8d9f039a0a2c2f040e183b2365c38c8d9f07ae1ebc0ec81d72962365c7798d930bba35cc1ff82e51ad61c646cf803b06ce0db46c180e100f235fc18e828b023103866c1855903ae361c0708d7b00721ebc0ec94b11b2e3bcc6c985dd0c160ffc38c8d9f0076009c1b3836d07f613e419083350fca0fd41168d6f05561b1426387e328990cd60ec8d970f5e075c6c994b107fe3bcc2ee8d7305ca35ac02d86bd066a1ec22acc1d71b0e03846bd80390f5e0ffc0ec8d971de652c41728d6b1b2617746b9805b0e32367c318803b1b4615646c193730fca1af434183351afe01e443984d909f2369c36a85de8ab307646cb87191b3e0f5e1da87a481c31ebc1ff81d91b2e075c77994b105ca35ac6c38d930bba35cc02d860b077600ec01381cb0a9615640708da30fd252ac44c80531ade13540128d69095203d404f8be7161625f43c380b3105e0f5a3f4c0e1004e189c1af836d016a0b7c11a40e1804e189c3d781d903ae52c46cb8ef31b2617746b983ff0e32367c318803b06ce0db49cd8d6f01c20fec26c84f928fe360c19093630f634f9c6bf40e1804e4e6c6b786270f5e07640eb94b11b2e3bcc6c985dd1ae60ffc1728d6b0e32367c318803b000e01e407082391afe360c155828b031e4c0a0ebc7af07fe07646cb80270f6218346bd81d71b1d1ec66c780270f62368c31284632942364a3f1c74b1b551ec63d783ff004e18941e5803b0fc6520c02587b11ade1fa415c88ab1b1e118c1ea84a30de61cfc34f47e38f5e009c0ec8d9717de094c6c747af9b1e1c643d78d9e8f630094025822d057235ba233c46308cd1ebe6c981cd1aee02142098d8b08fe039c6b547a58d8a36aa3d0c4fb29151c6695a802688cf361c2258467051200cc6b4471185d609220ecc02722b6076420ac0e71b1d07666cf81d91b1611fc6b541d9804e363c20a81d88bc352bc5cf447d936e251c104891088f700e430c930a8887073c0e8896f12e2008a20ec3f503364dec3f543f58c324b72144c60b2625094e205949a848b102c0eb42138ef64a0c3a341d788c601fa029c045113100ee013808700a600ec9e281d71d6a096474841d78c3622640458045278617c434e930d091e19aa0a9c6d50e3102d602488988117013444c403b8076021c6c94053804e021c01d80531b263d241308eb480a7009c05a8627011651fc0438899009a0124012803b02a652f46c98e2300a637520aec8ab0de1014e0298f491df237ec7a994b7031a094ca5440b5810e00ec6c98087016a3d220a9c1cf0aa615640e6807506360c3c9fa8501030d02d604382671d21022e01d80871b263d241348ed0810f00ec2ae854b0116054c043862711320114026846f02ba0354a5e80b481ab03546cb8d7f04be360a05ac08b010e2264022803b01e1021e0a9803b03ae021c6c180b5278a365a043c03b02a6075c04393c50425021e01d815303ae4f1404341d7851235ec6bf82571b05054e0a980071132022c01d81d702e201e4038847b1b1e3a74221847c83af054c0038899011600ec30d86650c96363c00182591d6105f630d815c82a7022c0e7835f0a9607440eb815311324acca3f817d07ea1a7a0aec15d0489054e0eb808b02a619ac33284250be21dac0be869c850f036c0784153811600ec0b8866f11661dac01d8171297a03c40a98047086d054e01d814b02a5075e01d85e70c36189c337817183ae05c46cb417d8aba152c060846e82a752fc3d08286811710742f081530856022c0eb817d0bce19ba0bec5e102a610ac20e808b03ae123c34e85f10cdd022e0a9848f082610ac20e80e706be152c313808b0d3e05f4a3f83f5876a12820bec17d04d2375c790847f1ec505f67648edf08fe37320a9c5e1083a039c076817d0c4e22640249345046a0aac0e881cf256636c40a98e451cb237941308269080e38ec71f83f528fe39ac73286d502ae1c449f64153839a021432f81cd010a07440e792b30396152c2ac8eff1b7a37fc6eb94a70806075479081531daa51fc94584d51ece52d42548b2c82fb178420e80e7268a075c14388771d3a05f46eb928b0887))))) (q (q (q (ReplayFast.packedGroup 6 0x22961cb88a4a9a73a349cf841aa9a31aac13692fe818b03140f446df8ca61b7aa67c26d06f21e3a3a4c37d0e9152c6a1e947502850abe3fc878f055e09f2716ce2d1a6a1a4463b4e2d8d1a38b291bd4b1246d53363138698a9930f8402742fb865a0bea29cc29313ea201429c878ea98b0dec08794a51b0d1bce3798d08a98717dc2fe86b48cdb1ba42b681130cd922962cc88a4a97f0df46da4fd98d521ab465f435782a23f6215ec2bd06ad1b6636c8726a97b19fca154eeb874e3baaa5dc6490c054c2e1d2930a927f50043e7893ea96f20441ab47c58f8a1f32a5ac3832969480e1c986ab0b32480a9a6c09d25131dac90880829fb30e5c389934d0fc51c663119288869f519c0b48fd90e310a563ba8cea85230a541a78290a96b1f2c90d9237056a0f9aa58c2b907cd52be1bd856f022a07726ddc3951b7552b62f38702a95750bc9dd8770a9530e5c9da54a78f960772a52c7cd10220aeaa51c04500860b6a7bfc38d1efe0eda379c7131a951bbe1da8f7e8bb71bcc2ed86eea943194435a549b871a4dec1f45497a5fa505aa4ac2df00920b72a49c5a1073a07d2a48c38d0dfa16041f4548b8afe11d42aa84d4a9130e2ca3f54878f0a0edaa41d417007e0b6aa3fc12b27924032a3ec4551ef24fda7eec25f1fb951ee3ba8c78a8ef188430e82e0979f05440a68bcea8af17e42f8872aa89b143c24d943787b24a1aa11c6230d354efe2d4877085ef4efc17b52f5a0a20e742d092f4a82f0b6c9d4823685074c5c14154158c4e1a6a452c7130ec5200640088a4a7db126c28793eb8afe0f6426652e98be21a6a958c17702e6008a151c73b05453ec62bf92b09f5f3ef47d8825b1f5d3dfe9748b9e814f029c7bf4ed98b12072c9fc8ed90ce602729efc49f0abd4f563ec87c58f8a067a9e4d3a910de0b6a40ac5a1073a486490a8814a7530b6c31582dea7334c5c3a44dbd853e36f2713c26d1c4d4e461928d4ca70f15c43468748a6f70b743138e5ca44f167491353679c460dd213dc26d04f54d8e1cd9436a6b31cac6e2531d87424882986c57f08d94c2e2d5817b04094c0e1c9839b1a19389e3568e26a17f1f3c13d4fd9a17e0c827e9c39907362f627e2cfd31f8a09947ec52f7a5263f2419050e58aae15242675039a0723ecc868826121c9458e3229162a5d30b5ca1e47a58b361e9296ec56f25b94a8e2ce92a2a5bb04440ee4ed98e6e1dac04e85ad0c9a3b6296dc3a1076d3dc67b88d08a5b3004412652c3870648da447c39d0b42223c82852b3a1be0bb487652ab8d5244ba7f7c4011fdd4a4e14f831ca5031acc907406f840201bc9105239a42a1f8a8f8c70105b9462698d866522c7191c3b84ef39de63f7289ccee71ede09a46d650bf8caa01c433750798cca4c6c3239258a08b0fdc2af50418eea32fa81ec59b073a1f8c0ac888ea07740ec131825d218140ee7d882571f5d40e681c825f04ba3ef281cd0d704d23ec27e8d115222e1b0488941558c8e05527bac7f10f913dc61978ade9ecf0cbc8684f5f80e201d481c4f5380d2060a7a6c3a3076d3d2603a88769e7b4eeca1792589e7316646cd4f2589aa134c24d85289e4305241004f1d8b424bca781c00704993bfe14b82da9df350bc9f3824d00ea141a779cfd104b6401a423c5ad0752211a775c7230ee13b7e09982e09db349040a34ed58d4a1c346e24ed18b3a42fa766c1ad04013b260b783f30a0d223e90b81f4902b223c40a81f49d7b15142aa84749d6b08947154eb18a864f7a754c561246908460b382109d3b1a3c74bc26d04f90d560b093b886030a5c410428d851a0d541804e958ee64fda3e7c7fd0f9d3a4611f8c249d0b01d43374e818b5a48b273ec70105bd39de0918135004537462bf8dd095af51cc1004847908e01c48224a7595ae056453a4e6586d60d7416e4d01823e008a2ebc2010bae060a55dcabb1a02053c5da4e5d85ba0b7c71fc049046d38b63478c629c570a840114db98afe0f646dc84cc9c4f1d4c1cc94169b831c846e04e23888a111c1394e1da212000c12d90d29c3740f481d825b2081385602292cc85470a8c1ba4e038bd6179c3954dffa97646226fdc04707d537d600c818282bf10f40af84329bb701ac1264dd586aa0a3a6e8c3d908d9373605382729b971dac041809c858b0b141ba4dc58b5a0ea43b84dc18e3a180a465c583119536f61d2837482730e2c09c4dbb82b2166c0fa4db98aaa11b26dac68d284536c641187fe9b4f0e2c2df4da387364d62252c73509492cb64be8b2c936f1de44db49118ef224426cfc37f28f5186630c92c2817b002405e4d9b873642fa6c9c58f247d185e304949483af185c0eb4d8f874e41e26c5c20d28ed07660ec94a49b0f0dec96c4d83820644e207dc1c701f5225e0c788969aff0dfc49f488f8b42223a3f1c3970fc51a0e1c186829af700e497b427780ca09da6b9c62b28fd35be2b693ea9a330e2468c4157806e055a09cc583027135ae2bd93c89ad313f491c48f9809623e241cc063107121e61d088788ab30e1c0f5434d8c4e0d32166c2cd0ab1119e31484669acb01349554bef871250525cfc58928ad233e21488ce90e701e4439423b809a08ea596c5ad013a1dac916864d0e5526de9f092d5242525f61d09462928f15942dd493f8ae651f2497c5a70a361742488c59327a9232e2df93410142) (ReplayFast.packedGroup 6 0xb54a6f474d8e761ce4392872709b20b9c3a64d618b42506a3a6c74d0c85072639e873b078a52ea0e3c1c70392358410c8790aaeb505478252f1a82a3dca793c73b0e6e1c02704cf8325e2382247cc64f2ae6368241ed4151e4d0236aab83cb282a23e47578f2700ae181c3608f290c9a3cb404683ff258255d426284c31be620f479548f9aaae18b41e1873d0ab60dcc2a88549043e1b7c32788f91f0e3816360800091f3555c32783cb1c0a3dcc760860700ae02341ff92c12aea23e42618e09107a3e0a702c3cb0d8255ec79f840b25823d3c47c84c31c0a20f47bb4c9f8d52327aabfc44f262555f62618700aaf73acc7568eaf048a3afaabcc0570119505639e8737282955de39e8739066955d678f8efd1ea2193caab55738e7a1cdc36094151b3918f6203863c8a0b015c1e2873d0e761ce410f95570c061814ab995752aee1cbc27c8504aaef1c4471845058e76154439c85570e4e1412abac73b0e7255d2ab9c73b0e7255ccabacf6b0e5e13e47a555738e761ce42038f0d1dfa55c627c872eaadf10142038eeeaadb3d2c2028d94aad73c542018dacaad30bb417a8e18aacf0bac7185565898e1c0247cc62d11f1558e78e8bd4aac313ec270555f9e32100477a555d9e3e100477e555baa8a38f2aaccecb00ca3aaaaabc73d0e76087c1e1862d0c05108e7a784231e6d55567918f0108063662a3cc38928f1554e09f9429028955463468212aa9f182c2009242aa9b0e1c0f348b18afe22c426a554b9f5e099c13090c0aa931aac2524e2781a6389aaa3c3810d1e084aa2dc5950ace1deca2d55458402021299ac5a70742080226bc14d25e60cb49ea403d80d200f426b47e78fce4dca321c6432669434686190d104b23ecaaa1c57f08e9550612b8fd49e9b0e1c7a644cd8aaa151c266553faa7e3f3c7f282571fb554fea9f826304ba44faa9fd14904b2460aa9ec57f099954761c2951d076d54ee1c4841aa8ab158c2c794550f5216da56bc3a115ad54e60a69537872a0a12a3cc7830941498e2ba85b524c60f9a9e7d4790d321cf49e753bd9b0e4ef43d0435785320d5a9afc29f067a4d7aa9ac6cd2a67227c44146f98d2e1be41f4522981a648a2a98c77f064920a639a826d1052366a9becd6f0dd24df2a97c37b03b954b61ce81f88bbf099c2ef40bd839602f2a7cc39529f154ae1c392da86ab04841aa4ed187363b42497c577125d075e01a81d69b170dec6c552ff87264bfa1e7c57b079d0afe1bc82be8427159c109537f80ee4dfa470d52b12120834470552b8412082c46e4a5194a2299c1068aeaaa532bf4a93c20d14ed2946104820b14a1549616e88a905b5548e1bf81deaa43004400380c684a308841285155823e45525e9c5930b2a163c5e9551f913a4fda8d0c075234137ee32b860288d711ac6fd4ff184ce09648c34feda3663fb47f88ffea59f15542a392cf09a913462aa854709a154761b1835905b9546e09581bea02f113c80b55198b120fa2747c00b0542049ca0b449d893a3a3a8e9c407236936f60e68dbca37f39dc2df51b3a36646fc20191d2aa2f46cc7f68ff188023fc28d9c405080e46ca9b8c62926e1455624f915480ff01fc1ea874f0c520b82a8ac61d0c420b72a89c5690aca158c5ac47878b261e1aa88c2ed180d543e26784d10dfe0f8aa51c3990509095632a831b04a94b3e03f82e0a31b0f8c0068602a303528c06351698182008a747c2a11d1d455615092cea28f02cc57544bf8ace15a42b28b60896f12fc25b513d8ace15a42b18b669a03010c680513b8f9635fa89bd1cb23be10147fa4fe38c4a0f526fdc6251bf53f5e097804e8fab1f540fa42858b2a0a140fa42c5859e0b127e6c739053e45527e2cfcd1fae3f1c12d82671f893f5e7e6826904be3f127e3cfc704c244da7e6cfcd1fae095c1318fc49faf460412c8fe29f9b451c89e825d1f993f2e8b48fcb04b6099c7eb4fcb9f96098489d5169a2d23ffc12c918caa1b13f4100550b829e4252a84c5670aca2f12a83c38b039638ae9228e2b06e954162f985e70e0147c610f822523e151469b894508bc3030c2f051f18c0217bc8f855038716072c2fc8dcd05450be61c982f8aa03159c2b285631a5539f69d48e7ca9ff163c2724df5802237d2a7ed3bd1b7553ee0098007028953e62cd815903f153ae2ff85ed0e0d24fe0598691127d53461bd822904da41ce1c9823f1cf24bfa813d02703aa41ca78ecb71040e2b7a6eac39706f21cd4a6847db840e3c743ed88090d5608fc6ea94eaa9ef1aac9f854f584da0a3a0f0c6ab06fe0782a79cd65273e53c69a88470a97b152ca5e803a95332e5c1038a988deb160437a84a0a807128433f86e3280609f2a77c115294a52baa75c39d040e0534a7554ed9b3649246da54eb85ee3c72a74d2490e8d539e14c94ce95774d4440e81e694eb29d455d54df8c561c0a20ec02d08393d362c19340979f0e1c7a64317862e0dd253acbcf14e93b661d481cb0e720e3c9228ed8862f0c5ca6f54e58ed60e1c96d83a90b5a0804189906b013a072c39c94df014e0dd2a71c2a906e953861d1838920f2187430d841aa9bf040c370c6e1055146561bd856f232953761268ddb00ea06daa6dc229184953660e181c515f503162c3812901894b8e2ce86a925c5535e9128290a40709b49014ad78b562b5aa6ac25b1fed)) (q (ReplayFast.packedGroup 6 0x224444a926b26224de435780291dc6359c785833704ee36942168dc32a8a399a13bc635005a4ebcac6949d262612642cb84410ad6219a014c311085e019c10f862b273622dc6b68f0d1d8e37c413b842d1b1201640148d758336022213bc6bd0e7a1cec39c89771826180c32a864d1d5a3c1c35982769adb4e6c31580670e761cdc38084a3267a537c01b80331ae203ac6d746138d5e18d418880670c2622dc3304d69aa8a39d245bd39b0c5618d4188842f00ce1cec39b88b71dca3b1c6f680370e02128c99e882f262235b46b495871c32136403183f09adb18d41f6806706d21ce41b795591d560fc413084d91b0a31763948dc3063922de033855106d209a412f874d1b0210b46e1955a8e9b4e6c31580670e7a1cec39b821f01de36a46b88d690caa1c04ac38d750c06143c288818f11d5184e0338ee30cc20cde13488b6862310bc2158067066e506c3098f691f160c447618c5d0e9a19347c1865d0d8a3e3a62ec261116f03bc6d24613866e10bc21586131ed619747c886c7282a0002188c73b0e72195418887268c270cdc21580670e7a1cec39c8d6d18ba18d46fd87250e4e136427e82e7062222dc35b8612916f3ab46f58e1702ae018c45b4dfb80ce10ac19b865d1ada317432a864d1bf63b143628ec09bf7193419b941b00ce10ac32e8d6d18ba1ce430982e70e5213646fd86428c270cdca0d865d25e2184a6fdcdfb10754bc63f78dfba4d637ec36386c525e1184e03286350c26092c13086ad01de368262ec7391e0238040ab882f0d7a4c4499d862f0caa193475d8f6500ca190c26c8c5d0e514cee39d87390e4a1c9c26c83110c863aea6b6c2d310390cde217842b07da019c39d85510e72155c7a58efd1eae18d4a0d8f55066e37f46ec85e70e4a4d0c393433787da1cec2ab87390aa2215475b806502ae20bc35e93110c86136419b87291ea2317617386ad049523e642a8eb68d5f3d5431586ae885f23e421787390c82173435d8f5091f310bc2158d6d26763c047a58f65282a3d849ba8ebb18ba10b46cc802d0c22019c9c2868d0e824c4c7b4882f28361af447c8ed6a70b1cdc39c8d5d0ef2124c2478e2c98bb3d8403387371a46019c39c87750d1e317299dcd6d085e4cec36392f0a6eb1cf439c94a0a6771ce435d52d18c16181caba4dc3807e10b49bb4d6d885e10ac7b78f891e2a50547c08739249a182c0338d6d10de370c2278289105e49ac98888931072490c71992d11e923b12968c26101de36b26b6c025046d10be6b6842f0d821b14a0a8f809bf73e3c78a95851c1d37660249374885f505432e842f1ad9372676d82691b3935b62158f4b0cba3dbc36188a7a82a3d82426c269005a0674426442f8d823d3a215c8a7085650547a788a708561884357842f26363d4477e86c30ce2188433286470c5e207c1de86111eaa3d5c7ae8eb70daa086444583b50fde3b4c47cc25d26751abe39d873727361aba3adc75b0001229e0738621107e019c2a883690dba1bc6731847f1b9110be378842f0cd51bc6335842b1b291abe872870080cf4f74033465d8b9a190639b87390f0902362ad854908de014c23640678c82019c0468d652aa91906033808d1aca0dc6ab78d8d08023622122cd91080a3c62033c24500ce02341ff80ef06e235943078621107e374c23f8f408c1f557c79d437181de023423b86210c5a557c7914245807e02341ff809b048a0f0c2f685f5047203bc1ff836106de3cdcaaf86af11123cea122c55b06e20ffc01f82450c1e026c1b0836f1e6e4f2c0da8641279208ca320c55b06e24f94122460f81d603940554245807e0ffc1b78557043e008c12280ef1e6d02361ff83710ab60dbc2ab821f078a0234320803f00da03bc07480e30156008c79b8245a6ee4f2c083408d811a07243078d651e01023630783ff048a197c046415d8daa05721d6c079290902361e283ed0e7a156c1b985510a92087c32e862d0476555c9608dfb0dbe0aac32784a311f202347a08f511f0e130c7c186d50de2229c35e93850e2a38ba046d5570c9e15441e2821f0a921cf42ad83730c5a1b7c6fd83ed0e6e1b04362808b011a3cfc7a78f811db617341d648f9aaf61b04760465daaee3c1c3609574848b183c1e283ed07fe1cf42ad83730aa2152410f86050cba181c6fd86df2af655d41b4836f04764b0412282d509860c7c76995111ead19063078d892aae193c6d081c92ae63662307c641080e087c30784770e761cf41e288f90c051abe9e581b505bd183e320840707fe18ac31385e70c160eec17292d100a201dc03c806d1aea36046ca8d9d1b4a35b431b95771b4219c4145860f2b0636a2307c2190daa0bd42f2860f049519060e483ff0c82366403692d10392190423b8d988393087c31081c88c830eec1ff8f3b1e96563ca0d95831ed23dac30a86d50e2a38a402a959127ce3aec17a86412aee039c6ec8ebb04321ce47b2828b0496325c3f786af11155646ac1836906de4a2c193558f87fe1c5476b836906de38a4a408ebb063a0bac12e8c06aae31cec39c86532ae152069f3948110e5563602a81950c79562eaa28e5a9bf71cf439d83c51bf5562627e95878e761ce432a8724ab071cec39c9582ab0b10040ab55838ca6560627c8724a9bf182c20393aea977101c77a42458c0e18247bb8f43048a3caaa0dc73b0e6e) (q (ReplayFast.packedGroup 6 0x21fc315c7cb24361a0c22794b88c2715d49094611878643c425d8a2f13ee123c50383830aea55446da868d0a6e4f4a25dc61109760f0c2e285cb1c9239149204611878643c2303c5c90b8649022f1c5f50bda19922eec89d2971176e3e5921b258612a41f345058e72169492044c98b9a39c42e685c10b8e39d492044bb878643ea184c3090d0110be2f385f10d3906be03581ae87eb01541fa442b8d7a4c447458a8287eb00ac0ca826301110fc602a949887db11ac23381ee866f1bf49af433587021a3c2b3874685df197c5c442d381ea4c6213bd2670b6909262bb85ce83db118c31183d5099212ec3a593cf0b8a12520e4cc250cbe34720abc039267903ae2bd947881cb21fc909408d8d823e02033cd65005100de03c8876805300a401b80e500ce19540e4827680cf039401b808d0052019c0758eef1e460eec308862103da4ecca0d8df31e56055c41786650c5e1914323864b1e523cb475786710daa08643c441ed80520da41b78ecb03da191c3258f2d1d5e0c7c12e951083db087c39d873d0c42180c00792cc81d703940e480eb03da3b5c12e88b31d7507b601b808d03920394abb8f65076a1b0c7b740eb81ca072401b80671e96104c60740e581d600dc12482d301ca55dc6d040e580ce15441b4841703da039436e8e6285a700a413bc0ef1b19092601b8249011a00a43638f330052197478f424981d600dc04682492aee1b1c1da8f88849303ac01b808d0c0e09dcabb84130cb6019c1b4836f1dc209a412485dd29020c747178ec118020bbc282427781d655dc7a842498cae194c76095791f0d03ae01b86c1011b00a441e81c9114e1cf439c833500ce1ce4a0a92d11e0a3dcc1dd808d1e9e104c60980eb1eee0924ac1800084931ce460989730c62185c36a8891038f1a9c3c440eba82a0f1439e855b06e615442a4821f0c56197436f875b1f010236a0a80ef1b3a019c6e482611d7e02342098f4e811b195c2f1855106d2551472f4037811a00dc6db82771e7e3bd439b844f1a723bd422780ea806f3bd4046806700a601149a88f3f046e0aac3158f43006e0b4c6fb84a902ae20cc45585db0d1a03ae3478c64806f00a478c81c91e76011411b862b1e86179c0298f3f1dea182c1dd808d00ce1cdc0758f3718561cec39c80372b023d1201bc6170daa18cc448803717ca25a43438788806f1a2434989790f1100a601480371b6e011411b873901be374c23f924d1e8103ae767826901d2364201bc029011a00dc07581c71e76092413b8f3f0e7a1ce419b881d05a63b3c12f8eb30d8252847a04337889e3d0c2a487370aae37dc26a84a918be1a3c69542498e7a1ce413b8f3f0d823d04a508eb304c2097c6c892df1d9d071e014808d04ee18840758029011a019c39e873b043e3cfc0e38f410c7619c419b86030c8e192c7a28eb3049238546db4249843218441de8739089e092441793110f12190c3878d3a866f00a479f81c71e8203ac310808d0e7221bc6db844f0d522842188c4a91435071e39e86450e721ad2075c0291de900de0148ef5038e1884188861101d600dc0848029011a019c19b8f270946439499e941b105e20dc76793110f560fb46c8803f08624ddc4618e1f10723d121f6c0591ae90cde08485490e6e155c19b41c7862203ac0848029011a152439b8557038e18ac19bc4d51e8612a460e868d1829071e0148f3b06221844014806710de36dc0e38248862300a4046873d0e6e533479f42778e7a1cdca6641c7a4d6224caa740eb838e00a404680eb04ee36dc0248899066e3cfa13bc02900a63cfc014808d07da019c39b886f0c4210dc6088c0b0d262f8a075c02901d603a46db40eb8052071c05a8f3f089e03aa124c0332afd03ae01480ea838f00a46fb40eb811a3062031c0eb268100a6033842f062200a403181c71dfa3b4c7ab824904d2097c6ca92691d6d09267698f571ac6182431a83ed0e761cc42a887390aae45744498891112a49ac35e931126f2561413b8dfd1b2a23e403290c50492190c71282e709b20fd20e3c06300520c4421780670e6e1ce41f8842d0cba10ac35781c70c263b9a0e3c6090c6a1cdc39c915d185a30ac4498891112a49ac98887751f22071c78a46af8e6e1ce46d68613985a1dd4615442b8cba0fc42168063062210ac89c94150d8e372223cc4790f75071e02c9379077a1cc4ac68277005a357cac481c687e3018c21780670e6e1ce41f885cd1a3a349469187730ace164c2da887d10fe485490d875f0eba0d14360874687e30c441b08369076d018e217842b1ed63d2c780831100ce1cec2a883690e720dbc30985e70e4a1c9c26c84fd1c520c740318d99085a562a031c06326ea3d92031ced7032a00b403180670c76216c1f84613885e10ac7b58311005238fc309465581de3662309ced71e021b8c39e873b06c215241b78557043e0b7c26a8e0104720ad4254800f007e2fec3018d990caa097475d4029862210bc21580670e760da439b873906de00a47808f4b1dae3da47b5862b273638043808037094650547b08611267a20bc98886130d5e3aec12e86431b32136462e46af8e6e18ac39d870100ce1cf410f86552b0e1d3430185110a1e066c4754613805210ac7b4862b282a3d84780855b0a9221bc6df8475066f113c60c4029a5a20c4421780670e6215441b486131126) (ReplayFast.packedGroup 6 0xf1c1e1954292f316a4294497392da25ec418898692d32e7c263943c92ab1dec520490d921a172c4c3493f921a08244a0492b8a2a13749ca4927a1e2405c8854919aa6a16f242dc5fb0bda1a74a48885a86e30dc4aaa490986fe24fa47cc6911b3d23de2c2869a91e717ec2fa86b891c31ce401085ff07461dfc1c4942909ba0aa4461483d8ad220f246ec3c5078643c487e84012211230e2fd801d1ef522de13994e285c70f0c17190fa916b15a42b189268b971dec2e548a7878a0f0c4539459080222ae2028fea914f0f141e191b10c76473244ec3ef0901222e3fa946c90df0ffc29585c490cf44ec43f483d841a20f242dc9c3131e35fc48c483d8b6e499c6c5483b87324ef241cc33b076d20ce197822905325312417c753088248a238bc559070e1624a2094eb0e2e0fa2358c5e10d610bd62fd85f50b5a0ea491682010d720bd240dc65f0da11e262bf813309a912bea5793b7095d1c5e2fd85ed24c21a72372c23f21b11b5633f8474857752dc15d46bf8bea17b400b800f0cde199411b8fc48d631a749fc41ef871e07ba16fc38505bd1a261d494628cab161ca1a46439b6a1a34463881308a918fe1e183c90dfa160426a462b88063ef2271c385068250a41b19416897702640df44a9a37a113c81742df853e0cec16f43b9853e0cec1cf831c86db1644418431191fa083451742e3878a441432a84012245092e6bf815da4ce16f2032c9ff022223ba031c06324823d64032815d1ce108be46e892b029e24220aec3c31e220f1479781cb039a17d42f6862b02ba146404284010cc63db20aec3c31e22072c0e68021001e04fc70684a912aa249c10388f280cb018c920835f06ce01940ae81b3076d05761af836d06820b7a032c06324820f0c78883c900ca383426a831080cb0f0c78883c51e5e072c1b38021001e06c40d381451b5639c428e84032a89018e1b7836100ce3d74031806502ba019c75383c31e2a0f2470784d5097505760338ea703663b9c15989d280cb0b8c0d982dc80c73d741e18f1500ce0d841b78021001e019425184a91c1e050c16e815d00c6149439c85ff0bea1c947c880671d4e0f147998a47144a1c4c27189e51c660c3c4c18ec504b24d3c6d6415d89b20d84033836f00ca128c010800f07863c542548e0f02860b743c48615078a3ccc39b85f5002e0f2403183ff14821b940ae850b1f2218fc125822f1076190c9488ec4845f0f0c78a80671d4e00e410b87370bf617b41dc926b254e222c6bd822f0d12112c3508f80849718fc173830f0e2e3b1445a881b0c85057639c85f50bfe0cec39340638946008400783c31e2a12a47078063027d01967ae8a1b07863c540338ea70c2a1ce42fa85ff0792135403282ab04960ffc28781570e4a20cc0ae8f90849727dc1e28f330786005c007809b2ad50196010800f027a274c0338ea7042e0f0c78a8615078a3ccc39c85fb0bea0ee401080170bfe0acc773806307fe143c0ab8725105e4aa47c886bd262218fc36a88390fda38cc0c1830f05ce3b14032824b0d621afc7c4406393ee0f1479983c306c255ac0318f468f57099c30c478980ce3a9c010800f05560ae40a18e0e8eb70f1c1e48f8d1f1e157a3a6d03b21a111b62fd85ed078e0f0c34d846c8e630e8ca1446dfa5aa16d2014c029148114164f785fb0bda0f1c1e489f90d321a3401385050abe1b7c4fd470f8aa61742357c5e30d5d1a062bd8737078e0f24340415f82be290236fc7751f011a060e686808da71dd452346b58d1a1a3c4cc46af8b8a0f141e186af086627da357c5c50926039c43c89b3132a253c0428e268d4f17144fb468787424e9a340c5a70abd18ae47088f68b8b17141e283c30caa18ac07791ca8c5703bc8da840123bd17161e183c50b8a19548d946078b52157a2edc5db146a1dd451d45db8ef21dec52645c587860f141ff85f50bda545c3318ffe897712a415c89c885eb17d42ff816b26b1057e2e589328053172c39f85fb0bda171401485790afa1a64490868d221500a62e5873f0bb6171488884bb0bea17b40108017001e17fc1e1850502be181c28c851f0a260dbc1b080290e021c9473789330b7e050c16e833b25221b4c4f28e3d05ea384a0afc5c50b96176c25d85cf0b46057a25dc4bb0bf617d448e857d0a0a27ec35a86a9221918462bc946e8b8b124c25d85cb0bb624742be850513f617ec2fa86110b8a1ad49554611892612ec2e585db123a15f428289fb0bf617d435a86a91cc5176e0e589328b9718442ed84bb897618ac2e584c91cad18ae1e28e4f0802195472d45cb8c560f1c1e485c5220e170c2e4855e8b8b0f1c1e485c50b96157a315c4c92235176e2ed83c3078a43bc308865521ea10147da80ef21e117760d8813c8bb7184432a85db0802100c7de80ef2211176e30883c50caa43fc72783c31c9a1cfc2f683c70bfe176c3718701096e16349318a2e8bb728bc2de887f0f96176c31586831436281c05685dc8ce30444830465587fe19162fa85ed0cc518ee2038fee8bbb0f1c1e183c90afe135423a81090cfe17749614633aa3e35fa317c21b043a1e3a308c611145e18bc264c4c91ca2394c30391108c5f27dc24991068c270a7c19d87ea82bf17d42f683c30cca057a308c5752426184450389f7078621fc3e5921b0d0652e4056867f091e11c2308c6110c26)))) (q (q (ReplayFast.packedGroup 6 0xdfca9181dd015a042426a815f091e260c4fb874b05c5057e0328d7f10b6274c47741438712018c06e802911e61dfc936874312b625e2063c029242628ba032c95502bd008600b8932801f005c499800f00c600a443789f6801f00a451780dd001e23cc247895b0042172c4d483890efe49b42a18742804300a451788f9140d003e014806301ba003c2478065004221bc4f840658052018c43788ea804300a45178017116a0374007859100c6123c2db887f0f9621bc48e8995003b0dfc96e400f805228bc2c88017001e007406385fb0bda1a7445a80630b6e21fc3e5822f02861aa4010800f027e23cc1e1901b21ee419422780651241050e47986a92249043619d9360802f0374a228029145e25542e181cb00c6037408685fb0bea17b40108017001e007493080ef01da08dc332827304a255340a1859112e63f141d582c68b8b0e743d045c381ba160c85d45059de609641339190878f360c1ba430186fe0bd61cd882880c703740148a2f078e0f0c07780ed00c61dcc1da82f50efe1afc4b6898d12e2164c6d1867f0d2249744bd42f580c60ed43b980170042003c00e825101ba03bc2f68237005228bc2fd85f50d360bd42e18fc52a7e199c24786b485eb018c1da83af07661dcc00e85fb04e60374077810d005228bc17a86bf12da25c44a08987121a09b40e283990e660e0419a81cb117e0c041ba4063802e0084007801d04a2037407680ef0bda08dc0868029145e23cc28283a305ea137c83c85430aa6018c92f88e11219141600b8021001e007412880dd01de17b411b810d005228bc2fa85050cca018c4b6898d12e2170c2c98da3071219fc348875712f5018e01085ff1f8a05c419f83410552018a2e1c96d130e26344b8868f0b26368a282c029145e12a63bc8a46878b0e8c92c413da6aa0cd206ec13d01ba14142fa85ed078a0f0c0748665086d03764fb80dd0c8a229a06ec13d0a0a037493085c50bea17b4007866726ee12a2282c3c7078611bc47b8470895323740148a2f11e60f1445d893f0cbe47a48e6847f208d11b610692dc827b11b42fa85ed0cd217ec2f6869d027a11b48f383c5239e0f0c8dc84010bda008400b800f003a094411b8dff12ed04f62e1846d0cfe1ad4282800f0bda08dc00184a90b921b1c09e45c9875e00a45178017001e171445388dd01364ddc071871703fa197c49f45c388da1912254c46d0952229c282c9950d2227ba254c3c3236e12a400185c91332113c2e144a98bda003c11b446d8bda003c2368237000511b62f185fb0bda1a74479846d095204f428291ef0d8a479a282c4a908da17ec2f6869d027a178c36388f30d8647a2254c46d078a0f0c2f1843711e61dfc254850523d2172435489ac8b9309e42e1c0e92051141625483c50786178c21b85fb0bda1a744798505076a1cb4132896d04f203a481645058d8212a6236877f0bf617b434e8a0c88db00a4517846d0ee62904503836d134904f600783c3003a4fe48f980c7095204f4817446d8bf617b434e846d145d13263488da288db1ad44aa91f2845f24ec5088d7f1359057e49988fd041a057a0eccffd04b2462a086c1d90a921cdc2fd85ed0d3651bc08641d981ce1cdc39c80290bb61e1447983c51bc23ccc23f8f88827b09e44cc410d8bf61cdc2f686a10d6a3cfa014c5fb0bda1abc01487830b92170c2e6869b0c221ad40138f3f248100a6014857b11e61abc22d86d31365018e1d583b1118500a62fa85ed0cca23cc22d810d0b4604f44f280290d0217d42ff872500c627fc8f586c523e904f609e86af00c600a407583890d0217d400b800f285a0e7c1db833b29d6146404288890136229a09ec6af021a168c4798063005203ac340845b0bea17b40108017001e04f40ec942d067605fc11c94eb0cde1464444809b11ba25dc475894f13e6552c0a7909683b317d42ff872513ca443a09ec10d0b4623cc01483890d02116c2fa85ff076e0e7c39789e5002e007406d88f3078a440c896847f208504362e9806380522fbc33f86810e6e1abc47985c124824d1403184c91cc21b1472c40638d5e124c9a2808501de0f141e180e103b20432014c5f511e6116c36986af0052170403185ed0bfe1c0428c8889144a0f1400b800f07861244282809b06e249040ec8f6c805323cc22d86d3144a04f450d85fb0bda008400b800f003a174c2d185a7005205fc2368699018e1ad481b908b217a07541174a2591e6116c35785ed0bfe146c38086d300c61704479845b0bea17fc35785150e4a17ec2f68021002e003c00e869b0c221ad400089e5073e137419f835b04a20c7a09eca1b11e6116c35785fb0bea17b4010800f0bfe1a6c09e85150a361c94aa9836706d20e7c92089e50b82000430886b4827b17ec2f6869b14362894479845b0d5e17d4010800f0bfe04fc09e850d0e4a08dca8e833b13ca000435a84910c211b4e3698a40944b1abc2f685ff2ac9286e3dc88f308b617ec2f692610d3a2fbc35a80ed141b291c47986a923dd27fe00b801d01b623cc1e2920f23ba11fc82949e593ca291c3898a2493f749249fb49f98ada1264089937c8eb70e94100406380c61d6a4e9c20d02bb05746c549c98702270ea74905088db15e423648f78bf617b447b869c936717ec2f6869b0af2171c35a91f2921b24fc48646b58d6a26a43488a0c9307) (ReplayFast.packedGroup 6 0x17fc353803d00e2071c116865d048a5584122836906de0c74ab882b11e8a3acc1b4836f063a1cbc39b95691d9e387c030819326022af432082ab0a361a8a158ceb3048a0da41b7831d2ae21cbc158868100da0accab495671dc90ace033836f06c20b741b4831d17ee4f2c15a42b180ce0dbc1b082dd06d20c74ab882b1056655a45fb82b5098a1d3c2f081408567019c1b7836105ba3b9471882b305d6064c55542b186de0da418e9571056206dc26282b88567019c7728ea505663e2a15cc06706de0d8416e873717fe30ac6038c1b2ad21ba47c542b180ce0dbc1b082dd03620ad45ff4255898a4ae2122c36f048a196c307938b00823acc2a883690aae4ddc18e82550a160ac40d888288563091432d860f2716149c262882884ab1cec39b87390f0a1c9c39485e70ede4c7a116c03d011a197472941c78bfe1a9c42d80718a024a2c03888ad01c60dca038c5ff00e2140404686a7007a4a2c0e3806706de0d8416d82b519021ce466982b12b1201d412a88770d6608b2158c06706de0d8416d855106d206dcaa28e13155a35e40c68de684ab019c12a8ecb1d0e3cac7968df30562185a12ac64500ce490c44992a704aa35f46c287511ae1095635993751c123b820e3c06706de0d8416d928b0cb61cec2a883690e6e197438186690c0a179c0e391331d0a55120e3c0670ab615442a485571ca609547678d911e323bd46fb8059083901c6280808d0bfe00f403383610aa20da439b836f0d6a071c16e865d098e541415c80710dba394a15cc5512522394c042922d28d6149a0e3c03d0a021a9c94585df0bfe1a9c01e85010d5e1cdc41a928b0c8a019c2ad85510a92155c35f81c704ab39fc741888d109a35f20e3c55106d21afc042806f04aa191430c86e7057218d43788d851dc63b941338617112622449ba81c71dc11bc632282b3109a369230ccaad0c323b2c6c287ab1d8d1866132819d1b1a18646c446bf8cb6019c8998e4f1c72392438a86188d5f4a2c2a88369098a177c95c80fd2a8a384c7208d79032a2b122efc0670aa20da40c481a72a8a393c71c85df1af1140604685ff0d4e00f4945865b0a021974122450186d20dbc03584231d1203bc307447b9862034c5c743738aa20da436e86f11c9d09e624c81ed8ada4df20abc04107c900f60ab85ff00ce1cec1b0873706de1abc13c87391a4a0dcc0f686a70bfe019c39d83610aa20da41b7855705ba333c15a928b10aa140468d803d064211ea01ec7391a4a01d401e88770d5208b223dccf10e260cac77244239f920c8412640558056015404443d38d3222fa1b9c279181d055e13c81ed0d4e17fc77e928b00ce3a4c76982650c1a1cec39b8f1f0c32490c1558717112649ac95381571af611ec25187090c461a447a7427983da1a9c13c86a703da4a2c32d8f1f2ada108c36093751ea10ac6956875084f34a2caae41ed8d4e17fc046872f0e7a21bc79b8eb71da60f4c6ca80670ab60dcc1b085510a920dbc2ab84071d263d5477e8629115207b49c482db1bfa3d3c3d782b104f22f821e9cd9500ce0dbc1b086e305ba1cbc2028e931e3e00ac38b93730d7e1f941e986bd218a3892437c6a70bfe216e607872f80ce216c3978e7e90b7019c132825f1cf51cf604680ef0e7920a67a18ecf1c3e225c6fb473d8aa2152439b87390b9e1e12397c26504b63aaa38bced305663d5238ace410566399a373cf2b05663b2a35fc36f06d20c7c7698eb70d7e3d5a369c6d30d1e1a3462246d399b61a4462746bf84ae5232353c66b0d4d0ae676382b31e150ad603382b91cfe3a8c15a8de88573382c15982b91bd91ad603593ca8d4f02343538f3a8d5f22a431482db0e051a9e32e8f4a8d43172c54c8b208d3348547684681a9763642334c73b0e6e18a4abe464580ce18343048ea28bff0ed4046422d80ce3a841338da0838f00e4953822d24d6055c10b83bb0e6e1ce42ff86e7038e349a31fc6ad0d5232e2308c6ad193d023604686108bff00e493592a702ae1ba4116408d811a3ccc2ff8dad080a019c753863f0c1a490c202805900ce3a9c015938c8c7f019c75382670c7d02367ae8645011a3dbc324932c811b3d1c32295771f12023439e87370d82453c7c0408d88c60232322cf5d0c8a3d1c33487151c6519a62a88369029235a2322cf150c8a3dbc203863e8c8b3d749a28f468c7f17fc6d646118cd63dba2ffc0ef1e8d076e08881da8bf70e8c9df427f845209fa2fac00f017645a22f6c00f017e21ea2f1c5e321223ecc0c6905c8bc7415c7cc818b1f45176e005936a8b97172c576820d14d1172e104820b14a5172646b88270b79170e76892170ea512a642e884888f3166439a84990ac616d443e921510c61d7c3ae84e506a211e21e4c59307871b7c6cd4311905a1492171c5490aa2174a128cecd25b508be2d6802082bf15a40a1c77900c904361cf810c81bb0cec95d40c78b26366a032c39b2a91018e86e912d0516410a014c33b1a3100863bf8742802f1ddc9fb400f802e24cc007806300520c42007c01700c603740148a2f001e01941c4858100421dcc254926d0286256c3534021801e00a45178063002e00840328569018e21f443f92150f96057c4718d8b131e20b431f877f021226b40ee83452769057e0148a2f004215a400780dd00c6005c03280c710fe1f2c2c083c30792)) (q (ReplayFast.packedGroup 6 0x3f0c02b93b105a71e8c08cd2a70232443a028cd65219a094c88c8051226218a426193d9013f107c8874051881e448412d860d20ce4abc0eb4035a0ce00d488c8041084e4e2c07181b51d12026c07489752262410c84e8051203a075c04f82d284a735948668063048f26b47e1406387fe103c890825b047a446402b84052206443c1298007008e521480e81190fca1af412380e700c5046688c906703ae00c48988119000112d6076901c84a7094c000840f224244647358e6f0866193c35c93650bd213d425a40378c6e18c486e8037225926ce94590dc935b03bc887483f89864b02210d28b2205103e4d690430c3e443c210883f081e44b423f9102935b039c88748ad83ae44c2216c42d221d196e45684338d8244b220bc65b082e03bc2194417882e443a4d4c0e920392696349947c933f12349864999871e5462334c1ff03fa150c33444b587c64f64230845d096a157a4cac55f09de170429149918016001c0c1498f807e1e4a4c6cd8b24ce261a388c26925dd07861cd81e080c301843884987841a1ec242dc51110b5076e2b781da86af0cb41ab40c78ef2031a185c50d061503761cf80dc866f0e3419b46f98b0a1be24c1c5a12a5926060338e9892f3019c75043358ef60cd22ebc06f0bad1f6e1c987da851b0e4c14643cf87120f3a4afc379240524f61bd92368e23097c38845018716140248ac39329ed24361c08e9c92170e6c91342c580ce0b1238bc5a90e2e13da479c7791859229e2d4887b87120e8c3a8c77f0ea200823bec56718550c8e45983228e2b4e8c38a906a8d6f04e4a7246b18dce21f2111c223044a1ce41d1837488fb124c28f85d4812f1ac41d785f70d6217bc3be86650efe1e0c47983890e6e17f41108223044a087c43d837502e20ed407186b7012e39647b18dd71d720a2c23e477d8d621dfc1c487370bfa17dc11182250efa229c1ba86b712de26243558e60914f0ebc358477d8d621e0c1d788f310f62452358c8f307120d7c39b85fd0bde088c11286b10efa0dd42a585531ce252f4a15869d127a242c0b6890c8efb26042fe85f707461adc1cf835f04421df44df89eb047e1ab48cd477d87460e7c2fe85f70d6e278411089b90d5613fe11f919a86bf0d7c3b98737044608943bc8a4307120e8c1ba94bd13010d7e515835f11e6257a1afc7730e6e17f42f7801b0af60d7c4c185a50efa35ac0b684ff114e112427889790d3a0ff24c1c35f0ee617f42f789830b4605b434e8bee86bf15ec3b985fd0bde154c1af816d0d3a49b24c1c737148628841c486a9248a26e41cf80d3283a2782358c5fd0bde1ac24bdce3b1b8e0a2c7304979803e18042e884b7208923ce0e6873711e525de06986ad20910c3613686ad061a20aa387c54b0e1d25ce07785d4895f126425749718d5a27d24b6c0e70ba9256e110821f11b92556959913491ff23fc4c8494f8a261752124c2490aee476a336c2990cd925062ca92f2927f052427348e18b261d8245ac8b511c227120f7c58903dd24ee3ba8d9a926b1acc069941c91b309b446c4933841252ba491c903134e1a344cb4921934e1dec4cf491d89261c1248ac90b127a2436104897e92071a3c3488a0891ff1a3c4f348fd947a273c3748a1691ef28c4347899e91e70e841c4924491df06647ca4185830a3f840cc8f9c830b06140cb907091d723ac0c8819720b523ae7ce818b1f4d238e47f877512052386087892289ff17f42fb86b909fd2376aa58faf21ae096486348cb8f96486ca5a92372185230e49a868f121d22d608881131229229e2fe801b0b822e0a446c1c50b3e11049c04889891a175243dc1cb0e6e0e3c92242fb85320bea437c2b52595216e37e921e90ab21547d290a90336416242ac8551f3606548374855831e06347ef484d8742169c037933510f2073439b838917de1e0c1db81fb078d1eae00880070f5520d6399856d0f6514ee229853b095920a62d3816c89130fbc24447d58dce1f223d7c14f05091eae2d3821101b207fa3aac6651f891d460a384f68e930f348dc471581ae003a2ecc3870afa176438a85be8e7b488403782b28e5f163c30747178e3e1c6c0e34715a66a028443c42af855e1d22384c5a50f020e8c27b46f7879a114237ad3d503e91bc63e5921b258648f43a246e7a4321d4a36ed2290ea51afe2be9014895f15bc25746af89261752257c115095d1a9e2d286ba8d03154c92240a18142010c0074671a44219a61ac93408cbb35940e08470828f19349368673028d01560c680548c8b01cc94d461988e208ec0014617873a1dd49da460f8ac616e2002d2c3000a1a0a302c20d0ce1180e24c858f09cd0c2e2d1830a82db15e424885d282c7058c0b685f48bff16543ea85b68bbf1cac7e6872485b3011c23583eb0c520fa2007c00f05b1155e0078ad68a17003c8c64501801e46fa20ec00f1d690fe60078e2a87e3003ca834373801e1bd21b4c00f1a010bae0078e768573003c9584211801e084215ac00f1b810ace00788ca8563003ca394131801e04c2122c00f0ded04de0078136845b003c3aa4147801e051a0e3c00f0c05008e0078022834f18dc02b860d04c600ac0d38a83038e0224196929707f1071e3069392834f18dc3068263264d02de94a85f108910236016840307e100be01780f5016d01c60d384fb081a1314293403d811a) (q (ReplayFast.packedGroup 6 0x248c23880e300c6005400685430af215fc9ec8429035e4c740d1403b8bde17f434d854b0075018e2fe85f70d7217bc1da83b3075e025c03c869b043205c407780e900c600ec92240638bde17f434d82210ab602240314219930a25ac4b7868f0d5a009c7b9924482e317bc2fb8221043e1d5201dc55d007602262398922803f1a3c2b39320803709b49b1401586be17dc2f7866500361dcc2fe8221002a180410f80890432007c1d883ab044603bc07384930922256c0b88879252a142c04283712489088e03c82e30d02174a00fc01b043202242fb85ef0cca1dcc110821f1f8a03bc07485d50f72088c112801f0bde180438185fd0d36022400680150136238c2138519116a4d2447e8923210d08962f78601003602243b98219043e17dc33282211f8a03bc2ea82230e06038c07485fd0d36530c00680990a36531c9ec88fd08e2248c8ec904d08fe481a00fc00d003e1772111c5ef044a087c1c28e5d05b6131c8f8401b86be006a0ebc3670aa6137a00dc7730bfa17dc00a821f00361ae422d8743013a24842a980db04460e141d8825303ae03bc0018229129225dc4d741d78bde17f434d8221043e075c3a64253930a1dec4bf42478412242210cc9850eea2622044c089146e1dd451841d7834654fa0d7c221043e433c0d3d12304b6437a0d1c8f70346269c4a1868d0412265c930890e834723dc481868f12c6082493088c28233088410f919722f20964807410184ae464207ed1a7230a096c8a640cd87024fdc3499304817b1414779914304c245c204fc68f264102263bd8779149101e62a4854b248901c62b3806ba6aa35ba031c9811d7e095c76d40618d1e25aa02cc68f2415015e4bc8ee104ae3b02028cd650092134a01ac58507d100c6289935c805b00d4890803121f200b42038246805b443c01890f900ae00d4890860b00c2440c31a9257135a3f0c030910300b2015c01890f9005a018c0448189006a448431a80510872182c7348e6d29be0a242b5866111221104988949d09b212642cb87c30f3213a40a4814f02a2457c2e08b890eb6301a031c035224201848818635006243e402b902080c30144209911880af0184000805700c63f0a02bc06b21ba00d48908e6b1cde09a413390eb00ae4332031c051006a4484018806280d700d4890826104b63f0c0e090cc80c3014401880352242018486e82611f86018e216841680c300d48908061219a099c32d8fc280c300d4890806110ee10ca030c035224239ac7378011000e01ac7e1826921d61eb411b85e70bd2093c139830880a326b47e180511cde39ac01a912104d243ac13090dd04ce433402b80010d8e0ed489a40578c4e226411a8009000e0b3c33785f104e60c24126405180ae443c25a803121f226b47e1802d112a4de402891032742410c1728657019a4372028c03121f226b47e180352242553c88c889324d6537c251805080af00c487c80352242182c9218661220600d489086371365015616a834c80a318d402c8891112a4c449bc949d0c7a13640c48526808f17e434e403787ea098c3f34035a21e4d1488c4031806a00c48909233223100c60288035009622a48988609006e011c01880551f860184866802b26e64a9c449805727ae0004360912d00c6490c881807903c5018e202911922060eb4887405780ae00d2030c0352582015e262911880ab446401886b5006900c601a88a92262011c30490dd2232131496090cd006201840d3909d1f86068c02a4031806a446426292c1219a43740238037115244c40188fc3080a00ac881937300e21f9484e86bd218900c686e80352232131496090cd00964f5c0008047006e06c402a909d218a1fbc95380311351015602593d90bde03f403480570045011e01a90eb00aa011c866405580aa43aa02bc04b0e9e02f497e4055935a3f0c02a90dd00ae10142104057806e303a02ac03500aa06cc88c4055a232018c4d68fc3006a012c7358e6f098a1d3c9ec85e700aa1014881910f266e0fea02ac035009613149eb80010e9e26b47e180570c6e00dc7358e6f1502443c02a846508ba1184080901d132a00c488187e5085603f484e4063806a012c0099119098a09543a7813f05a2178202ac04b098a09543a7813f05a211942309340806f00d401b90eb008e4334133825b1f8606bc86e40478c5a376201bc035009609a4132825f1f86433486e898f0c5a4b040998238806b00dc8818051008e00d4875840f2242419c388824680a3027c88c4047a232103c890860d0c12433441f9130806f00d48759119081e4484833840d006e433445992c121ba130c89888972ac2427201bc247006e00d4875840f2242011c86e8063034d011e88c840d251500de2078037224100d62079121006a00de31a8037220500d601a8d65219900d688c809f006a437488c80511f86015443b912d081e44841338047203a052c7024055881e44841339067223201e403a9103213a101402a910f0f46107c953939d115901460208427036a1e4a023c03521ba4464833804722624e2c7e1805105a601549d0909d1ebe1f02028c40f2242419c02881190f79011e01a90dd081e448483381d70fca4f04023824700a30ffc202910327ea4f9c43993292139011e83381d7254e224c2079273224100d60288047203a08646b290cd081e448412d8253006a) (ReplayFast.packedGroup 6 0x116c0b886a5147e281449881c307760f041de83bf0e661a34228884524ea1eec242859f019241ac4b044c58b4618d426246578af61e0c2e8463d8d1a4722262c4b10c7a070c26287730eea17442bd89368963158425885d0898b0d44262463d8d52167439a83bd077e0ebc31bc851090112c63c184b1126e15cc50546358b464f8a318c59d0f7513ae1e083bd09d5122e434848a899f04c401183e1099d18b6281865305c9180639a83c1077e180230bc3bb078235bc37493228c1b167c3dd460b875e4d4a2dfc1cb0b7e4d04904924e8bbb50f451f450b8eb20b9c28545cf87aa3f8c31483fc8a9b4b5c25644c5877a0efc2ce84c52769142e39487130059141614f833d1b1d0926124850b092621e40649335029215342ee83bf0b9e253c3b98505137a1acc304c39b254514162ee850b0a9a4cd40a482490b9e16742ee83830926253c3b9850b0b4e144c280854d0e0a17b4124873503a6070c1e083bf0f76141445f8db48c033b442ce87b48bdb15d42b78a1c8b9f1cd40e183c1077a28fc51185750b3a13ae1d7886509cd0926249850b266a05242ee83c1077a09242f68a450f021c242ea894f0e1a147c51185f70b9e13aa2f6c5dd092609242ba87330a16169c38293350292070c1e083bd143e1e04384894f0e1a284c27585970bd90926285854d0bba092452545fd918e204c22c45f78aea0eec1e084ad0beb044447d42498e121c343c081710b4a09241dd83c1077a259499a932f0e0a17540a48561143a144c28f8a27120213ac08888650bdf1b6c25645ed875e21922eec24912c2176612289308b9f218c42c454d8f060e242bd83a1266a169c1db85d1035a144c426450b84922582216c0ad24bd0926124842d1ad6142c52245418b420e7420887a08a1710b4357877309a716841de83bf27c2131635492ec8493124c124842d0ba912d62cd81c507820efc41a84c489670f041de871309d912360e283c1077e15043ef81f48493092451f44118fb21e6421442498b3e1e0452284b50f02104421687330ee6071425993e1049223442468a04882324c43998773085a07141e083bf040e15d41c187bb0f661f2445f87d725861a0c6c3874525e61b8c08482070822524c4eb82df13d9104608483bb077a063445790ff08223eea262c865085112362b883ae849314042a7848d02720f646e88719049112d651f84b5091a10b4280858d0a9e15342858733038a0f041df9261098a1eec3d988bf11a210b428085a50a9e222424684d3297219fc6e884b289a7185c49c44c5889615d42b688db09a62494a1b8dd102661c6225ac50b0926167c2ec85cf0a861ccc0e283c1077e177425a8575070613122eed25f015a281439983bb07820efc2b887bb108a1a3422c44b58e6607141e083bf123e24e42b884b48b9f142c249859f0bb21ccc21681c507820efc2e787050ac215f43dd87b30a0a22fc4688db5070624e46cd89128bb310b42abc7810ba914164fe891f07061412285c42d0ee61aba282c73307820efc2b684c58f7622fc26245018af24a3227ac0990371134e48f93eb124913166da8a04896b0e743da93b489671dcc0e283c1077e28643c0859f148a20d446893e0896315d42b8891e88ff1a34a5c44618f021742216c51f11f6144c2168a2308c211fc2588171148912c62cd842910da1f7c0a786db0776524c10380eb0dc6103c08491fb126111fe28c8a1888c3144c28c842d1446166c2198a19038a0f041df88350ad615bc5059261126d10ce2cd842910da1f7c36d81c507760f041d7873306a628743d084ad040e04248fd8936885b144c2cf88650852288a215d20d0f8510a61e083bd029e139a210c6e301d5105e1c29332881f12c429784b287eb469c803825d23210bee6c38f7505f50ebe1df83c10f65084e1c18212875b1b3c925905086e715ec1f44371845a45140554369823a08b21afcce71a861ba46ab434d8b4e0844100431988c63f8a175c16928ce06dc06b80d9026100361d183890b0a003216ad011235a09748cc42d39b8a0e9c9df85da85a30b44690877b1a4d0b463bc87751a3d0b3ea1f842f27f1003600687508573003443d42b5801a229a159c00d0e2d0ac60068714814300340504289801a1eaa12ac00d10dd058e0068162828f00340a34253801a1cf2122c00d0bb108b600685ec845700342fa400f801a003a112c00d0aad088e0068500844300341b9421f801a0da210cc00d05d5084600682b883d3003410841d9801a0ad20e3c00d056506be00682b08263003409841a3801a091209bc00d026d05c6006822c823300340e34023801a008a05ec20b2a71025e18c84a08113079c0f4835900f3150c1004063873608aa030c5770a4d0166a27803b8076463c12c90028077099c12d8fda802b0e2c2f0400d8bfa17dc2f78221043e0054031800d0076025c05e869b0cce0464491848f03b2000a01dc0630bfa17dc35c80150bde25ac4b786ad012e1a6c02c8984801b018c2fe80150bde03bc04b869b23e600340308984801b17bc2fe80970d3603a407780630bee1ae400a82210c02248c00684730a9e1d0c2e9803b07560e7c1d088ff03461c9c4aa403b81de00340318097124603a42f785fd0d3611cc2a785d30ab600ec07180150442087c92292210762068c87690cf04ae437a006c5ef0bfa025c34d80e901de)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x16d2208c18b095910261248a4508122582207c40d0a4510261de83bf274a1144835437780fa28b217ec23f05f90d2643f85b686434e9492a943d014241aa124c07d07820efc0e2859b029e10a425a886510da1e6436d87df04920c840fa83530f86158c2b5892d24c2280a190c07d0776082c51c892d146650f43bf8109173e1b8c2074249896a053c0e2807d0a820ddc105856b125a28cca1f8a0280fb10442518349049201f41908455145224a4210840888ab0c8403e84110a1a24e42be87b9117a0e1c056810908661784507443387760f041df868088434f1c2934409864201f422a834914521afc4944321864201f41a48a29084210442b783bb078217bc204442188220d24088811511ea50c44e5440988120c841a4807d1452116c3528851077a0efc242859f019241ac4ab440986420d2403e8a2902e2289c22d86a5038610441e083bd077e20d431b432180fa10242cd843308420c840a78904864301f420484330b3610840ac89ed073e0524208856f0386115419f84dd285a0d6c52585d906411086208856f03860eec1e083bd09ce13ac43287330db6292c21084aa8867166c208856f0386128c1dd83c1077a05c4384870d09ca134c43287330db610cc48084ad286204544ea440980fa102420883bd077e21e499a84518192052424144098a1a259a03ec41107760f0439a84b30b3211440e1856f0ba2216403e837709a612b425581490e26042408a86e3266a253416f894a80fb12cc2cc8735082211442b781c3075e1f5c2e887c908aa09240f8839d09f201f404288e91b7652bc4ec940f138101f6228839d0966166439a84110ade070c1d787d709f2174442c884303a60eec1e083bd08120ddc26984ad00fa05240ac870d021204542f681b706822742228c93124c2182c259859908aa1044318863d08a2247c2be82450bea254425a88ec88a3182c259859908220eec1e084c5038a1144422884910c6217432d857d117a0424256465b87820ef4483893f266911461dd83bf0d1a1142262c4b30b321cd4262463d87760efc50589370f720914056896508a607142e888448c6312cc07586e317de19fc2cc841107760f041de83bf0956216442f88630ba2204c27381c508a2052499a89508c1b09b44fa460b896616641de83bf0c1a216493a860a8c1b10442b68561077628fc07586e3081e042445e893089671cd420883490c1a24a425986310ad615b4500943f144d18c61a4824512ae07143dc80ad07760f041df87bf1026114c0618a008c1b1cd420883bd077e070c2b7859d075e2144305c6a9090111561a48a230c1624c422a85990e6a1e0c20881c30ade0ebc4688a3f127626ea305c78103a615f412288bd0212291425984110c1615b439983bb07820efc4b081c50a99182e3c18a3e8bef030c3dc45f588220eec1e083bd117a0e1c08484dd095a216443185d109ca0714389894c8bdb104446d88e7022a043447245d98e661c3426945d187820efc39a85990f7510462088a450692288c286c7090e1a116c35283c1077a0efc2cb848110d21392269c3c1077a182a22ac781148910461a48a230a1a134c20884b31432156422a873512c223ec0e2814f09d615c431e44558f7209241dd8455147e1e0c5f789690296470222aca3f0ee615643dc80ad07762fbc4b4867f0baa50ec4b088fb140a10a491d84548a1b104449844d388221762259c3490b321684494824512ad1046259841106920ef41df8a230cb6258426986a90eea120451f879b285a235445289e2896710441a493352656052450c8a2313c624bc2cc84b30ee61e6446987e28823070c39a8349144623ec2cc841112c24cd44268149147e15d427544118b320e7420884f9840e1e82246c491267d0dde39a859909d50d261a4850d14320d241bb933509fa1c2433085d10ae614541dd83c111f604442568859148a070c1e083bf0c610dde33083490a2a0ddc2fa86610ba215cc0e183490a2a14341e083bf11e2254c10384f9143e1cd42d087bb0f9235fc4cd43778cc217442b981c30692145428683c1077e17b44788953040e13e450f87350b420e743dd848d0f920534a9792c303ba27744e38a1d06ee0e7c19d8783076d13e61a4850d0a2a23c43308207077a1c243c0832509fa13e44ee814d212517b633085d10ae60d2428a83bb078212b442c88610fa623ec4b086610ba215cc0e183c10bd9174633081c30692145428685a307760f041df85d102da27f4476856f022212b442c85f712a24cd427e87090c62283a2fbc661069214342d185d102da27f42b783bb078214544768111095a21843e98859038617b61df820725ba0d2c30645d18692143450c8661069214343c185ed0f02070c28a83c1077e17dc2e88a4b10b218c639a86308bef070c1e083bf0e6617dc42c87bb0b3a2912330c6610cce24c2340c56b0953114c25484ac8ccf44a43dc80ad048a0d2428683c11432258452289a30ad61cd4348888c8cc324c431ed261140918d69308a0a8ba315bc1a4851507760f0425684ab02221b8c075890087fb0c64a6583fc898b0eec1e083bf0ae218f208cc445023112c64fe855911d90d262d18635096215f42e88657140a1ee40568781048a1dcc26283bf077615c422988130782190c1a4865b8b3e2582262c24512ca134c52544b1898a29142d186350962) (ReplayFast.packedGroup 6 0x165c1e083bd077e1dac04e870d0d4a122c276435987121dfc25042b1874e1c743b842058d5a0e649f741eb8b5606bc102417982b236ec97384ec825b191c0968664828f1d940a3412d8c3a186c4cc40c587520ac2044c1eb28920d6c1ac80bf01720222061c6550186161c062811d08110156136806280870154498817906ee04b451187770086159c1df83c10b261cd40e287bb10fa16d2021c56707760efc93080432a9a02b405f842a808749842b383bb077e10840568043085702e41128951128a1a4c2fe80168843497c2c18593085610844a9442b8b06150c0848777077e51ac1d0868700de032406b8219085627744da83970d664a8a215c451085626c434c8858825b0154511812d02f20ddc4988a3f0142258493080a1095628140e285890b261cd41dd83c1077e159422987bb0ee621149fc867f085a1162255c961041623ea24fc3bb0782158c256412d9262177402a8a2302f21cd41bb8593021224c4096897d143225840e2841288570eec1e0856d095905e602a893102f210ac51f8a450907162415a445387820efc0e28595243902862d5868707424954a1e80a1040110ae02a8a2282f3288c52283770ace1ccc0bc81c50b2a0ebc43f877b0b6905e61bb89610e7e1ccc1dd93a502f205d4835822d01ae11542058a190b225534084804b026a104c4e886a30dd23c22214c4fd220d0d561de83bf0b2212020d2c49f02ea048c45c40798b52003202ac93100aa156403c408986aa11540f481fc80f30154930842b00f24954a1e94750172047404481a50852114c4a94429a87a495408480ad07760f041de84ad10b2217c431881329fe10a497c8950885350f408e9255015a51d41dd832108ca10a438992f913b510a61dd92f9141d0696a1e811d021251d403e83bb07820ef450a8959095a0c8423288591472277c43185990e261392044c07d096628542b58a0280f301f403c85610a5a14cca809235090628ca03cc07d07760f041de8079021204a408e808912ca28cc50e845508ca12b483589e910b2292c431871329fd022603c811d025204241dd83c1077e1ccc04484ad10b2217c4318813034a02b4242895108522512242c0b908a711540f488ba834b04ac08e812900fa114c4ac89cd033e11440d287732a55114e08e8129077a180c0a48961033f1154334408980fa28544a9845508ca41ac4ee8089143e1c4c0cf4079aa9a02fc05c896103d201e2215c05524c210ac2298a3f095612cc1dd83c124aa50f416c810906d212b4242885888a7498402a84ab096610ac0c483bb077e28742589255287a0b640568369090a211422944858b3607141e083bd077e218c3dd848509cd12ce2b1856513f912161dd83bd090912ae215859b038a01f41dd83c1077a0efc5198a1514064954a1e82d90ad60da408484ad10b2218c3dd84e7090b391c77681f300e6373a215c59b038a0f041df8733085648d4095900d0ac202fc3dd84d309d622fc386814902b2043427189db1d2a264a215c73f0e66166c0e283c1077e120ca8087bb09d622fc0ac848508562742242c3870312271c258837d13ba13743b98db4890701f450a842b139910269a0835908aa07f43388167081207a222ac0d908a91196a33835308ab035c01144518ada185a215c73307760f041df856d0dd210aa209c3bb07820efc2b1854c80ab015447d4411877a0efc240884f0b6d0fa61a983a50b0607f491081730a9e08b41b8840a86a70364a2f42bf81b2071a0cfc58f07820ef4a7f84d30f320d44a2140559262067c02a424987760f041df8f131e1e48720d0c36b0155067e0a4814f12c20e840fe82010a86037c92f4089943a1ddc50f405586ee163c04483c1077a139c432886d0f8e0d4c49883e90ee625841d0952b065210445cf93f91db23dfca1e92550dc6015433f8109015a067c0d085b30492271c15f899a849350f45cf83bb12d2132c1249151131626ac11489d6882324c41a98961082229143bb8a3e88231dcc35b8a1887d302241bb893106a60ef41e0858f09ce1e64440841324c20ef41e0858f09ce1e6446983e913fa254492a943d017204dc19080d928be10421f4d255015a51d4a1e838f0b120ef41e0858f09ce21943fa84d900fa0eec1df856508b219fc1f4934b25923bec77b84ea88531a4c22c44138b1e16d42b285670c69104650787e313b50ae62c082b8881f16b40064353877a0f042c784e710da1f1c3ef81c5041607d41a984eb0ac2159c498820b03ea0e64a498a45041622f4084819f065234644de440b826e1e2a204c54f06e10fae1c383a104a50226044837685b30e3c2c482d903de012c23383eb0c4a2662124c5990e6a0eec77b90f3032213aa044c5630812166439a83bb0782092404485d109d6216420840898946136403e83bb077a02247788ef71dd2104c29140898946136403e83bd01123c5c2078f3481130ef4044841f08163c6a044c2490812128c26c807d077a148c78d84291bf21d3c23280888853062c2708e20849310242b18599094613642db887d0ba201f41dd83bd1caa392c2078e4280f30e8403c88bc8113158c2cc824901121de42da40898ac616641dd83c1077a21f443f88630db653fc27384ad09561c4c0a4810902261b8c044891b05be245a124c5990492241c210c56307760f0492a954d12ca04243bb84ad0f52)) (q (ReplayFast.packedGroup 6 0xdd23c8d36f0d521ab455446378e361aec2b28637221a1e36356875b0f1726dc66147778b22251a3adc6a9174d18de35d83ff074216ac8868687040251ac06b81af004a02547dc8637220e18e626c84fd09f600b487e8639264918dea0f83b50c6d1c6e2d4877f074613dc38d82b50a961d0c32682b907121cdc35a92b50bd219eca9d87070eab0dd41648d188ea3543488d474da2221cf607386868c1f0834307463d8eea53b212ac39b04a9007e3bd801e861f0c3c77c4185830a18f2285c5912a8d105e1cf8416869b0e941a6403789b2142a015c02b006d1c761ec899e8e330e0c4654717865e1f6a38ac20b0f5d1c46103883a8e0b03240314703871a068c25046fb8aca158c56446d994aa11fc55346718d5a12d220dc38d0df6106a1b2c1af0401093694c8d6e83df0e0442541a5849a3f120cfc5ab034a067c05f80b908aa06bc0ff419f8b56069409a819f035e11540f74135871604d40f342398d1a31fa0f7d22106ca05bc3384049a3a247a420091ba808b08e4024804503dd07aea0f81ea8a0f0e7c41c430f91664ffc18785068d8f15940a141eba6164b640f546bf8b224dba35ec77b15c90a9e1cf82a68d6f16bca3881490bfd1ad635d808328951a663bd8cc08d0349b420d858128d119b63bd8d448cd31dec61546678e460372303c7390c0d194e2d48eea83d74c2c78181ea8917194c36c406d80d201b49c743f58ace15a45bb4259800604060808fdf04b245fa080c2632a8103f607e810104be09948a1425b87ea122c7f482612309095e001825b04ca095c8c3425ba33e096c8bf4101820245c2330c1951f2d196e1d085ab039a080411280a903c9195688490e104be434a31ed0e31f7518ee2a1854f08e918de8708fb904ba434a0e7c1cf253918d62b38565159d183e30792670fd118c635892128c5b160442d46038c061daa315d36d25f9174637f85d08c4b14ac88346178ac62d922a0c54117b5180667786011a8d182e0b585ab0c5a4d6a301c4fd27491806a578b788bfb43f48848401080a43c40208fb88beb47b436091f2880f17d420384010c55101e88084071f6d17d687790f5080a3ed22f7c1cf27bd17b6020804b0371051602581448bcb13ec2ec428b851643522f0cff71ff61b047fc45df897a26622eec29f064d122e24583f48bb3516431d88ab236117461ef953c82df151c055416582de05922d9c16f0a0601b40dc45b18ac6159469445878a2e3b222a6d3bb285e17ea2a0cbc90dd22eba0b2c165004514fe3bd8bda8a672f743bb8bda8a470e6406982548a1b164403844f98ef21dec57444ed8dd22b4a275c32d0cd9139635994d71da1046e56c8d8b19c9011e166811b133217ac02344d38ef2354a07fc01901fe3dea268c6a9254503963e580e489971ab446044c58d5a4dba25ac6910d9912ce31494528963147c280442d885a3392255d317108110b63748d3e88431084216449f8a7e056a146c23f05220a34352870d0789122e1348fdc88a71d34229903888b32cbc5a6823f1619114e310918888a31a343478c60854f1cec15340439da22dba002c043000910ce021878c885b010c3f6442b80861792210c0430f21104e90c8bd10ea632d200fc381003d10461ec852909a10a8e15185de87830a641e0440986fa55421e0cf7505f10efe3bb8d50877b0ea439b81cd071208bc3bf8b2d014e4d1c3b543bb853e0d3a1d7d41f049a01d445d437781a6242a1aac10d23420372159cf7928d9095635992ea84a3167c356882e8493149488d41b38b4e0e841c48783109a094432b40cb8ace06ca017c05b01961f2c90d802e84430e64069945a83674a0c9fb402f80860e0c2ba92c303be36d4017405184663a34028417990ce251a03ec6530855010e1598961008628fc0d9807d274a08840bc8d190efe06b488d407d80fa28fc021c17900860ddc2b481c30e6616441aa407d844205e402183770ad2070c1e083bf036601f412a82b90b1a487203ec3770b2206cc3bf822102f2010c1bb8569038601f41e083bd077e48741248f5b1e62103429542b385660ebc3998a3e86ab08841aa43af8442010c1bb85690b2a070c1d742b385661dfc0d943af82f20d52159c3770b2a05e402185690442070c1598355875e4c520d9c1b314890ace11081791ce509562c0817907761dfc1ac8f1309863d6a110c04306ee0834104856903860f041df896111f625f4511858f036629149d2906b1376052406484090efe28fc35687330f4e0d520d9c17900860ddc2b481c30c0226ea0bcc22104aa05e4352804306ee15a40d94255874605e43b9837700860824106896111f616b494441b38b2210420bcc42d03661dcc2098221074608bc1e282b304aa1c341bb804312c2288c4f1820902f1104e110804306ee104c1068209085a1dcc010822f078a34642d488df067e515a209c42d0ee60ddc02182210042150ca158695140a23e44d14221948a1de41bb41b38bd2179c3b983770086070c1dd842d0712088450c8779148a10cca9d81a30c5227442108115041a16c42098def1a3206cc47d44338bd210b43b985e70712088450c80430c4e1a5c31189a3140a02cc21981090222045447d89d106820b820d9c1b31df510b61bb877b147d10ae94292d300e611a20bcc3770b1e0f041de817888430ddc02194af022a1f3442e849e8813) (q (ReplayFast.packedGroup 6 0x2bf2197c02504160cbc5ed46678f461ffca00432f849a0094105853f0cce15343468b890d3e2edc11f832f23060ed48cb46bf87264fc2333c7230ca6199c32986a5041614fc5d7837d109509361268acd004a083435f824d0f1a02845af478d804a083435f946b049a16bc5af819f0f0a0d0ca95475581a6018a35fc6bf049a2b3235fc24d0b7f0094145c20b17850936012824d05162aa4106820b166e2e9c050819f0b5651ac6628c8b07d6325c3bd84eb19650a2e145868701921de42c985650d521e3227cc39725c50a2e012824d051629ac1048a5509f249540568a8b0d221de49f0922328d913e6126828b14d61de45538a8b284a0cd2145c02504162e94126c28b0b7e1d54050868709f2032412a85ab07d62b540508ae9033e2adc356824d0d7d1d562df875514f6165454f87b584da0e6422087af8d5a377a3d6c6ad03dd1d562df84a70b7e031c35588d5113e12d42918a688b7f0a2c2df80a10eaa1d442df8687019215942c886ad0f1b4dbc3cd88830b691d563bc87548b7f00942df878c8f471594413882328191e361058bdc8b7f1de42df475da87a1cdc1c381cb073e105c0e794b08b7f009410580c70d56235444f84b517310a2e012828b0b7e1d7425386ad0b221a1c064936f24ea226c25a8a9e8ebb00942df828b094e1d5634380c904a916fe14585bf0ef20a2c2df87550a46293a3aac20914ee0a2e1068b79041a082c57e868701921de414547438ef22de238fc20d16651c6e11f822922851b761048a628d83082c57e46b584da08a40664673a7ee18e634980b3056516fe532820914f514ae53b820914c110a67688bdc861f164c36f875c851709545bc404b8416083457e4025804a329c025802505162a9429582b50b1216a43b98743074613dc192830f08522e92187c5650b2a0c3c2db452b8096009434c430f90fa21fc90c87cb25e61e3217dc7790ef63312145c04b004a02963bc8cc2804b012c3b980250a62158429685650ace02943ac85a90e860ad42df86a501521b745e240a5814a012c3b980250b6220b42b0838924da128431185650ad2129c5af869d015222f43398109098e495488b86b3178e0a2c66e4025814a00940258773064a14ac31c40258d8234ec052804b0ee600942d483a3056a13dc3a18589061e0bec2148afc85f70c3c012804b05f6029231cc3431a310bee3b989090a5616a41d184f70e1a0c9462b8a9b07260bea214c73d08524bea295c5a9074613dc38f82b50a961d0c1c487370d6a4ad433d87552a750c3e01285a90e36012a012c0a507121b0402587730b5e0c3c5ee83a10b5651ac39e83b704021a1c35d8d1102ea038c22a834303d6009441691071f72434c886852b047e0ffc31c430f83e21e8a145c5950ee6135c688839f076e037c187828a814b012c05287698ef634e2052c6c100961dcc3a887690a7e1d943bd80a50f27067ca72476980961b043a885a90e371dcc3a186a50e351d963bd8c7a8ea31dec6ae42fb9732313479082fa8e37165441746e1847e2fb2360c7790095196e1cd873529cd17ee2b38d38815316ac05445c98ad22d7a2dfc5690ac212fc15a8b62815302841f595008097012c65385bf009602a42e48687019214b429886ad090e1e6c44185bc8b9314b42b085310d5a1b745e382b52a1102a602585bf0c6217242fd85ab074234ec93c80a88bf716fc0258bc50e362f1a2e4c50b18c916fe0258ca70b17172476842539906361c59540a98ea213da052c90916ed012e0528387009616fc0548ba5074216ac34380d70402067c12981af02ea02fcaa692b901ce1a7c493404b8b7e02a434f80a50b160e842d5868701ae080407380df035e249c025954c8b1716f4441889f0f560f7635686cc814b02a434f85bf014a16bc32d81cd074216ac34380d70402039c06f81af2222249c3c283dd0b1617ec88346b78b22251c356887d0d6349d435f465b97b62bf43468591042517ee39c84fd03ca1da42fd4655998a4fdc62145bf864615942ca85bb10fe486c054858399824fdc61f43238b2a159435885ba814b196c2d780a90f0a16a401e8323070e029424a85be814b19ac1c383a30b52194c3b8869f0b06441c29581390149160e07693410b0614ac7e845bfa20e14ac2c185be814b072c29584f10b06049430393410dc20294312c79308910c8e2de887d24ea16bc0548785074616a419186b70d0e080406484fd1b8a1a9435f43238cd616bc05487850d821d941da802d064615343d7865521a6544487043238d4a16f443f921b0b521594333874d0f5a528c31281490645199e1d1833b0cce3d249b047af8b5e1252360c66b0b5e02a434f8495221a4424360910a851740fc14591168f5b16f4441889f096a2e3c57689d314d11eae346869117351e365948d7f18651d3636c8b3313a611fc64446b7892a441a32dc5af0c6f1254888462587321ada054c6370e3616bc24a87370c4a160424d80a90f1918463a98b0081531aec0e683a10b56157c3438201220e196c88680a909f6184422485fd0bd24ada312c5af0c4918de38d86370e991ea6554875314f51d363a6878c8c6f1c6c31b878c883f03b492a841f0d5a1aa459b88f91885107e88b89192036107c22790f68f1b15942c885bb10fa48543c687a3174a414466147a38aca050c1288bdc8c6f1cf431b47938cfa) (ReplayFast.packedGroup 6 0x76e0658865041614fa025c7770096032c3b98025049a2bf42b288670b1e16dc43e887f0f961b6c2758d7f03b60fc2433c8f91729093606585650b2a219c0a785b70bfe21fc1a283990f962ccc3b985651afe093496e882d18d5219e0128c6f11f22daa3bbc0cb10ca1dec3bb4865804a032c42c853f029e15942ff83990d31216e3bd8b7690b31dec6a848438196210c10587e69087009406584d317a615942db887d2432032c3f387a1073202923e2c10f0f890fa611f90a4838f0544389923e826f0d4c1f480d7038e102c09b835b017e08b410893b88fb708a43ecc23f21811e4e1148e96877f1dec1df4777841a082c57f43bf877e35523a6c58f0b71194606f925487e320b45c9417981061ae432880dc82370cec8b340cb8196046c0bc8025078e1d3434f85af0b5a0fac29283c7075201bc835873901ae1ddc10c954d017e0d2c1f882d301451dde2d683eb20d61ddc34880e723c11dde4328c7a8e9b00940bc83c7041a21621fcc5910b69046e08d80ca8493159434887db0b69046e1058179004a0e8c43382490096046c2c787d917310926012817910ce163c12482cf004a219c2c7820b07f2163c10587d887f315945cd8873171d0926105820d0aca16bc3508af106f22bbc575826d0d2208a493285b482371dfc7bf40cb823605e401280cb078e00942d7824902721d32124c179004a16b40e6838507461ce483593a500de035c124899107f23734169c0a70f8d092683580d70d3e4e942d681cd070a1ce414f833b1b7a08448c08dcd014e039ca4a82d30bd219f449392c724e1032e0bc811b004a092406583dd8b5e1dfc1ee432f870a06042ed829f0676525a065c0250b5e032c34f832f0f5604e42929114865f15942c785b910fe486c41f8582819715942c785b910fe486c065887b01521e4a065c0cb0aca1c541a2858f2aa231ea124c11b02f20cbc3bf882d004a16bc124432f8aca00945e8859510b616e208dc11b02f200942d7832f0b5a0c841f5874d8d3e149488a86910d6f1a3463d432f82f20b3c19782cf0aca163c2dc8883113e21fc90d85830aca20fc3388b98859f0e1c1d181cb0e721dfc9fc943d24aa346416792b524620f141ba830728410cbe012859110b6251a08dc11b02f21594012906b01920f1c197858f0e9a16e2197d06b01920cba1e3c5ad075201bc9d2906b039a1ce41c4822f1a32029c1e3432f8d6e1dda08dc02502360cbc2b28842865f15942c7832f0b71046e2c8811b128d21ee57693f715fd1d3643e887f24ea486c262874c90e74d54a5f486f8ed64eb404e486da54a37123e3d4571b891ade90d86b70f8d217e09d81270422115423447c7965e11fc65b434b84224e920edc1c309324b740ed81110695046e43f87cb02362daa32ac64d0545136e43e9215018d0f764168248869712b41a594b284731c4c9f44075821a037403a817e82f305e426d80250f8e163c2b285b510fe1fd411c9255015a31f4348946c847315942da8883113e21fc90d86550ce208e41ee47c78aca18fc6398591096b1f1c25a4841a47221f226dc5930aca120401285930aca16d443e92151081107e1a981250a4a446c3c29255287a1d7405c8273246208642ef417990be136c0bc820d16f105e65bc80250aca163c2dc887f243611fc0bc85af0d76330c63f86ad222e443420f852889b7217c2c78565090316d443e887f242a49d41a8c73508821aa492393b50902136c1a887b290bf00946a9802510be164c2b2814316d605e461d486784162f42432c36d18d6143462648618fc63b44594485f841a2daa42ec3d72129216e43f921b1aa24fdc637485996460db45bb484d873a1c52424c7e3176d210e5998b6b107e2bf2420ced1196920fe1cc871490771aa4447483590fe1f2c3f6482f8ad202f23f7caf51b0e2ea23f6cb5f1b0e33622dfcbc3017a33e2065c591019616fc5bb47e99afe2dda3bbc87f0eed1f9e3bc8bdc8fcb1de463e47518ef21d423edc88b10fd1f664188bda8fa70f349e847c399da4fdc62647c1936e33ba3d6cb8904522e62092c3871e9a0494116479382f22e6a2dfc17918f513ae6c38d7f171d0cbe43f87cb049b361c6bf8c4c81530e0caa84025865e2b34012824d0b5216fca358483033e1a1c3c98773019202a41f5832f09d632a467d8c670726164435688c10b6a1c7e413880a8db31ab400f44eb99b233e42758d288b7f0cbc566832f0b7d0096197802516be083456646b18d6229bc1048a5a8d6308341058af48c7316442208970865f09342d4832f039a51ac343878d0d6218e40cf83eb154a330434c836d0f8118e6358824d004a0cbc0e6946b0d0e1e3434c871f154e295436c863915151ac6126832f039a51ac343878d0d621e4c3b987ad0f7a2b923d6c24d065e0734a3586870f1a03243d687c318f51f1ea9985b48f87183468747ad849a0cbc0e6946b0d0e1e342d486b1033e1e4c3b983eb0f5a1f0662b8c4d09d631aa3c6c3a30b521ce41c4877f1a32008427b93fb014e0d0c983953a8d630cbc012946b0d0e03243c686bd0d622afc3068a9c8d631eb452986b108fd1ef63d68a9a8f1b08343c68b53164a18361c9859108821ab430646b18d5a1ac445f478d96461ab43bd81ee865f00941978aa504162e92197c32f14ee0cbc2ca87b515350cbe1268025041a082c19782b50b12)))) (q (q (ReplayFast.packedGroup 6 0x1e043268419014e0c6c041872b0bd20c4c20b80e3046a41e47e28a868b372b7c56685fb0b361ccc39f857115b22b9c54d8a7714c2045c22d80b3254222343528845093249d456986490aee2b14249932e8b3717242cd8a7a8bf744a42fd8ad10b372b7454f859b0f6a2aa225ec5a109791c562cb94468de31aac4e146b194d2293c05992a08cf3168413684bd8d661d5207fc737039650f426394b1097a03fa278c4df09ee106432680830e5613c433c46498b2e110444e43658b560d92304c59f0f6909363bf824c8bf709148948a7a8b9305c457245c587061bc22dfc38b1b4e048c116934089d71f546bf44d7816642fc6bf44518ff249f220fc5730d2202cc6bf8f7d25410ae615c8ade88370eac983834285732b3415c824508362a8c5378e271525106e53b825184a22a921f8cae715b200dc55e43498d522aa2196c3cd15a50c4621e864908690b4e1cd87e885730ae455242cd951e08fc53e42b99536242453042a394d621e4064859d0f2103d62208608800b03d4002428d86224252145c04b059a08be01281370ee6032c12983c7009616bc5af85691a5a2f0c0a7828b030208bc66c882d0a4a542c5e1422f845e33e2145c025009634b40658253078e2f0c5af8569051600a466c428b8e22329a0a8c33102a1094e0258769026d08be19681518f8a361a09bc15101961dfc1268151019600941e3811302a2032c3bf882d2a2604dc02580250b5e0604358822f04a60ae429290b684a702f45df422faa2633d45a48cf317661d34088871510fe0d14a53415182a2082c08981370196012c01283a3045e2f0c2d693a500de37d44c8841d04320d22117c25302a1060e169827282a3060c08981370196012c01285af027254042928d2d0e9a21fc90d822f02a242540c08df5132241ac062845502060d22117ccfb066a31420c1c113026e032c0258025074634b40c185ad20d64e9403780c901ae05244c8841d097e1d3443e87f1100621fc025813719f2044c1c280cb1a722d7c6538c190fd60ed41464183897e012c09b85be8227060c065822f064216b4089422f8306032c1678137004a012c3588d2d0b1e2f0c151828b045d0a8e663882f16790a2e0878b5e830704dc065802505160ea42d682a3274a01bc6fa89910306031408180cb004a0d261d481cd0e720e1caa6837504e645843e342a384a60fc2145c04b05160a8a15cc151029e2eca117c4d719f104de065822f057204d415c80cb045e00940258321026e34b469c84eb19b104d69d2835320d605cc116813508a90ae6025828b05720cec0658d1900962f0c11782b9069208bc02581392a0220fc6534349809600942d78d2f02721494228869f22290ae611780cb0096009415c820b177e2ea41678b85178a27e45de8f4d172202b415fc68f066a4c5c13f42b9819608bc16782a38096009469685fb0e9a21fc90d8bc3107e20ec69c422f845e094e10682be845f032c1a482530546068e39c838d1b7a1dfc117833b0ed619ec39081d90346106c3138e648547012c0128b5f0ad20a8a089c0cb009600942d7877f057214940a09085083e2cf40898b58883f043c0888cd484a70d2412980290195094e0258b5f0ad2012c0128d2d0e9a21fc3e587ef107e094a1a4c4bf00960094696874d10fe0fc45af82e706910fc625f802500960a8e1518d2c857f012c5af40cb81961dda0edc593072e1c4c11c852f0f0d032e0ed804b004a17140658d2d07e20b341d083890b26012c3bc841f11a61e642e4852f0ac60afc274871319f10afe0a4815103fa0afc67945c98096107c46b88270b2616d220fc7e319f10fc6012804b01960fc469640cb8b8a076c02580cb0bbe0b32065c779019617140ed80250b5e107c02585c90e9a21f443f92150f96031c3f6833b053e21345958c37003a3282426c58110871bf4a4d45df8b12495409b835301721d7491880a30446177a2e2c0cb00960a2c025884311ae1f742e28bc29087031c65341db83b6012c3bc80251086219c439884d19f60d5c389847919b604e4695484d8ace164c42687e3027a3142439cd2f19ea0e5c63093b524920cd2433c20d0ef2164c25f8b5b16921b7c3f148439086076c02587790b260b3443381372a020f0c654486780961de42b38593109a031c61b886587021a3c915484d8ace1b7a421c1db0416012c5e28b91066a22fc90a80c71741076e012804b1086159c6979501097e076c3bc813919b60d5c09b8cfa9087012c0128d2d0ef21d3443e92151086031c65448438ef21d3443f921b10fa4854063883b866a30da0edc04b0ef200940ed85672a1234bc0a7883a83b71de40ed483580962f0a3f4c6ab2815076e02581db019508e63f1815104711dde0258d3a89d727e469443f1806e33e21a4c3851a72184c67c42cd841a2d7a151c8350e99076e4268bc281970094696804b80960734065877307420a8c39b838903b654ac9fc8b9f287a495431180df0d3a07f433b8375060a0b320edc2a3009600941e380cb03b608343a141db804a032c2b284d30fca1d0c2c781da8547012c065802506921dcc3a883870742073404e876b20d6539432680a705450d260658349041a216a1a4c0cb0aca00943bd83490b1e16dc43f87cb0fd21d921a4cc7116da242465b41db9afe1f2c1a4404b9086012c0ed80cb0ee609361d18f7f059d) (ReplayFast.packedGroup 6 0x5141da94d3005a0cfc21a86bb1fb23094673826d06f208a474d8e9f25fe342221ac389028a0ed4a6983ab005a0cfc12683bd29b2114421a8cc9175a17241c9865519ae01e467144359e7a1ab4114837904da41cc5da839904da1e7c0698757086a2302228cb87180a0e5432a8609183e01e460b443588a220120a2ccbb1a3202840a28c751fb21aec6738d09184a37541958edc828b31d468c8fd9005a0e2426e8773014232ec136826f024716743aa8bd4808f026402340a19a323562023c51d037d00b6023802d028a048c0508585074207341c48737086a0ed4164d42b09421a54164837503f609cc3438df5117510d67ec83a107120edc3b98d59184a31d465d8d090d7e489476840a18246028401681451fb230945b88c751976342469986bf0fee0e3a091c02d028a3f6435d804707420e2439b829f1b7a51ac19d884d0a4a0edc30a877303f2048c2c28e230f7a123c239412398ea35643388cba814300b40a28fd90d76011c2c4943f014204e4a1e92550bbe16fc09182d90a4a036445d80771ea6185407684348c2b072433591f881ff03fc542402d805a558c02386ef24aa03b4328824d0f661aec7ec86151ee2468a3e1c7c3033a064c7d647c39fce064485647bda4c20cec14f839f01824f24a4b813f0772004c21147b3808e00b419d829f109a558c92a86510eba03b48b08bd512ee32ea30acb8712ee2fc22fdc33b053e5454332881f0c8e0372023c04718e9119e1ca8654808f011c9308585071200b4a048467028a1aec56f8ce71fb216141c48379197630945b8826d066208a4087914b076a500c3ab4467a4c2558a07fcb87040e2c3a023cc750bf61ef435d8adf0f8a011c07f8c851662324c6528bf1021e02cc3e140ff9fb21eca023c5fb0f7a3f641d081cd07121cdc050943d24aa011402383752462028c1a189990bd217c423380ff0cca093c07680e9087a3f146068c29182e301430a8c1e8f8b3f642ef8cbb0f670e243d986710ee6534c6738c251a662dc411480b30ee2408a338c59d1b36235444f86711a651ece5ba87b31a6d1ef65ea87bd18e91f0e34887fa8f7b32ec3048d328f6b196c468479f9926182467b45fb95be00b412681450d4217ec3cf8ba317821ece348878d871e15cc05987ff10464a822fdc207166217ec5ae441f8f0e000a1c7c37f27f907ae1bf86910166131493b94008347126c303402d805a31d20a2c1cd078e41aca35878c805b0e3c0a283a1034625f41de8341077600b20d1c145071e0e840d1841f005a07ac35d8d091fb2436c7488cba8de732fc686823f1851107e1c7814507420e3439b8dbd28d60a7c19d85df06a60edc42681f90a4a107c2c28e2315be11d40b992f688eb08ac239847501de4cc40c241a3839a0f1c0d1878d20d505161c786f312fa0e841de802d28ce05a4916833f0ca2039c07180df036e150c2a782eb083e0d3c23782a502890ef61de906a8de71bcc2c2838f081e1aec67383892812356435494db21951bce1c786f3083e0c84050802d805a3562379c38f0bbe107a0bbc17702e608aa016c7290de600b21c7cc75071e2f5220fcd33083e2dc23cfc2cf15f51e461148b868f0f08ec9cf84748daf026424780f085631064158469788e211cc1f084470045195606986ad29f2504446046498d2a1a5c0ec438f9c4e32ea0a3c14709ed01161c78589280e011230ac8a510a61922305c60b28c90c9e33783268b1b46ac08a94a485f3205c17c4421868a06da1a3c3a5069d09c60e6906b07521dac04e8dcd0ca909be91694670b1a1c12120c571284d07e63a5937a81f348b4a33858d01925182019c6ad08821a342b88733038a167c1cc936f13ea214442b834704de09c43fa921b0f661f7c3cf92a127a24e1c0fc82910066185436b80f90482090c21044e9a8d24afa24bc49709d10bf640c82fc8ee303b40014769811e008a3a4c29f29111ac62d683a9269917ee3048b208b93312c3048c848b37034c26243fd874e4aec9b08f490ee10d1608f812f00450cb62c49235101e4fe41998b9e843b53f46bf421b8436087441042b9949e056452c42b78e262af2151c57b0f06174a07ac2a30b362b7c15b8acd10f203241a281f10ed2167407a42b7959a0a8c56f859b05720adc08b869f0ed217ec249808515ca0ff43b48493007a045c01385a30afa1ee4056832d093604e42af843f0b910cb62b8832d079a269454d45fb856e1da408b869f0ede2b942b8832d07fa15f48fd80310e9e1d2404243fd8ae21e1c6da88bf118e485440993e10d610cb653885fb15290ade3ac85a30af62fbc3c186570d521aec217904f0ba6144c1fe948f010a0adc19691c48f0f0e0c1c08a528547166c56f82b905462b341a288790d3e045c3bb8aa90d761ab407391ee8eef21e499a87090f0213f44b643458b4615ec3c1873d0ba50a8e5668777068a045c34f845b0e121e0404185e9209e4c6c1518493010a0f5415b832d23850a8e2ea8513054602123bbc171068b29ec54f860915510a8e15b91e681eb1aa407a82a3068a4baa151c7591b6a18f445f927505451da63ba8ae48b37166c56f876903662b345728aa50eea1ef207ac6a901ea2a9a3b4c59b159a2b6454d8a77154a16643da45fb8d5227222e4c571022e115c40988c7297e1f0a2cdcadf0b362b9c43c83a1266a073439c845b0e12)) (q (ReplayFast.packedGroup 6 0x32d401b8c9487a3142c54543bb9962142c61c438b8b0a0eea09ac135043216b41d4806f274a264420e906b071604e4a8181831cf90e961d2829f067a0d3a1ddc6fd2922126c17f927a8607298c36c8a5282f70ea498586530e4605ec18185dc8087218402143b38d761ab48974317808627ec5ad430787a64fda083d235201a02fc05c810685f3159c2b48b4485ef15a430b4271a8ae09c2168c7130fc621ac6c942ad85f2201a0c1c739039a360c0c1837484c715d439983790166098c9fb88bf119220843ce82ac85770e649cb428385320e4c15d42678afe133a0b1c163024208aa131c69301660a0c9fb40f78a2203da0a2c387157500ae9cc827c800300b40009261005605146748c4b168232145fe81e119d509869a88786805700ac0009261005a05146748c4b168232145fe868f105622fc46388030ffa227c4868261175a41ac06486ad0d920a42130c02d028a33a46428c4b005600049308b41105605de45f880304090516015800124c200b46128d57197631d45b880bb86f609b441582290d1e4c12015c02d005609840158fd900024984016831704c602ec06480e701be05145b98d5b03860e6c17b414580564b9205dc145074248842a7854311761a1c016800100563f6435d80bb091e03b416884e10f0e099c3ba8c2702ee3532133cc291a9e05de1148266817705141d092210a9e150c45d802d00560004930831701762dcc6138d5b038608a46ea841f02ee342a05dc02d005600049308145062e09b41bc83a12442153c2a188bb1fb21ccc3ba8c2916ea08a40e1841f25fe030405d82111a1900ae0008145007600b43b9809d062a00ac1dd906b0606002412c8c2717d61a3ca9f8c2485ef098c1838c2704520bda183c575060d0bde001939f0c3105160009261005a05141308fd929b20c5c17b83171aae3f4c2ba877518f22f640698306862f410465e414599ce0004930802d062e123c65d82f729b21ab41e88c27170e2fac0a2857507650f4617b837b29b21dcc63a86ad04520f445eb8bb90d1e243432f88010d950f4613686ad0732034c2cf8e27052a27d4042880b0a6214f4412830725fe12249c88d0a862f0004930802d19760bdc1bd831718ee309c5eb826d04520e6414a88050ff209f433f83bb00050ece1cc8306862f32ec016800124c20bdca6c8bd50d5a15d41cc80d3060e31d218ad2b50bce494a183c68f04da2304157880485ef2dcc5908afb161e0df4347826d04520e6413e87f705290bce3fe88c710550b4e14c823f1b76056417b41df84fe1f3c0ef42af86fa1ccc90d82ae852b034c26542698d1e509a133c3ef22b107be91682f328cd046623892bd07be0462000c02d000207bc5f58c2717fa305c5f88c2906f2099a0f7c001005a07bc63b8c4b18c630f463c837d04cf167431e41ef84ce0004016869f1c5a07bc1348ce919ae3214675838105a64fda134c02d1c5a1a7c114878522f107be11a924d1fb207ba133c001005a1a7c71686bb1fb207bc8b982610452098ea3d8c7684c30a5467441ef8fe64a7c3db9201201209848c941538016001c0c3408d9fca439c0cb907480030234000803b0012075c9d2802d0d3e38b483581ef02a61fcc1e8953e83df38b434f8c2717d6305c5f886ad205607bc05987732a562c3a0a9c26500b23a142f38234811b00ac000403b81ce41aa015d3a50752073439c83b5076241ac3b5809d014e0c5a004c0e320d50006016867100024a7c077803b0005000613387f3001200b434f8e2d004e1ce43ac953f258a192c459824f1d0a00441738269076619ac40f83ff0bd2187430f802b04e60c54000808d060e098c8058ff302a63eaa183d1a9233a054c855408da2923f3c8ab90a322a6067404642698fe600b4716869f007645247e790a3032a03d45e781b7037a53ec28e866a84cf00240168e2d0d3e309402c82350466179c003866f04cb195402fc05f04be09a47ed405fa31e0974801405980b2017c13182652005017e7f28267234901668a4916f04d23f3a004c02d1c5a1a7c1da803b00121fcc864805f07463f3c83c85eb0bce17a435c83c51a2e1cac189833f2146064407a4009805a0ed401d8671076238b434f8009253e017a01dc671042e00ec114861518ee318c61e854b006500ee66b85c91759002601383a30e7200ec34b8059046a08cc2f385e900121ae4139830707891a5e39c93ff06120f1433d93388077009c39c8f3d0076513c11a82330bd617a4004800b116d19c65f58c17170e18245f84655a34a3f9413091828c2b1e445cb402ba1ce3efc84c9127005643222dfc07702fd0a1e0048007050d025600494c08123025404880228a972e5c0698c3c88a3507c6ed80f0838f071c43588a483af037c83541478a96154c0a381d6843f264438541bb837606dc04c852083ff1ae4436410783d215142a1820103fe0d8c06c8455043e041a0e3c599038d10d6a4181b6877708eca784121854a04849dc42f381be3ac20a2c0d317e1048e115869681430e6ca1c402d98ea32ec0a2802d068234647ec826d014200b40a283411a324c0ca208d591a1230945b887350d7e070c1bf8805101620243c787dd11aa22946a5897d17aa16843b182f301a6260a050ccbb18ea00b41c484dd0ee605141a0839f077634641368fd9024600b40a283410141051663a8cbb0712) (q (ReplayFast.packedGroup 6 0x16bc39c906b02aa0ef40eb8009007601f408c80d708aa0dd41a281bf02f6359416584370a4222c42ec8c99186a0db464e401d8096321c00e8025009a0f1c34c801f826e2a9200ec113003a031455486a91516007c55340c5802a0e842d7878516660e141db833b0d3207341068e75187e00dc2d58107058e1cf4100806f0afe3ec40ba84450d36048a00ecaa5187e00540898b33041a15a434c80e5002a044c599837f041a15a483583a1070a073400e952303ba0eec05681090afe049c062829f1f9a0ecc0fd803b08e5049e2bf906b01ae16b439c81cd1f6206bc22283e124f6508c01d847082272a9400a840f166608340938113187d049e2078385292220b40938037053e0cec0fc41278e6e07340934113814a041e10685691986164c2dc887f0f960074657404d81962a92025c04d0462012c08986b10efe41ac0648e81020e336c666860d189d044e118804d0b5a003467681078db23132060c03b29e5012e118804d0182009408383c70095041e3bd8112818308c42d6800d24c241ac06b80c9274a01342d78183020e0ac4190857f03fe084406083e1060208342b486ad0592246421f86d483ff15fc9d285ad07521ce410f85d704de11140ff85f329590c8615885af028214943028c470db23382083c04d046216b4006906b01921ce4158810706031dec6764107a4c2060ca358569039a08340838fb1087e0b262c886ad2426213c2434107a4c2041a158c3d3156909be2d683a90e7215fc18085d6846301346778231009a02741588c4d1da2235440486b3073609b420f826f099d0ac6026809d009a164c23a82b0858b0ed407781be856349845a14231809a0274118926101962abc2c88ab709922a32118ccef056208c45a18ed111ae209c4c38ab285631a1c0648ed111aa202400d8c4c84632ac459f8569041a050a0c1cb190db22d1204ec77919dd022e1c08c4c809b022c1d485ad013a0e94a31906b274a01bc42380d703d20d1404983411a32075c01d807d009905ee1708fd709864dc2026c17b009a0b847eb8fc50c524622026c231009a462421b85d918b61b64691407d80fa42846e2417b97da1b646154155a0d616b41d48dcd014e48446e2413b96461b645bb409d813a022a08cc5ad075205541648dc4813b41ac06b93a50b5a1ce40e6809d02760e141e380c50d7a0a7c19d8417056217ec108949507fa09ac139867d03ae002401d81fb0e4201f42f4927110be04641ef9167087644dc1138ac3158e0334548413b813a16b4012800d15ca04d636c8a9a813b41ac06b93a50b5a0ea439c81cd013a04d41458385001a031414f833b082e08441d9949507fa09cc01d81fb0bd2075c95e9270818b41ac06b83a90b5a01bc9d289910306031420e9416826b0c8483580d7075216b40378134813b41ac06b83a90b5a01bc9d28739039a00940ba836504560e1404e857f1f62126c09d83e1076613541658009009d027601285ad001a0ea41c2817b108e067c9d2906b0192073408387730cd202743b583b7014e0b2427e82c500123f2a083d13d020e0834909887f0f9611a46a28497841a007463d44698b221b643078c6a820f164435682cd10162c8c36c810716a5116635685910726132c208c2cd10150c062aa8300835f06bc234849d08a90f7e25b924f05bd0c062bf841109a90b1e2bf8fb109361bfc1ef8e23058e13520bcc1790cf6105a164d1632799041e1c984ca81170b2408383a507420e144be8341076e1dcc0458d5316f215a468886ad0b1e16d443e880318fa0bc635f8c2c85d31ab436c86bf185d022e210814907421aec1d283af06820e141db877312fa041c2d7859307361ca43c282f10c2a1d7c46987991b26022c67e839b0ebe2354404845903861acc8d6919905d208fc1808be6811704cc37e858129220b84045849709a918562c9871316a211d62b483c285e31ca41cd85930d7618fc3b088d510120e3417891ad2332340c0e182e9047e0c045f442f183860e6c2c9876111aa2024637837f04da0bd414782f11a0510861a088bb01ae0364071842088b32c7448a8b0a871b116458f42cd904e20943e885b485930b34164838d14c20e345bc80cb071a16441d083850b5e185c2c286b31da223544048b230c7a032434388bb2442153c30a829f06760d4c0b9949b076e21343a5852508e918563598ed111aa2024591863d01921a1c1cd84590c2a3b4446b8827161208e429785b48c7b0e6c460461787420e142d787850d760edc19d86b30c2e1ca45b5920f0c3f1c4c5a846178e7a4b8230ac6bf16a1116622c94f48ab70e04591438da4c2032c57392610196067c09c85af071a495429286bb0d6603b48f1438d8b22498431a83c287170e6c20f42cd859a0b263a8838d0e6e1dcc0e683a1076e129c19d80cb0b0a0b22166c569059a0e2c1e48ae688c71a1c1368704871708342b48065026e08342c885690b5e16ec43f87cb18fa0dfc00e81dd0212351c35d85850dfa5244356910d091e118c79242cd87162b9c3598ed111a2486c16643b38ab64d9a166c3a1070a16bc3c286bb076e0cec1d7919b059a0cd4572438b841a16bc3c283b2824f16ac1c586870276049c22a45dd8d5a24622e4c0cb094d152e0889454899f331c35f8bf88097336c0258ab48227044c559441f8b261aac348925087a71b6454640379986) (ReplayFast.packedGroup 6 0x20543d4428d8e6e0cec14f81cb0b12105c92a943d2936028c1df8354828f043403282310052051c0aa810d003a1d4c53b4231803a0194086823114ee2af481e8ae684630194118810d00ca007453b8abd1b76051e90c887d028d08c626c83dc828f163c2dd856715c904360868773070a141c0a341db870a141a0a3c06502aa007408681db028e053c118813907320cbc2b485fe8463094c336926107a5076e00e806509b206040868147029e1dcc2d7828c828f20d40ed853f028e1f9a0edc53f0ee620b426c85af0a4a060442e410d80ca055400e838509b2076c1cc814f107e14bc3d2870d05620e7c14f833b046204342ed94168563076c26c8181107e15a42b382b1058e20b43bf813907321e843ee88d7107e15a40638b78858f04e45bb42b187321e843ee88d7107e158c2b3814f09b216bc29290b71a8a1dfc79c8d4683b7076c19d839f058e0ac409b83850b5e0e3ca4343bf8be24da21c7c33b053e15fc42141db858e2edc0ed8bdc858f0b1c15882ed17b50c8e84f83b521210bb63bf882c85630ac45e4856304dd0ac615882c78ace1d340bcc87f24360cd45cc414787461ce41c285850efe051ca1581790c920f12158c13717b616143bf82c7285508c608483990b1e136441f814f0a5e1bd43d283290e1a4d848d092ba82cb0594105820914bd0596539820d15f101960328155003a05945e8820b04120ac41768231163e1b645b642318462403491a856102560d042ca80e9036e05242da887d24320aea176cbd10416082415883412882346458f87430cf22dba158ca9714be49843048aca84631dcca1483a3077d059600e815500ca2f447138c6e824715a4318406582aa007403281650245087e1048b7882cb087c104844b004a0d040b286091645087e10f844b004a0d040b28b9915fa02cc1588bda843f2e642258025068234643f3838b17b9050e3fe838e82470194225802506820554091821f0ee6050c0b2942907461d0c3bd8779121231fa0a1c14308960094a20874309d61f9210fc15502460c8c032412380ca007409187e70287112c01287730e61048e0328155003a048c0a1821f0d8e08c210fc44b004a0d041d185a90a0a2f6ca55869f0d1a442c07680ef2032114c8a38b7c8287112c01283411a3215940a18bdc82470194225843b004901960aa806505da048c10484210ee650a41d1821f251e1d0a210c209084210a45af843b86820592215c6d916f510a6947820916464a3c104867916f110861048341084205945af4421a51e0d0468c815f841204ea091c2ed00ca05540af812286cb08fc581421f8ef234ea0afc77328520e8c1b2412385da01940aa8123043e057c1a081650841057e2d7815f093614440998785250e0f84271415f868205940af421f824618b41a08165043e18c2091c34102ca048c68c8421897e18c2091c34102ca3464091815e82cb4554095900d017202fc1168165011e06da1efc4330d0a1a2c21542ed80ca0bb4104820b004a498453042ed85da01921e9c77b16ee343c4a087d70f96125a176c15502ce0bb41b2ce270fc90bb601292610b2a16a40068753243221f4176832f84422dda176c5690b6d0b167138c7a82bf44f4318406582aa00740328bc3251e0d041c285af058a0f4c3c2942909ba0d8c1c885af0f0a1f9c35d86ad02be0bb45ed86ad065e0d941f342eda35e1b8c72e85eb0bce1c9c127920f23360bb45db43d3858a4a3c31681f90fce16441ddc3c317b90e963cb833486cb4924470434581261da20afc15f15d90cbe36c8b9c858b0d0468c832f17b5048e1d194290a2204cc1628122865f1b645cc406582aa0074032432194f2083457f406580ca549c190406580ca2e62190c02505ff498457e406580ca142c5ed42c98a1629e20afc6d915fd019601292612a5201940128585056a4984576815f173901960128585056a49843f3806529220b1e33f85dc80cb1644163856906fe01942dc8bcd10fe1f2c2368a7a858f16445808af70ac60f0a158c26d09560cd2137c5910b7221f490a842884632f7c5ce86331601048e2d4873922aa126c2bf81330a224a1c2d982670246074417f421f8ad2158c2e18b6883ff159c2b48afe83f315a42b18af6835f024c01141838ace158c5e5417b8d1e0e04378403381a600ca0bac37f0d2202cc33341678dce21f42de4155809a321a09ec567022616d44208c3280b71dec418404d803a013439f805b174a16541048b3324c21a646538831187d044e2b3813c80b7013400e8ba5187e1654aa3400580b600140ee404d809a007466094410226049e5d282091665044e5d28113198104661a083a3246a04acaa687490a865374074845282270394a208b331986041e2b489b681cb0e8c3bf9428809b321c00e804d154a1dcc34c80a5174a20b4126820b16660a2c2c282b506b21b8c657854b1969013600e8aa5026e498402680bd84160834577404d826e49845d28b330ad21e2c09b9261166615a45d28595070a16bc05e85b9009a325443f86131981013693083850b0a1dfc15a882d0eae0cbc29290b7029e053464886490219012e7e28bf2803b012c00e804d190d0316389847880fb0b34464404d874a25f41a084212826013439486bb196a2fcc6618c950d521c4c16a80ef23e901361d094290ee610840b38161068225f41c283a5039a))))) (q (q (q (ReplayFast.packedGroup 6 0x544c0dd815f077a14346a8415fa74a41ac0a480c90b1e057c00e8115093207b41de8d38837701ac3448e810086544c0dd8b2f169a2d6c58f839304da41ac0648638837716449d2814920d603245af815f888216d443e927510c6121c76a8d9280d701ac0af897d1a7d057e03580432a26351c694858f090101ae021951300d616440af81bb03de25f40fa85b510fe1f2c8d583c3187507d61e18ca283df25f42c88c731a6206f613b91aa837700a44be8ce482bf164400e815f0e6a045424c81c30b6a21f443f87bb0f961b6c8ca84ad089a0f0c653415f803a16440af818390fe16d20afc7cb1a7646ac63e41198f6a3b42035c0432a2625f408c9467019201ac2c88b790b6a21f443f921524ea3b441a88b2a8233010ca89897d02322d345b78b5b163e2cbc1cb841e823316445bc86df10c1031630f8b7880d72dbc5ad8255165d010e17b804280cb1aa4187404392fa010c032806b077a04640628d410db231a2062c58f023241ac0648e8100ca03140af811318a5057e1c9812b861a31aa062d06b01920ef474080c519fd04664be8e81077a019400e8115023241ac064801d025607b429a80708257341422c8c708233007408a906b01920ef47408065093207b46878115093207b4062c3930b1e1ab4166880b099631ea035c04300d6019406283c918da1b646a440c580ca007406294670192164435682cd11461b3433f80e703dd03161e4859100e2344c63f85b510fa200c174406b80ca16bc08c85910786164435685b510fa200c63e82f11a21019600e897d00ca0ef40358c39196232b42c79355105501ae0358cb70dd21644931406b822a0312032ccaf00ca007408a897d0b220074035801d018b12640f68cc080d701c465b406592fa16bc08c8caf198632d40628c9480870074599804320d63a041de80c900ca2c7436c8b6680cb16440328b251ade1ab403e40658b2201ac136859116a61ab41c980648087010c1e481f6808725f401485af0b0a0e245919409008604662c2897d074248b4a33833f02d2153c07380e301be0d3c0de846f054a14841ed846480871aec2c8801d075e046436f804282332c545aa86ad021b08a411f914081f309b407c406588220a4a026cb1704522c12014c2ab005201942b092350a5a14c4155804d003a043408c82ed03fe0efc1cc826d0f5d04660fa913c821b0aac00e80650ac248d40868119030607fa08cc341023104360328561246a0bda072c2ab00510196155801d01ca01945cc82ab0db2013204fc381013d0196155801d01ca01940fa8bda80cb0aac032858f009a0eec072c2ab00520e1408681f1055616bc1a0806509b2039409c812b2a9a1d24a3f81bb05c202fc07480ed0542061c11b951b00ee51dc21b852081cb0aac02680e5021a057a0fbc42b164d060e15585af01ca019426c8341070a08240f8878509ba50a41b1818303ee04cc2718153086907de1048b6483072de40c18b50821b04340fac2ab1a320d04014418382b20b42086c2ab005207c41a0810d02331bf4a48833702310436072944104122d94155804d02f20394a20810d0306031c46988d50f322024136839904121654355806303e60a3c6c9823d0e1a1c4c06e8b5083070394a20821e82f30aac03241238d520eb2086c0e504162a6c072820928822c8a072c12301ca0aac032801d021a2f6c2c79546821b0aac0fa80e5821a03942ac812307ea0aac0fb412385560434072833729221bf400e834102333b7c0e0835c81cb0aac00e80650b1e048c072817915fa060c2dc887f243621f490a810d067a21245ee8119057105e6155810d01ca07dc754913c81cb0aac00e80e502460434a208afc81cb048c086944101ca0bdc1558065009a0e640bc839f053e04341a0858f003a16e443e9219102a18420bcc2f7050a05645a841238556019400e812304de074c2c7817917b509be155801d024615a4026810d01ca09ba10dc55d076507de318804c83770d040dd41238556048c02641f5803a2e62002c8bf119248643ce81f524321ccc0e281f7043600121e2c08f083a520a19ec33d0e9105e689e81790b710efe2b3856916490b866b284b305c10e3e2e2887e86bb18b409994910dfa06dc170815311310d566dd8c06846f505c11b9450865f158c5a5410d855604320eec1dd15b10bfe3bd8d0e85bf0c4421e86650c3a186c6dc42c9a7da0b5ca2642c7859229a215ccb8b066a2df215bc5690aca296a158d4a710fd0a361b5835d2929063e0c7866083bb0adc573414786fe15a40ee40cb8b5e1494883402980ca055400e810d019600a425380cb028e082453081470732032c0148ae724c22b3420f8a9a80530e8c0a38209019600a43b986bd1efe2982014c0cb028e08240148a610b1e49845728acd00b62a6a014c3a309b216bc3bf82ed00523dfc2928181057242da0a3ca770197051c10580cb041a0bfa0a3c3a3041a082c26c85af028e1dcc29f81db1e7a0bb47bf818107ae294429283e915e5051e09b820d04160bfa086c06502aa00740868147094e0e8c3b983850d7a29dc176824d073220e453b8abd05ee08c60ac85fe828f0434032801d0462051c19d839f070a16bca43833b053e0e1426c828d0dfa524416f82dd0c4e0d541c7869d085e17e4392428d89b20a3453b82b110fa1cbc3d88a5c85630cec14f839f2432) (ReplayFast.packedGroup 6 0x584014812d0b2a023c12685a91a3254c415a800d0042158435280c1096a0ca409dc37919f22d7c60c8d290532082411494ee818305545a1824719b1023e01480c1287a042492a80ad02c24984047813d03de49840b585b107921a443d187ff04fe326c09d8c1a82d7351c69d813b1a4904f6930813d19b10306096802905ee060c0608b32825b0584021816b24c250f492a8109015a023c0968bc282d70584021816b0b5200345e18afd02ea2e920b5c04303f22f741e48ba482c305ac0f481af02c216542b285b510fe1fe402d869106f233043c98c2a83d305ac0b0804303d2163c5e841e980b62f6a0d7c16b02c2010c01481af037b165402d8cec835f2eac2c7805b176105ae014804302c205ac1678bd324aa02b4124416b805205842b281af02d605840de8389005207a41d18d190efe0cfca698f3d037507a65bc839d083e2cca0dec209049506be0b0804300522ebc5e8858f0aca2bf40de8bc882c305840f481ff005206bc9308d290b2a49840388d3883ff07a40b09261008600a45d48bbd178a2efc2c7807083d305840f481ef8052011492a9261183203b4114800283d300a40d7d26119b105860b0913d008600a40d7859503da07dc0f481610052010c0d7913d03da07bc0fbc595227a2ddc6a281f58412517449941ef8b2a01c45b241ed8b2a33b45a181e9866a082494141af975e2f245e88afd035e2f6a0e8c209020d06be08a827882c30e2401482f702c216540b581af074634643bf833f29a63cf40dd82090b72433c43e822924320d5461041bb96a22c4438d8b32835f165417b818316f20f0c59941838b2a0bdc10485b910fe1f2c083860082d716546728b43041216e4083887d19de486468c8dbb067e332a0b0c2f7008600a45e18baf17a216140b08bdd074634643bf8359067e35cc0b4cbb717121eb479e8ba5047e450a0b0c58f0dbe3ce45d2413d99be04ec667412d979204ec5dd408fa87a49541b4808f101e0b6428b858707e604b421c413b8aca0f3409d887f0b6a14dc29a84a882771fd436d853a82631a3c69e4121a3ce46dc2279028823b197c1d240178d260acc00b4119968e08a458a404d83a20132086c9b7188503e62b48029189e3124909849b071d030e0218b9881830e641fc871f052902260218029175d01f61778bba80df013c3f98406809b15fc2af844704cd010e026804300de04746378cb50db20ef46a8406f809a010c044906b00de1ac42c7801d019203041de813b018631ec63286ad00fa52fa061c6d902ea49e2060c04d077a030c660406f808601341d485ad00de41ac06b93a503d2024c1f0813102c208ac02780290181030e2c78113187d019609d8b32809b0464026804301860194086812080cb010c0328119021a33e2061c11901f2030a090c67318ad04660268065008604740448121003a04f40b48119196905a60e18c731a6207b465c413d963e0c5c5974121809a159c39f873300ca010c044858f003a0a641be813d072e1f8c468921b0242070c3c781690786160a0b4cca704da319209ec04d003a019466180c31a7631f41c9826d0386098a090cb5f27ee2c8a026c04d00ca010c090810d19f2315c1c58c9481f3010c0448b23166603e45a84121809a010c688810da8ce0d4c0b4833f01ae04840d782ea809b0194021811d009a04341cb8d2d00860474637841f19690476a3280d901ae04c40b5851109ea0472026c065021a01342b487e311a2163c09e8163878630fa09ec01d0ad2070c3fa865b194e1104059869108ad0136086804301122ddc0218089003a0b9c26c8729005216041c486bb075e50240f7804c821b357400e82e7008600a42c083890d76330c1d7940902bd030e021808916f1019602180290186007408681bb00ca32d46a98d0302332dac63781c3023101960218029021a06ec03281630e5204f40c18ed111a2486c19a8c5683071cfc2d787130f0a1aec94041638086030c014801d021a019409e85911a22159c399829907262de463e81c3299e060a09eccc30b1e04f2086c57f245a519c1a981690a9e035c0b1812104c2008c0988093299101960218065021a35440ddc5ab02d6144424d850326b6047424593ec821b0194660801d018635745bb8d0f03860e6c39a82990fc62344a678c7a80cb01940148043003a030c0dd810d073625f431f88e111a22354404838d0386340c32d8c6e821b1aec4be83890c7e341c63986f918460ebc11a810c837700a402186bb003a030c26c872903760e2437c83af046a07bc1cd858f0d56366c46a8809113e315c603822929ea1b3c8be8003076a03bc12f8fc683df07bc0e187e311a2196c38986ab0dc246620f7c7130d563e148cc895f06c906ee01480430d7600741c486f9075e08d4688815f98fa1ab40868c2c80cb01944be8cb480cb010c01486bb09b21ca466183890df208d464a80c3003a01342b4871300c9013630f804d0d5245ea08ec49b0c15010e021811d274a05841d485ad00de41ac22a822d0252553208ec0430186057c0dd8caf023a34a463583071a8906ee6a3815f837607bc0af8563079106ee0f781bb0039057e0af801c83df010c08ed43d28ea495408e8484837714346ae415f8a1a3302035c0291899010e021806b02be34a41de81bb1a8907b6136839304c506ee1b68c6a82bf01ac00e86890086)) (q (ReplayFast.packedGroup 6 0x18242e5401f800a01445668005002e014400f85230c122a7a00bc00500a229dc00b8005004a01c401485ad07d600ec065402980e20014028810d004a164400b809900b200a42dd887d242a3b440378ad08133177c1f84071800a014404c810c80df1024574402995461024553401780a20014014810d0226074c10787e124d6005c5378a6b14d2299c1368229008a033453c40178052001401280510b5e040400b803b00e214943518ae509da479200bc00500a200a40808059022a005c56886b31526027c5674017800a0144014810100b2045400b806e822b2a2c5548865154d005e0028051005204042c8814509463d3409280ad01da037c0748017023a000c45d83cb082a01dc1ff866b0bb1040692a85df008a03b407483af068604045434113800a01440868a77013300140128051022a02640eb803b02262a8c54986d9159d044e34f805102460c0c08b902b0166044a091ca55151629fc55380b3057d04560028115003d011692a80450ee101c683581d701ae0364205406f80a201bc2c8807107862ba2038c07110622a5208ec11d06fa190a08eca9d09922ba200bcaa315522a9c00b8a8a822b0144573806b0791044e0288a9a821b039400e8a6c809b013413341098eea05ea083c56b0ded03fe475906081f30deca7740c38b2e1222060ca5101fd02ee1c285fa81630dfc26b40a98b3208e204cc3bd078d00ae008802a812f1dec972408f831208ba037c6fb01e901ae02182b680bb062412940598c6a03d2028c189026d010e0c4828a805700641b840218e76025a002c0510b2a008402180050ab200a4035802b0152102458c402b80d601442ca802100de147404c804300b200142ac802b00ba00a45928c4f128e21fc3e5952f021212ec0dc833f029254dc62c406f8b5e00140158059008601ac34f84950d6e442a035c0050056319202cc0590efe010c010802b0b5e022431b405d8ad2159458d402b80ba00a401080510b2a00ac2b4857f008600142d785bb10fe1f2c90d806b0e7e0e0c109868325861d1433f80ad02121b8ca45823b00de1e14047893d1c6a1864637845d0345023e010857f008600ac002802901f21444624406fa0d23132035c02b0ad2010c0288005136e31ec02e8051005615a4010857f0086001403582b50c6230ea035c00518f90176015805d070601442ca85690086008400280290f62084c931808f10fa21fc33f86e3021248643e58dbb0d0602b4a45823b189a1c6419f8c5680bb01440158043000a1ec443e92191b7631ec002838900b21dfc26e8c5680b301440158569008600140b3810c80a300140614043800a010c0158209173100ae00280210ab22c8a002c05d00420014015805100b208242ca85690b7621fc3e58d7f2a8e34e202cc021000a014402e802b011208242b485950b7621fc3e58d7f020e34ea015c02b00421cfc2ac806480a3026428e848f07b20b7a015c0210ab200ac5bb802101120012015c0210ab22ddc010800500560084028805d004215645af8691073a2442028c55916f100ae1c4806a800b19ac02e802b04120014028850b1a45014602e82090ad2165401080292a8e16ec43f87cb2a46051c056810919da016411d8233046a4a7c028806f000e179ca4f402b800a00842ac8b1100421564015868f066a231c5ab889f103500ae010855916ed001600283a300ba00842ac80290712160468c877f09ba0d6415a8d731e7a19ac0158209219e069c057cbf3180e119c610402b8376055459f84671671001602e802b015e001410485952a8e041c617400580ba02bc104802b0042128c0c480290b5e02c400282290f0a433c11d939f26a22074746948b22561a440e88130800b08241bf85690b2a33446698335073a0012058c05d015e082401585af0cd61e1432f9122815f00ac02e80210ab200a40588379015e2c543be8269162502be01080af00b902c65a28b07023a2cea015c05d004200a41c48581281202c405d82090cd600ac0838c2c805708242b48229005626dc692402b841200aa05dc0b1041215a43e040af8ab202ba058c559162202be5bc8b570cbe048a044c3a3071216043bf806b09ba0d6415a926d085e4ad4952925880bb010c02e80af00ba0224010855900862f6c57e80bb17490176044805d074600840218029071216043bf84dd281205a2057cb8b0db22dfa035c0990a3a01aa02ec02101120de42ac804312ba2f7457e8ba50b26070c13680c70d560bd41cd946111a2235414d829d0ff22024147805d0f5a2e2413d827d048602c405783de80d71be41ec848f0622199421e4021804231ac089806b01821654010807118f5044e08980c10b2a158c01081628227044c01482cf004231f2035c02100d5044e01080c100d616542b181f500422c8a060c04300422e6202dc6ad0eb5016661582290057197c863402180b2008401486a3008600ac930869f028a030408a85950d1e016c60c8d290452044a08ac7ad17921a3c089c6e922e903060148043175e06f466c402b8052010c0108059018200ac2ca811280570e042b38afd0f5a0cd45e4868f022a23143748811058200aa060c56703da2eba02cc02902c2008467680c100520514930869f1a7230ac348822922f2000c8b583b501de145c33580588183010c010802919da07dc5ed408f8b2a082415885b88043) (q (ReplayFast.packedGroup 6 0x8845d7409d841a0be401286311761017602e802500b20144930806480bb01646c587cb10fe0094106805d0ace484a02ec02500b201449308b771b161f2c43f820d0ad200949094059804a00145528025000a016483580c9026a00740128005153a2a9c1bc826d00e22b6ca3585910d5a010c55f405980ba0164047c0250139017604780a5004a0014110805c80b30094002805902290296012800507a22a9a04ed261002d01662e580590db202ba047c025000a0b1a03cc0250c6101767138a9c808b01a40bf404385320e4c4fa853d093e14e2012c05d02f2009404e802500ba023c0bc83011566011412680790085023e1d180250ee650a4180838929c2093426e8b43003a3cf45d7820917fe009418083890ee6534c46e80ef1c390116012805d19c90096052802511e61724253926106621d0c3f2808f0ad2083441980f8804b00940228d18814b00941c4804505561dcc26e811d25b634641db80f911e61f9c3a180a507220714104837b29a604643f240258cd2049405882ff02161af4012926110b615a410688330ec9042e05882ff0656044a022c2ab00ba1dcc19480450686023c47983251841023e05883890ee6023c2e484a724c216143a187e509420dec6c5810f04521b8c438408f816201743b98325049a0f1c0b28123021a023c6c5810f0b0a1f3408b835910221b8c085410d80ba2b62058c7730ea20c9409240458ee60cfc096810d12fa04740228b111712082447982b50b0a2fcc60c890917d901160228773025a047419f810d12fa0e2415594d301621f9c3a187e5038a0dec07c8395014a046614c82291c6e0aac13687db2832093c33f868081f31de468840b1825a0e243b982ab29a60eac022811d067e04344be8329056a3cf468b85a90b02161435284f70e1a046409380b1187e325465380f9195d02c60588c6b18ae0f0449940b1845209b4058813a824f2ccc59187db16a1046608c8ba4823b50fc1964045867e04b4086897d055604743f387e5041208a40228742823b04b41c487730556534c1d5833f021a25f419484831e7a345c3528127023a046657e8bb71732070ca68410d8ee60e24155805d09a60e8c12686b11e7a534c08c81230412045c098810d0fb63082098c05d1a0504b619f83290cd2044c17f412580ba2162089c2990ea20e8c3b987650d621a641bc853f038a044c0928d170b521a9427b86bf0e1a0ab2092c05d1aa10476104811c824701745b5411980ba2f4208bc05d18dd043602e8cb482170de41148331058503e61bc822902190226106852a80bb01742c7808901ca03e43a184a7107a027207cc08901ca017426c8117078e03e408580bd02aa31347138bae82170174044811709b20f1c07c8569023208240858711029e05445f9410b80ba022408b84d9078e03e408c8209021504662c7883d14ed045e04480e500ba163c35e885b107a0c0208ac30314a9042e5528e27153503e65998a6100d62bf47138b22817b083400f40af817a4c3a02cc0590dba0c82044c05d0ee61dec3bc8089015e137419f835b07120d1c17d8bdf18fe046471340af81121de402e87431a22330c2b48393015e00743f38209046102be044877919861dcc6168d110ea201743a180af0fce082408540af85560e2466183af0d76534c0af40898ef61dcc02e808909ba3a041c4885b0a7e1a6410482c481131dcc1d194290ef6017479e86b1011205545a18ccb175e2ffc6768159041208fc68c908f035a4352044c7730d620e8c79e942900ba04541c48d190652534c0578c95166630fc5d28bf305320564114820901f2423465781a90112045a057c05d0ee61ac408a8389074650a4a698d1906523cf40918125015e389c62b40af89b2042c0578bec824b2e245db87ad0fb1048e02e811d03860dec1048b8917322edc3d6823f04da000c73c828301da21d208ecb1115fa2d44591823f05320de413682291cf21e5208ac85b0a7e1a64104811482331d0c1048532822f19ac46e41158cd214fc08582fe822708a4136873307260a6419594190e820af2085c32b0215043614c832b0b19042e1cc82d282032bb41148aea81f74a6c270807303f9034664a821d187d033e0a985ec80bb0174930824d0b920174a1f87730659017693080cf00ba1af2067c75124c21dcc1c383a309ba1a64a14869f0eca0bfc0a286691e7a08fc3bd8d3919da08a4348913e818b110438a88450fa500e635d8071003a263426c8017000a16bc0628039166a2dec3c286ad0201031626c8729019a1ab406291fd019647d2066cb3706ae2ca201cc0170afe128c35d8071003a263400280e50b1e16bc1a980cd0d5a0e2408683ff091e0f648dd94090006085c20a8039106e044c76883c311a2235c29782cd0192034406788bb0866052414d810b01f5044e08c8b26821b1364294929b23aa0fbc5ab4101a5c2032c8ff40cd931a2cca038c071000a04d45524071800a01c404c8ae48197123c2944099881e005a038c01724c20014037856915ce163c00283c3154901be0028a6080d7082ca94405984160c82014d43f002d007e072810d0412295a00bc051000a2b3400280e500a22acc00b8051000a2b945438aa50d6a2a6a00bc0050052007c126806b002e014402c8631154501660028017005201441284029803e093400b81f1000a01441048a5b14aa) (ReplayFast.packedGroup 6 0x3ec04740b79aa22dac6a9839b015f0c34637408f8ee61aec43c80c90152003c01286ad011e348c6928b5707360c3462d408f87de05cc0574025a66a0e8401280c3011e1dcc3c0803d0d7602dc07d8cc3196a072464d40b7818615dc43c80d701b2169c0e6946b0ede126c248855f089202dc2fc85f10e4e0c2a0e4c3ef0d5207240b9c5cd23a9023e012857710f2169c07385d2804b32bc047882902e6066401280f5001e2ccc65384410ada04441c18c3f016642220d9c45b24b61c22047c1730e6621e4064800f0ee61e040d981cb039e15b40478cab166e325c220847f038651ac45f87151971023e43c80c90ee61e040d9802501ea072c0478cb528d632520e7c87901921dcc3c081b3004a03d40e58cb3191e023ca358cac8397330c27c8ca6836700945528079092215e43c0877310f2032499a81cd1986023c65a946b0062325401e839703ca10fc2684173998202a643c85a701ce0a8a047c73510f2032400784d90b3206cc657849901521dcc3ba8829166a32a435481c30ade023a054c00f166632bc2b781c3093202a426c81b30b321cd443c80d701b2032499a83a1004a1aa40478ca700f2149c6608c9513f205cc1a68c8704560f6c14f8385043649fa0e4c6a90d76138405740c38b4e247204ec09d10d2030a012c1c91986072435d82892656169c0128579092212c4a19929b0e521aa465a80af191a1c4c8fa4025994e00949958c94804b0e5c354859d10f225f40d980c925c64dbc3ba879b004a32da0e4c7810d6106f663e877518f506ee01c800f013106be0599030833f1c742a79356814717e405182a68337179c97441998d1e1a3461b41298bc604a44778fa08253066c82b905482071eac5c8868f178902fe6f18de51aee0634708406786de019c16d400f801e09140cf800081731f0c874408d811a02e47df81991f3d02e60cd819d20c5003e05c800f24c2091405f906b01da00b435d81a902d61a7c8f740bf81be003e1d0838703ce4d042a1931d0402035c0078129132102e6122838706a602e40f393410a864c7406b8219000102e61a983a1017e08b405c82110696040c15282730bf217c4392832682070e841c381cb035e4c741008103001e0dd42a488bc835f0e841c385430aa2073c45e41ad819a051423f813c80e33fb40384005800a558a0d4c0051fb1069e00286f2805b001401640f5800a03d20d1c00506bd060e00281c882f7001453a4179800a3c720bac00529b105ae0028e2c82d300147b84167800a3f4a0b2c0052605058e002899c82c3001461e415f800a34d20aec00516e505660028c9282ab00145a74151800a342a0a3c0051a1905160028afa827b00145e0413b800a2ed209bc00515c504d60028ae08263001456f412d800a3152093c00518ed04960028b9682470014631411d800a2a1208cc00517d5045e0028b86822b00146024113800a309a086c00516e9042e0028c288203001458740f9800a305a072c005166103360028bd6819700145ec40c7800a356a062c005197d02f603b8069086d02c683b907d080241ea030c5a50baa01842e940af87de4742052c5130b461402048c0ab012102762cb849907de139a04cc00516e1023e22087a726dd02260e18573018901e62bc848c80e701cc8504001800a0002038c005010a2374606406f9fea474c8ef406b800a3472032d0b9209607cc88f405d800a342202cc51f111101460028c248087001463a4039800a2f52014c00519cd009646a88a4803f001465d401d926a301a00bc0051a8500366ab8005800a014400b820d003a00340148025002e083403881d3003e070c3548039072e238455287b5153500e62c9802515422a3c2318ab880530094038946b15b100360028051004a005c106807103a6007c1bd800d15522b7454f86ad0b2251ac343826d15820324021401d802e074c0444005800a023c39f8064800b023c014800500b200745998b6b018e235440486870192006c591401d803a164c006802500e20d5c0668039065e0f0a02cc0170d8200940374005800a51ac5b58b33004a136c1fc8025001a00e417b4005802e009400285cb00d600940028a4f0cf22952014c00d0052023c5bd4029801a00a45bc4017811e017400b8059003a00944e98b3280bb01445528017802e00942c5401780f2016400e80170131016604e8ba5011e027402e805907360274006802500b6129202cc059013b02740aa8595004a02bc052856928ba362a052c08f014902be04e8025000a2a9203cc025000a01e204cc08f001a2de203cc00d15cd01762b48afc80b300345ee4029804a00a2028c0250009005e012815c801b009402c83890efe003400e8155000a005c12680e50eae19fc02880bd003e082c5784051804a1772006c059004a026402e80590efe00942d780790312014400685850b520d64057820b1a3235cc126810122da032c00140af80b20934012807900a21dfc1c487570cfe017405285dd15dd0296599809d804a059a03cc05900f20094002824d0a5501e602e8059004a00141268a4f14aa389c529405d80b2009402e8051041a26346c5840f001a1f242d4841280bb0164012809903a60094002852b004a001453b8025000a15a403c8aa480b3009402c818900a20394930805d003a055404e8af1168a082c110409d804a0144930809d041a)))) (q (q (ReplayFast.packedGroup 6 0x16a439183fc805f0a7c6b2916522cd00a60008139003e00240b3802d0052017477c80cb026a054401740cb8216032c09b810d028e069c1038f6682a30e0c2ad402f801205d476888d111aa486c317880902a20494350802f16450546102882b028904d6089815102ba033438b8134828302cc3498456827f04fc0da8140829b00946104141876a25ca096d11321fe04b4879413f86820002012c65f004904c62018024825b100401240d781ae445a04ec3a7013902a6054870280cf0d84033401b80360022095c37903bd04a60d881b50789046e2ed870a8223504415d410787061ccc46c882a8033025400c813e81ff18942af40fb8bee03d207cc1d303750266179890c80d301a404c40e5837e061407a40db804a198c9b28fec81b306e403f40d7a16a064480040b18a324e2c2638025114202c2064c05b029e18fa00cc0190026036a061c02d0f061aba04bcffb221a065c8404079910a01e41f1405d805a003404b83a30ee60024000801f2852014401c8043014e01740bc8e2680bb010c1d19429026200e4016926103b61a7c79e816900ba053411f80c30302429a04bc02d012e0032063cd652a4902060408024810b10dc2ec8025804a2eec0428c9b1c4e316a04dc5a50f0205b203fc07f01e9022e2f181290326063a044c14f029a300a018c3850235003e018854119da068c007912924c233bc04587750135003e0d180310a82337c6768b430112003c55981410222081c82f40898922124c66c8ccf0b3e11043468107108a49d42cd8c868063006c0d1400f801e15040d18ced19be15b439980c716860e0c064842d006216942ab8781189a147c0b68ccf19b21a4c04440c98b4614542ea93e30aae1dcc66c8cef0d521a344e140c7801e15042cf81c5034633b466f856d0e661ee42be9261015a50cc66c8c4d085a11043499382806333bc2a08c8719da337c2b681091899003e0d185a719be33b4643887912fa4cd4064842d0292003c66c84b10062333a007c00f1686070c0d18ced12fa10b443c80c919be1264676856d0e6611042cb87bf0f361312062c155047e0392061c3a30b52345c27b86a50e1a0bf435f40b79646043c1038b8e815f2f743ba8bda815315ec016404981820122053c68f0085022e1be808a81371cfc369824119b102662ed809a80bf35849f0404982260464080863301f101062fa91f68077171c0f240298e6a1ccc0634009805a0034004802900020aac054402980120104057400980a200040048029008500261c2906b01ae4e942d68739005a08446de833b017600ec0eb800904e6029c0fd828d07fa17a433e872d063649c495e816b00bd00a60248001001e0aac0148098815f1cfc3c2800f015e043459180e502aa3b4446a8809122a0402057c6bb035202bc0b0812d02320ebc27f40af835220ac45f9215100602bc768826d02ca069c14740af82b252a406240418ee6025c020886e805300a41c280af0ee60104138876a815f41ac0648051105622fc46388030ffa227c00f868f0d5a0a44364890c81531cfc014878503b5027e2d0893a805f1aac8e3888f25ea00bc468400380063fc4a6a8fd4813b076418f408f97fe043c588408da0da0754812407f91d603fc7dd818d212901e6314837280df1aa4661406b8352501201ad3d707ca203401a40638a8e2332030c57902da3ac42a793da80af169423040558b46145432b4049805a0032020c7330b5a0ea43b984df0d4a1ce40f881cd064a06ec02e868703860e0c00f80430192029c136839302b60a5c14c8375070a00a201ed483037d00c6356809c804b01ac00dc8790152003c012801b007a124c01885130af2155c35d80c90d3e015c35680d90b3a2de407d8d3a807b21e406b801b044a4cd4054800f004a169c0e687770d7601542bc8491105201e43b984f309f600f42af866b00c21ab402491d123d2117c02084050bc101866918d2516ae316c0f08c0e80931ab40244055803625f407a87770d7621e406b8225019202a400780250d3e01bc031806107aa1d3c375807f0082179c172805501ce0ed42f085fd032e41fc84086c32105018600d877710f2003c99a80250e7a032402a866b00c1018e335801b12fa003c3bb806f01521aec43c80d7044a51ac012806307aa01042f382e50d3e03d4064805501ce17842fe8343033a1cb2037c01b10f2039c3b7406380361ddc43c80c9001e4cd4012805501ce018607185e500dd015e0de8c7d04aa319202acd2516ae345462d859d03d5006e00d80550f021ac401d806080ab1e046e585e9266a1c2418d80a908b60c54414800f10f2030c0d986b103b60c4c071931b01ea050411a808d1f8a1b4c60d8c2b17da306410a8b10803721e406480a9001e00942d381cd0d76023c06180b7105212c43b9809f0736015400d8b650256351202ac05716d5006e79c88d111aa486c404801b153631ec02a8d6f1899015679c88d51012006c355805517d9015e0578d5080ab16640e3805500c6315c135833b09ca105c11e8056813f35743568b790aea027c63e40b7801e02da07dc6910166037c819408f90f20324054800f004a023c41480b781f635446a98775016d03ee2cb80d981b22de469d81eb18f903661cd80d91a722d7c6328775061903661cd92e30eea06f40f58b76811f009400780a910f203243b980b70742) (q (ReplayFast.packedGroup 6 0x3f12014c0530a3211ac00a8258804f193c03983fb2a4203c2008c2071211002e217888726ca0212004c00100121e043c18773187e3304661802b07021a3c00580271665002e00080090f06330461f868f070200ac3c08cc30ee64984653857100210026004800b187e330c1c0877500522ccc930806f1096329a014c0090016330c3ba8c3f0d1e0e0401580278aea004603789c28017002439f800b0002026c894869f0332004428985150cd6180c013802922390046008802b80362e92008c0090002026c0cc9129001607c45f98ca7187e2ccc65a857101660044013812b01a2076c6434011a2522ccca18851b190e08546574009800200245f78cc08013002c00080090cd64f148ad817d2786124c4a7851f0862109428c845b105249840b6819b0c8e018c171926f0aa60e24075923128d200ec01780370302004453f81dd15521aa416a40118f86016c10386a9166d00260058001003633041c4817101d60024249894f0a3e14641518553002200ac930803b069200e402d403b8002018c31181db0e0e028c153926f03f64c7c0784039806e081c599402b82e203d41e780c903b6060485786c52165004600080090926018c00585190a3e253c07586e302e21aec1c4857b0036004492a9261287a03ec328802b07da03a491883cf05ae088c3ae80bd0f8600da008c01103b600dc013cba51666081c5524011974a2ccc65a8c87154a32bc10384ae80130004014802705c6018c00d800b0af605c407582a327e61aec311855317e6002407480e308ee4e2c937869d0cee02ac008851b016203d40348031a15e062c064911e802300040758389079e149c0ed802f002204a2004c01b000200a40138bf301d6002c00488b3010a052c261828710190026004939f000500262bd93f30712018c4168527068250a41b180c7010a531c21780090095009e005800101de12442e085c70d3e10bc39b838901d6188c34e85f90cee19d401381db105a093c5f980870abe1db40178fc5016a0b2c045843501e900be1d59306805b171c984803b09de01ea013c00109221a7c07586230d3a19d400594cb0e6e170407780ed273e0ccc8bb84c7096e03d402794bd2612110a005c0010baa1abc38780ed01de124433580290f7200b4013869f085e1cdc1c480eb0cae188c2d1869d01b617e433b888517020f5400580e5105a0eac1ba82a909ba0c1403f40278f722fbc013402d8e7e066434f9031194e30fc0598b32805300945f9402797ea2cd46208ca9004a1a440d7401f8102401200bc6930ae200146d88140801b09b415d9411014100266b2901f00a649ba002c37f05010006000805d005a007c004800501f206b409e8145024a050c4634005805a0004004800d003e00140b1812300660462002c01f000a00b402e800102d60024006856d070205dc3a3400d803e049c0af86090199000601680010019005645990351bb60212008c00701260692000c0a70086007c0048001073200e2000c01f00ba00142b6801102a21d1c13688c90f3a22fc00481750e6600044108297002a009c00b940a804f040406092dd0239005e356801e802b0e142b68747118e1ff4a0080ad121a089c44f88bf242a0024251834105b60b740978015002e06a4a054017822e471c085401586820e14016873907460edc284802706ea0054238848f03061b4200ac80d0c521b5c38085f91b99004600a8000800b005c00f8001027201740168385000a0d04099804700ce19ac008829f01ee0e7c26e935f005e00c4a4193a9007a10d49e4937f0f0a089c042804500520c6c74283fd033618ec24a4029853e0e1406e80d5013a1d9c7e6867d096d00460008005068204cc023866b00ce0e147478139001205d402e802d29ba00fc00880290f0a126c28885a9245e01b401e80e301d2024c1a2804d06d605bca87403f8232044c08a8101008a0e4c1138eff020d00a60148fc501de095a014c0011d1e04cc004802d1aca00a40db8153030e2264a0b807704ca0b2c042816b01da3af43c440299d1e04cc07780e301d211dc1a2865d29061bfc96781a080230d0427180fd007e096a002c009000204e402e801100520ca41da83ab009205ec0c0800506450126004802d093601d402480510afe0b240c18f6d00d6181c2d48d17088a020c27b405182d61a7c002912a809340d433582c901ea05ac34f91972256031411f8207027500a60088009000204e4016805100ea012481a866b00520f646b288cf02d61a7ca9f404980ba000409c80090022014403a802d00e2012203ac0090232045c0608e2680e33be42a6850f0f0a060c035404982d2002402480052071012600480ef000a4382014c49b00020e147478011001204e402e802d206a19ac2878029074616a48c486ff2a2a18842e8861b099a0dac024816b2a7e038c074809080a301440c0817b02d2001484840458232044c04c8100802300041c28009027200b414f80bb06760e7c747802f019601d408692930bb616fc022817f282e021400881db0c821e143b380ff087204b403880c11c7e03542f482731f9904360008009070a0cec747802f019601d41cf80bb053e04e401688b324d20c6cac38423010a00e40088007282e076c3c2876701fe10e40bc812c81ff00b429484b925921304247937b02d6009c07f40cb80020cec01681db0f0a) (ReplayFast.packedGroup 6 0xc003814917b6003608882048017002c001800918f6182469c400b8016000c00d800902062e6c3c68bc48017000c00d8bdb0016000c000800d164644a463f400d8002000c004800d0c122d82006d1290c1234f2005c0070292000c0048759001600340de400b8012000c0054007800e00043c080031aba001c3b98003003600245ed800ba38e2354404820518f5001e00486ad000630ac001801b0012000400586a702da001c249847d0ba603d42be8c7b17b62ddc0088d38800f000c00086a702da1a7c00d866b004a1aec3849129002a0064073800722ee03d40408fa91f7a400c7c981f30205001e19c87090c9a44a41d186a707aa007c02b80db0a8a140c0f18013000e554c06c401f874619ac35385c7003e03d42938081064a365c278401f883244a41d187092862145449581b306b60ec418e81b729f621da00cc0250cd60004353816d0baa174c7fb8577010203d428a8027010a1d3c1ea81b7067e380a00ac66b000600040b6869f0036002407780e901c6174c2bb815702422f1406990468017000c00d800108b6002c572847d0cd6009400c80e723d1002e000845b0006006c00a80ef01d2038c2ea8063216200644a78431084e002c937869f008100663358025240a01940574015802a19ac012801e802b000422d80030036124c4a790b1001644bc0c89012801702bc0a78d508007000439b857b071205c40758bef0f061aec3118003297a002c01180290056030c01b85192462005400c83ab004100ae01480230016000c00081710d761e0c2bd801b0cd6009404090051f523ef402d80c903e64fcc0738f928053008c00580010f06000ca5e8bef01d6188c0b886bb071215ec39b801b01de03a40e093f30baa018c9c5926f02fa10bc34e82030cee095c01783cf0a3202c401280308047002c0c480010f0603ac2bd801b004603bc07493f30baa018c0c080692716076c28c926f079d008e005818900021e0c00194bd17de03ac31181710d760e2439b801b002a008c249894f018600dc28c818124620e7c0518274802b1ab4004400b800600040b886bb0012005400580290d5a008a014c00b00021e0c00194bd17de03ac1c4801b0926253c061851f0a3203d401d8180804703ac3358025200a47e4ab091d7026247a48e284912995002e00a80090d5a002a00ac00300021e0c5f780eb01de03a40e085d500c64e2c937817d085e03d4101813f04ad002e0008783000652f40b886bb17de03ac1c4857b0e6e002c9f985d5003a00dc28f8519246211ac07a803b002a1ca40ee841b05a90076335802523d1002e001800102e21aec00d849301da039c33580250f7200a40328afc800700045f7867f01d6188c0b886bb0f060e2400d80090006124c07680ef0922039c3dc842f0d3a19d4356800b209e20b400e80f5285a146c06d80cf1109007639b801d01ae00ac26380be803b062439b811b0bb63a1403c80db005603844bd81971c0d002e004800102e21ab45f780eb0c46000c248869d0cea039c0768677015617e421787b9092619ac07786bb0f060e242bd873700360f3c0ed824f001603d400e818126da18ac2d185ef0046195c016876d00fa034c6ee401d81ae00649d580bf005d00663e180b91f82065484d400b800212441e78bef09260c6407586230d3a19d42fc842f01de1e0c1c4857b0e6e0154a14834101b60d8c1b385c10abe04141fb811f0869000e001800117de03ac31181710f060e242bd87370036002415193f30baa154c00c817d085e1a7433b800b079e076c017803f076e00f41b180f50a3e00d4a6385cf086a06c4042400b80022fbc00c817d0f0617542bd93f301d625a441685190986146c00580f5011e02c200cc0010f06018c2ea81710d7603ac00480190986131c28d926f01d22a1c61686ab012d006600c80010546154c3c185d50af64fcc004800304da05c435d8bef01d60e2400d803b007e1aac01e803900b219ac01a801d00fa47a200ec66b0d56019400e814c806b06acab08153006a021201fcb8d1812119c611403d9712022400640399512299c0ee8376803300043c1806317de1a5493082a30aa617542bd93f302e21aec07583890036038c06f809524de130c37680610076147c20684510e5203cc00c865901520d0c42a8a8680072fb40008bef01d6188c3c183890af61cdc00d94bd00061ee4591802901de038c0e093f30baa018c9c5926f02fa10bc34e82030cee095c09f802f01ea0f3c05880b7021e11ec70d4029800205c435d878317de03ac1c4801b001200a41db839f006e19ac0128039092210bc1278fc520724e6c813808d04ba1ab4802403981e2114404a88991f8900de1c480010f0600a41db839f06c61ee45f780eb0036124c06180f108a2147c28c80950032226416d84e91f8900a60008783297a2fbc0758623071215ec39b83ab0052124c06180f10a3207ec010c02f00421c1a014c00101d635cc3c194bd17de188c1c487370cd600a4248842f0d3a19dc33a802f079e413c01580db110a001c3378fca8057170425b40298cd60eac0008bef01d6188c3c183890af61cdc9f985d501e207ec322802f004236cc042400380021e0ca5e8bef01d6188c1c4857b0e6e03a4076923100a6175401483ab005e008438385190a3619ac1a18309000500a602983b7073e00a4335814b002a))) (q (ReplayFast.packedGroup 3 0x5c57e400f801a002c003801b00122e6463289a1006500365f680090016006c5c486091831002e0058bed0016001c93080010136006c0048b89185a2c442ba810880174984000809b0922001c00d80090d76002c356801d014a003c5bc8bdd1aa60e6400680d3029e0c34573877300b1003e1368775097a078457e400b80362e64000849101361aec00486ad003a001c9308b230aea000c0de815101a6002c0a48011013e270c27288d10cfe08f411f921b07ce067c62b8c6b077235bc00740118002026c63e400b81a6017c63e40078006006c0048001000e0524005809b00222e6c63f81bd01a6017a008c0090036) (q (ReplayFast.packedGroup 2 0x4466c82af100a0812008d12916be0e8c3c0943103b603d479e8cf9040e1b92002c007001e1a3c1c0800904da003400d8001002236d446387fd2802001405687b90026116c352940b07322bf2009c57115fa04245bc4011801e0024001801b002218240574011800e0024007826d0036000489486090882) (ReplayFast.packedGroup 1 0x4801b000e002c007826d000a00045e18d3b0eea12f2000c00122520014003800f0d1e0024136800d0006002c34f801b17862d7c0e283990aea)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok35865 : (runProg 6 (evenMask 217) (s35865,get4 s35865 0) p35865).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H4_R1_H3_R1_H4_R1.H1 := by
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
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z319 := (m.upC 6 0 [2, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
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
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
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
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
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
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z571 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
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
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z685 := (m.upC 13 0 [15, 5, 29] (by decide))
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
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z769 := (m.upC 14 1 [10, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z802 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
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
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z942 := (m.upC 18 0 [19, 22, 2] (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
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
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1056 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1112 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1120 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1171 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1260 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1261 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1326 := (m.upC 25 0 [29, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1332 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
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
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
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
  have Z1415 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1427 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1434 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1438 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1439 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
  have Z1471 := (m.upC 28 0 [29, 12] (by decide))
  have Z1472 := (m.upC 28 0 [29, 60] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
  have Z1475 := (m.upC 28 0 [30, 12] (by decide))
  have Z1476 := (m.upC 28 0 [30, 60] (by decide))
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
  have Z1497 := (m.upC 28 1 [20, 60] (by decide))
  have Z1498 := (m.upC 28 1 [12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1567 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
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
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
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
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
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
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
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
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2000 := (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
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
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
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
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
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
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2305 := (m.upC 44 0 [46, 12] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2309 := (m.upC 44 0 [36, 60] (by decide))
  have Z2310 := (m.upC 44 0 [36, 12] (by decide))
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
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2445 := (m.upC 47 0 [46, 63, 15] (by decide))
  have Z2451 := (m.upC 47 0 [45, 63, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
  have Z2494 := (m.upC 48 0 [49, 16] (by decide))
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
  have Z2644 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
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
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2737 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2738 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2747 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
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
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2803 := (m.upC 54 0 [52, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2842 := (m.upC 55 0 [54, 53, 63] (by decide))
  have Z2845 := (m.upC 55 0 [54, 51, 63] (by decide))
  have Z2851 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2863 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2901 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2969 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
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
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3021 := (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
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
  have Z3158 := (m.sepC 61 (by decide))
  have Z3169 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3216 := (m.upC 62 0 [63, 58, 54] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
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
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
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
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4051 := (m.poolC true [11, 13] [32] 0 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4055 := (m.poolC true [11, 14] [32] 0 0 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4071 := (m.poolC true [11, 25] [32] 0 0 (by decide))
  have Z4075 := (m.poolC true [11, 26] [32] 0 0 (by decide))
  have Z4083 := (m.poolC true [11, 35] [32] 0 0 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4087 := (m.poolC true [11, 37] [32] 0 0 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4095 := (m.poolC true [11, 41] [32] 0 0 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4099 := (m.poolC true [11, 42] [32] 0 0 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4110 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4111 := (m.poolC true [11, 59] [32] 0 0 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4115 := (m.poolC true [11, 61] [32] 0 0 (by decide))
  have Z4118 := (m.poolC true [11, 62] [16] 1 0 (by decide))
  have Z4119 := (m.poolC true [11, 62] [32] 0 0 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4135 := (m.poolC true [13, 22] [32] 0 0 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4139 := (m.poolC true [13, 25] [32] 0 0 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4143 := (m.poolC true [13, 26] [32] 0 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4163 := (m.poolC true [13, 41] [32] 0 0 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4167 := (m.poolC true [13, 42] [32] 0 0 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4171 := (m.poolC true [13, 47] [32] 0 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4179 := (m.poolC true [13, 59] [32] 0 0 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4183 := (m.poolC true [13, 61] [32] 0 0 (by decide))
  have Z4187 := (m.poolC true [13, 62] [32] 0 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4191 := (m.poolC true [14, 19] [32] 0 0 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4195 := (m.poolC true [14, 21] [32] 0 0 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4203 := (m.poolC true [14, 25] [32] 0 0 (by decide))
  have Z4207 := (m.poolC true [14, 26] [32] 0 0 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4219 := (m.poolC true [14, 37] [32] 0 0 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4228 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4235 := (m.poolC true [14, 47] [32] 0 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4241 := (m.poolC true [14, 59] [16] 0 0 (by decide))
  have Z4242 := (m.poolC true [14, 59] [16] 1 0 (by decide))
  have Z4243 := (m.poolC true [14, 59] [32] 0 0 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4251 := (m.poolC true [14, 62] [32] 0 0 (by decide))
  have Z4253 := (m.poolC true [19, 21] [16] 0 0 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4273 := (m.poolC true [19, 35] [16] 0 0 (by decide))
  have Z4275 := (m.poolC true [19, 35] [32] 0 0 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4277 := (m.poolC true [19, 37] [16] 0 0 (by decide))
  have Z4280 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4285 := (m.poolC true [19, 41] [16] 0 0 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4302 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [19, 62] [16] 1 0 (by decide))
  have Z4311 := (m.poolC true [19, 62] [32] 0 0 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4323 := (m.poolC true [21, 26] [32] 0 0 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4343 := (m.poolC true [21, 41] [32] 0 0 (by decide))
  have Z4349 := (m.poolC true [21, 47] [16] 0 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4357 := (m.poolC true [21, 59] [16] 0 0 (by decide))
  have Z4359 := (m.poolC true [21, 59] [32] 0 0 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4367 := (m.poolC true [21, 62] [32] 0 0 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4371 := (m.poolC true [22, 25] [32] 0 0 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4395 := (m.poolC true [22, 41] [32] 0 0 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4410 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4411 := (m.poolC true [22, 59] [32] 0 0 (by decide))
  have Z4415 := (m.poolC true [22, 61] [32] 0 0 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4431 := (m.poolC true [25, 35] [32] 0 0 (by decide))
  have Z4436 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4443 := (m.poolC true [25, 41] [32] 0 0 (by decide))
  have Z4444 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4447 := (m.poolC true [25, 42] [32] 0 0 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4458 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4459 := (m.poolC true [25, 59] [32] 0 0 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4463 := (m.poolC true [25, 61] [32] 0 0 (by decide))
  have Z4467 := (m.poolC true [25, 62] [32] 0 0 (by decide))
  have Z4475 := (m.poolC true [26, 35] [32] 0 0 (by decide))
  have Z4479 := (m.poolC true [26, 37] [32] 0 0 (by decide))
  have Z4487 := (m.poolC true [26, 41] [32] 0 0 (by decide))
  have Z4495 := (m.poolC true [26, 47] [32] 0 0 (by decide))
  have Z4502 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4503 := (m.poolC true [26, 59] [32] 0 0 (by decide))
  have Z4504 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4507 := (m.poolC true [26, 61] [32] 0 0 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4511 := (m.poolC true [26, 62] [32] 0 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4578 := (m.poolC true [35, 59] [16] 1 0 (by decide))
  have Z4580 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4599 := (m.poolC true [37, 42] [32] 0 0 (by decide))
  have Z4603 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4611 := (m.poolC true [37, 59] [32] 0 0 (by decide))
  have Z4612 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4614 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4615 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4619 := (m.poolC true [37, 62] [32] 0 0 (by decide))
  have Z4620 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4655 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4662 := (m.poolC true [41, 59] [16] 1 0 (by decide))
  have Z4663 := (m.poolC true [41, 59] [32] 0 0 (by decide))
  have Z4664 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4667 := (m.poolC true [41, 61] [32] 0 0 (by decide))
  have Z4671 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4682 := (m.poolC true [42, 59] [16] 1 0 (by decide))
  have Z4683 := (m.poolC true [42, 59] [32] 0 0 (by decide))
  have Z4684 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4687 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4691 := (m.poolC true [42, 62] [32] 0 0 (by decide))
  have Z4698 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4699 := (m.poolC true [47, 59] [32] 0 0 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4703 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4707 := (m.poolC true [47, 62] [32] 0 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4723 := (m.poolC true [59, 61] [32] 0 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [59, 62] [16] 1 0 (by decide))
  have Z4727 := (m.poolC true [59, 62] [32] 0 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [32] 0 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5890 := (m.poolC false [10] [12, 60] 0 1 (by decide))
  have Z5902 := (m.poolC false [18] [12, 60] 0 1 (by decide))
  have Z5926 := (m.poolC false [43] [12, 60] 0 1 (by decide))
  have Z5935 := (m.poolC false [53] [12, 60] 1 0 (by decide))
  have Z5942 := (m.poolC false [57] [12, 60] 0 1 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [60] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 10] [12] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 15] [12] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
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
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 43] [12] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 43] [60] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6106 := (m.poolC false [6, 10] [12] 1 0 (by decide))
  have Z6110 := (m.poolC false [6, 15] [12] 1 0 (by decide))
  have Z6112 := (m.poolC false [6, 15] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6126 := (m.poolC false [6, 27] [12] 1 0 (by decide))
  have Z6131 := (m.poolC false [6, 33] [60] 0 0 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 39] [60] 0 1 (by decide))
  have Z6142 := (m.poolC false [6, 43] [12] 1 0 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6170 := (m.poolC false [9, 10] [12] 1 0 (by decide))
  have Z6174 := (m.poolC false [9, 15] [12] 1 0 (by decide))
  have Z6176 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6195 := (m.poolC false [9, 33] [60] 0 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [9, 39] [12] 1 0 (by decide))
  have Z6204 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6205 := (m.poolC false [9, 43] [12] 0 0 (by decide))
  have Z6206 := (m.poolC false [9, 43] [12] 1 0 (by decide))
  have Z6208 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [9, 53] [12] 1 0 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6218 := (m.poolC false [9, 54] [12] 1 0 (by decide))
  have Z6220 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6230 := (m.poolC false [9, 63] [12] 1 0 (by decide))
  have Z6232 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6234 := (m.poolC false [10, 15] [12] 1 0 (by decide))
  have Z6236 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6254 := (m.poolC false [10, 33] [12] 1 0 (by decide))
  have Z6258 := (m.poolC false [10, 34] [12] 1 0 (by decide))
  have Z6264 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6265 := (m.poolC false [10, 43] [12] 0 0 (by decide))
  have Z6266 := (m.poolC false [10, 43] [12] 1 0 (by decide))
  have Z6268 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6274 := (m.poolC false [10, 53] [12] 1 0 (by decide))
  have Z6278 := (m.poolC false [10, 54] [12] 1 0 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [12] 1 0 (by decide))
  have Z6295 := (m.poolC false [15, 17] [60] 0 0 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6298 := (m.poolC false [15, 18] [12] 1 0 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6306 := (m.poolC false [15, 27] [12] 1 0 (by decide))
  have Z6308 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6309 := (m.poolC false [15, 33] [12] 0 0 (by decide))
  have Z6310 := (m.poolC false [15, 33] [12] 1 0 (by decide))
  have Z6311 := (m.poolC false [15, 33] [60] 0 0 (by decide))
  have Z6312 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6313 := (m.poolC false [15, 34] [12] 0 0 (by decide))
  have Z6314 := (m.poolC false [15, 34] [12] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 39] [12] 1 0 (by decide))
  have Z6320 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6321 := (m.poolC false [15, 43] [12] 0 0 (by decide))
  have Z6322 := (m.poolC false [15, 43] [12] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 51] [12] 1 0 (by decide))
  have Z6328 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6330 := (m.poolC false [15, 53] [12] 1 0 (by decide))
  have Z6332 := (m.poolC false [15, 53] [60] 0 1 (by decide))
  have Z6334 := (m.poolC false [15, 54] [12] 1 0 (by decide))
  have Z6336 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6338 := (m.poolC false [15, 57] [12] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 57] [60] 0 1 (by decide))
  have Z6341 := (m.poolC false [15, 58] [12] 0 0 (by decide))
  have Z6342 := (m.poolC false [15, 58] [12] 1 0 (by decide))
  have Z6343 := (m.poolC false [15, 58] [60] 0 0 (by decide))
  have Z6344 := (m.poolC false [15, 58] [60] 0 1 (by decide))
  have Z6346 := (m.poolC false [15, 63] [12] 1 0 (by decide))
  have Z6347 := (m.poolC false [15, 63] [60] 0 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6351 := (m.poolC false [17, 18] [60] 0 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6369 := (m.poolC false [17, 39] [12] 0 0 (by decide))
  have Z6370 := (m.poolC false [17, 39] [12] 1 0 (by decide))
  have Z6371 := (m.poolC false [17, 39] [60] 0 0 (by decide))
  have Z6372 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 43] [12] 1 0 (by decide))
  have Z6376 := (m.poolC false [17, 43] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 53] [60] 0 1 (by decide))
  have Z6385 := (m.poolC false [17, 54] [12] 0 0 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6387 := (m.poolC false [17, 54] [60] 0 0 (by decide))
  have Z6388 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 58] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 27] [12] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 39] [12] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 43] [12] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 53] [12] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6498 := (m.poolC false [27, 34] [12] 1 0 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [27, 39] [12] 1 0 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6506 := (m.poolC false [27, 43] [12] 1 0 (by decide))
  have Z6508 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6510 := (m.poolC false [27, 51] [12] 1 0 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [27, 53] [12] 1 0 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6517 := (m.poolC false [27, 54] [12] 0 0 (by decide))
  have Z6518 := (m.poolC false [27, 54] [12] 1 0 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6533 := (m.poolC false [33, 34] [12] 0 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [60] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6537 := (m.poolC false [33, 39] [12] 0 0 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6541 := (m.poolC false [33, 43] [12] 0 0 (by decide))
  have Z6542 := (m.poolC false [33, 43] [12] 1 0 (by decide))
  have Z6543 := (m.poolC false [33, 43] [60] 0 0 (by decide))
  have Z6544 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 53] [12] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6557 := (m.poolC false [33, 57] [12] 0 0 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6565 := (m.poolC false [33, 63] [12] 0 0 (by decide))
  have Z6566 := (m.poolC false [33, 63] [12] 1 0 (by decide))
  have Z6567 := (m.poolC false [33, 63] [60] 0 0 (by decide))
  have Z6568 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6569 := (m.poolC false [34, 39] [12] 0 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6573 := (m.poolC false [34, 43] [12] 0 0 (by decide))
  have Z6574 := (m.poolC false [34, 43] [12] 1 0 (by decide))
  have Z6576 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 53] [12] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 63] [12] 1 0 (by decide))
  have Z6599 := (m.poolC false [34, 63] [60] 0 0 (by decide))
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6601 := (m.poolC false [39, 43] [12] 0 0 (by decide))
  have Z6604 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [39, 53] [12] 1 0 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6628 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [43, 53] [12] 1 0 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6640 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6642 := (m.poolC false [43, 57] [12] 1 0 (by decide))
  have Z6644 := (m.poolC false [43, 57] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [43, 58] [60] 0 1 (by decide))
  have Z6650 := (m.poolC false [43, 63] [12] 1 0 (by decide))
  have Z6651 := (m.poolC false [43, 63] [60] 0 0 (by decide))
  have Z6652 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [51, 53] [12] 1 0 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6662 := (m.poolC false [51, 57] [12] 1 0 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6670 := (m.poolC false [51, 63] [12] 1 0 (by decide))
  have Z6672 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [53, 54] [12] 1 0 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6678 := (m.poolC false [53, 57] [12] 1 0 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6681 := (m.poolC false [53, 58] [12] 0 0 (by decide))
  have Z6682 := (m.poolC false [53, 58] [12] 1 0 (by decide))
  have Z6683 := (m.poolC false [53, 58] [60] 0 0 (by decide))
  have Z6684 := (m.poolC false [53, 58] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [53, 63] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6693 := (m.poolC false [54, 58] [12] 0 0 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [54, 63] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6706 := (m.poolC false [57, 63] [12] 1 0 (by decide))
  have Z6708 := (m.poolC false [57, 63] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 63] [60] 0 1 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 10, 53] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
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
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 54, 58] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 58] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 58] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 53, 57] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 54, 58] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 58, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 58] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [10, 15, 53] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [10, 15, 54] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 15, 58] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [10, 17, 53] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [10, 18, 53] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [10, 27, 53] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [10, 39, 54] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [10, 53, 63] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [10, 54, 58] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 53] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 58] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 58] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 58] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 58] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 39, 58] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 43, 53] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 43, 58] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 51, 58] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 53, 57] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 53, 58] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 54, 58] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 57, 58] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 58, 63] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 54, 58] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 53, 54] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 54, 58] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 63] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [27, 54, 58] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 54, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 58, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 51, 58] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 53, 58] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [39, 54, 58] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [43, 53, 58] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [43, 54, 58] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [43, 54, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [53, 54, 57] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [54, 58, 63] [] 0 0 (by decide))
  intro h39 h40 h44 h56 h60 h72 h80 h88 h96 h103 h120 h124
  have u39 := posOk (f:=f) (i:=39) ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mpr h39)
  have u40 := negOk (f:=f) (i:=40) (fun eq => h40 ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := posOk (f:=f) (i:=72) ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mpr h72)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u8 := (R u72 Z353 72)
  have u24 := (R u88 Z1201 88)
  have u87 := (R u96 (R u88 (R u72 Z1235 72) 88) 96)
  have u86 := (R u96 (R u88 (R u72 Z1241 72) 88) 96)
  have u84 := (R u96 (R u88 (R u72 Z1244 72) 88) 96)
  have u29 := Z1466
  have u93 := Z1467
  have u32 := (R u96 Z1606 96)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have good : Claims4 f s35865 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3534,(R Z6865 u44 44),(R u1 Z3 1)⟩,⟨(R Z773 u80 80),Z4599,Z7833,(R Z773 u80 80)⟩,⟨Z1821,(R Z5353 u84 84),Z1821,Z1821⟩,⟨(R u113 Z2519 113),Z6212,(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨Z161,Z3760,(R Z7268 u40 40),Z161⟩,⟨(R Z1119 u24 24),(R Z4942 u84 84),(R Z1119 u24 24),(R Z1119 u24 24)⟩,⟨(R (R u39 Z1998 39) u40 40),(R Z5511 u87 87),(R (R u39 Z1998 39) u40 40),(R (R u39 Z1998 39) u40 40)⟩,⟨(R u56 Z2736 56),Z6362,(R u56 Z2736 56),(R u56 Z2736 56)⟩⟩,⟨⟨(R u65 Z441 65),Z4115,(R Z7455 u80 80),(R u65 Z441 65)⟩,⟨Z1386,Z5072,Z1386,Z1386⟩,⟨Z2236,Z5693,Z2236,Z2236⟩,⟨(R Z2993 u124 124),Z6548,(R Z2993 u124 124),(R Z2993 u124 124)⟩⟩,⟨⟨Z561,(R (R (R Z4302 u60 60) u84 84) u124 124),Z7582,Z561⟩,⟨(R u29 Z1509 29),(R Z5196 u84 84),(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u109 Z2361 109),Z5980,(R u109 Z2361 109),(R u109 Z2361 109)⟩,⟨(R u96 Z3300 96),Z6688,(R u96 Z3300 96),(R u96 Z3300 96)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3589,(R Z6951 u40 40),(R u65 Z32 65)⟩,⟨(R u113 (R u65 Z872 65) 113),(R (R Z4682 u60 60) u124 124),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1856,(R (R (R Z5405 u60 60) u84 84) u124 124),Z1856,Z1856⟩,⟨(R u113 Z2552 113),(R Z6265 u44 44),(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨(R u65 Z221 65),Z3830,(R Z7312 u40 40),(R u65 Z221 65)⟩,⟨(R u93 Z1286 93),(R Z4967 u87 87),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z2133,(R Z5552 u87 87),Z2133,Z2133⟩,⟨(R Z2785 u86 86),Z6388,(R Z2785 u86 86),(R Z2785 u86 86)⟩⟩,⟨⟨Z489,Z4156,(R Z7477 u80 80),Z489⟩,⟨Z1409,(R Z5097 u86 86),Z1409,Z1409⟩,⟨(R Z2289 u124 124),Z5782,(R Z2289 u124 124),(R Z2289 u124 124)⟩,⟨Z3043,Z6578,Z3043,Z3043⟩⟩,⟨⟨(R Z589 u44 44),(R (R (R Z4357 u60 60) u86 86) u124 124),(R Z7707 u40 40),(R Z589 u44 44)⟩,⟨(R u96 (R u93 Z1582 93) 96),(R Z5226 u87 87),(R u96 (R u93 Z1582 93) 96),(R u96 (R u93 Z1582 93) 96)⟩,⟨(R u45 Z2398 45),Z6016,(R u45 Z2398 45),(R u45 Z2398 45)⟩,⟨Z3351,(R Z6764 u80 80),Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3651,(R Z7076 u80 80),(R u65 Z65 65)⟩,⟨Z942,(R (R Z4724 u60 60) u124 124),Z942,Z942⟩,⟨(R u45 (R u39 Z1873 39) 45),(R (R Z5429 u86 86) u87 87),(R u45 (R u39 Z1873 39) 45),(R u45 (R u39 Z1873 39) 45)⟩,⟨(R u49 Z2590 49),(R Z6308 u80 80),(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨(R u72 Z286 72),Z3874,(R Z7398 u80 80),(R u72 Z286 72)⟩,⟨Z1332,Z5001,Z1332,Z1332⟩,⟨Z2175,(R (R (R Z5584 u60 60) u87 87) u124 124),Z2175,Z2175⟩,⟨(R u56 Z2841 56),Z6436,(R u56 Z2841 56),(R u56 Z2841 56)⟩⟩,⟨⟨Z508,(R Z4192 u84 84),Z7497,Z508⟩,⟨(R u96 Z1451 96),Z5122,(R u96 Z1451 96),(R u96 Z1451 96)⟩,⟨(R u45 Z2312 45),Z5841,(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨Z3169,(R Z6616 u40 40),Z3169,Z3169⟩⟩,⟨⟨Z618,Z4431,(R Z7753 u44 44),Z618⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5280,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨Z2466,Z6082,Z2466,Z2466⟩,⟨Z3430,(R Z6789 u80 80),Z3430,Z3430⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3715,(R (R Z7195 u44 44) u80 80),(R u1 Z102 1)⟩,⟨Z999,(R (R Z4918 u60 60) u124 124),Z999,Z999⟩,⟨Z1961,(R Z5475 u86 86),Z1961,Z1961⟩,⟨(R Z2652 u60 60),(R Z6334 u80 80),(R Z2652 u60 60),(R Z2652 u60 60)⟩⟩,⟨⟨(R u72 Z383 72),Z4056,(R (R Z7436 u40 40) u80 80),(R u72 Z383 72)⟩,⟨Z1357,Z5049,Z1357,Z1357⟩,⟨Z2207,Z5636,Z2207,Z2207⟩,⟨(R u113 Z2934 113),Z6520,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨Z539,(R (R Z4243 u60 60) u124 124),(R Z7542 u40 40),Z539⟩,⟨(R u93 Z1488 93),Z5163,(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨Z2329,Z5902,Z2329,Z2329⟩,⟨Z3235,Z6656,Z3235,Z3235⟩⟩,⟨⟨Z696,(R (R Z4502 u60 60) u124 124),(R (R Z7798 u40 40) u44 44),Z696⟩,⟨Z1756,(R (R Z5314 u84 84) u86 86),Z1756,Z1756⟩,⟨(R u49 Z2497 49),Z6168,(R u49 Z2497 49),(R u49 Z2497 49)⟩,⟨Z3470,(R Z6832 u44 44),Z3470,Z3470⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3540,Z6874,(R u65 Z20 65)⟩,⟨Z781,Z4614,Z7844,Z781⟩,⟨(R (R Z1840 u40 40) u44 44),(R Z5362 u84 84),(R (R Z1840 u40 40) u44 44),(R (R Z1840 u40 40) u44 44)⟩,⟨(R u49 Z2524 49),Z6220,(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨Z165,Z3765,Z7285,Z165⟩,⟨Z1165,(R Z4951 u84 84),Z1165,Z1165⟩,⟨(R (R u39 Z2002 39) u40 40),(R Z5519 u87 87),(R (R u39 Z2002 39) u40 40),(R (R u39 Z2002 39) u40 40)⟩,⟨Z2743,(R Z6369 u40 40),Z2743,Z2743⟩⟩,⟨⟨Z459,Z4124,(R (R Z7462 u40 40) u80 80),Z459⟩,⟨Z1391,(R Z5076 u84 84),Z1391,Z1391⟩,⟨Z2240,(R (R Z5699 u60 60) u124 124),Z2240,Z2240⟩,⟨Z2997,Z6557,Z2997,Z2997⟩⟩,⟨⟨Z565,(R Z4310 u84 84),(R Z7607 u40 40),Z565⟩,⟨(R u96 (R u93 Z1530 93) 96),(R (R (R Z5205 u60 60) u84 84) u124 124),(R u96 (R u93 Z1530 93) 96),(R u96 (R u93 Z1530 93) 96)⟩,⟨(R u109 Z2365 109),Z5992,(R u109 Z2365 109),(R u109 Z2365 109)⟩,⟨Z3318,Z6700,Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3596,(R Z7010 u40 40),(R u1 Z37 1)⟩,⟨Z894,Z4691,Z894,Z894⟩,⟨Z1860,(R Z5411 u84 84),Z1860,Z1860⟩,⟨(R u113 Z2556 113),Z6272,(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨(R u65 Z233 65),Z3843,(R Z7345 u40 40),(R u65 Z233 65)⟩,⟨Z1304,(R Z4978 u87 87),Z1304,Z1304⟩,⟨Z2156,(R Z5557 u87 87),Z2156,Z2156⟩,⟨(R u56 (R u39 Z2795 39) 56),Z6406,(R u56 (R u39 Z2795 39) 56),(R u56 (R u39 Z2795 39) 56)⟩⟩,⟨⟨Z496,Z4167,(R Z7481 u80 80),Z496⟩,⟨Z1413,(R Z5103 u87 87),Z1413,Z1413⟩,⟨(R Z2293 u124 124),(R (R Z5799 u60 60) u124 124),(R Z2293 u124 124),(R Z2293 u124 124)⟩,⟨(R Z3048 u124 124),Z6588,(R Z3048 u124 124),(R Z3048 u124 124)⟩⟩,⟨⟨Z599,(R Z4364 u86 86),Z7724,Z599⟩,⟨(R u93 Z1595 93),Z5238,(R u93 Z1595 93),(R u93 Z1595 93)⟩,⟨(R u109 Z2420 109),Z6024,(R u109 Z2420 109),(R u109 Z2420 109)⟩,⟨Z3357,Z6773,Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3674,(R Z7148 u40 40),(R u65 Z69 65)⟩,⟨Z960,Z4730,Z960,Z960⟩,⟨(R Z1920 u103 103),(R Z5437 u86 86),(R Z1920 u103 103),(R Z1920 u103 103)⟩,⟨(R u113 Z2604 113),(R Z6312 u80 80),(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨Z300,Z3878,(R Z7406 u80 80),Z300⟩,⟨Z1337,Z5022,Z1337,Z1337⟩,⟨Z2179,Z5593,Z2179,Z2179⟩,⟨(R u56 (R Z2862 u24 24) 56),Z6498,(R u56 (R Z2862 u24 24) 56),(R u56 (R Z2862 u24 24) 56)⟩⟩,⟨⟨Z512,Z4202,Z7517,Z512⟩,⟨(R u29 Z1471 29),Z5129,(R u29 Z1471 29),(R u29 Z1471 29)⟩,⟨(R u109 Z2316 109),Z5852,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z3183,(R Z6630 u44 44),Z3183,Z3183⟩⟩,⟨⟨(R u45 (R u29 Z638 29) 45),Z4444,Z7761,(R u45 (R u29 Z638 29) 45)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R (R Z5295 u60 60) u124 124),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨Z2473,(R Z6112 u80 80),Z2473,Z2473⟩,⟨Z3451,(R Z6798 u40 40),Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3721,(R Z7201 u80 80),(R u65 Z116 65)⟩,⟨Z1009,(R Z4922 u86 86),Z1009,Z1009⟩,⟨Z1967,(R Z5488 u86 86),Z1967,Z1967⟩,⟨(R (R Z2678 u84 84) u124 124),(R Z6341 u80 80),(R (R Z2678 u84 84) u124 124),(R (R Z2678 u84 84) u124 124)⟩⟩,⟨⟨(R u88 (R u72 Z391 72) 88),Z4083,(R Z7440 u80 80),(R u88 (R u72 Z391 72) 88)⟩,⟨Z1362,Z5056,Z1362,Z1362⟩,⟨(R Z2212 u44 44),Z5645,(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨Z2965,Z6533,Z2965,Z2965⟩⟩,⟨⟨Z544,(R (R Z4253 u84 84) u86 86),(R Z7546 u44 44),Z544⟩,⟨(R u93 Z1492 93),Z5177,(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u45 Z2333 45),Z5954,(R u45 Z2333 45),(R u45 Z2333 45)⟩,⟨Z3258,Z6664,Z3258,Z3258⟩⟩,⟨⟨(R Z719 u80 80),Z4507,(R Z7804 u40 40),(R Z719 u80 80)⟩,⟨Z1762,(R (R Z5321 u84 84) u86 86),Z1762,Z1762⟩,⟨(R u113 Z2507 113),Z6180,(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3493,Z6838,Z3493,Z3493⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3566,Z6879,(R u65 Z24 65)⟩,⟨(R Z799 u8 8),Z4620,(R Z799 u8 8),(R Z799 u8 8)⟩,⟨Z1848,(R Z5380 u84 84),Z1848,Z1848⟩,⟨(R u49 Z2528 49),(R Z6234 u80 80),(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨(R u72 Z174 72),Z3793,(R Z7296 u80 80),(R u72 Z174 72)⟩,⟨(R Z1171 u24 24),(R Z4956 u86 86),(R Z1171 u24 24),(R Z1171 u24 24)⟩,⟨(R u72 Z2071 72),(R Z5526 u87 87),(R u72 Z2071 72),(R u72 Z2071 72)⟩,⟨(R u56 Z2750 56),(R Z6374 u44 44),(R u56 Z2750 56),(R u56 Z2750 56)⟩⟩,⟨⟨Z472,(R Z4134 u87 87),(R (R Z7467 u40 40) u80 80),Z472⟩,⟨Z1395,(R (R (R Z5085 u60 60) u84 84) u124 124),Z1395,Z1395⟩,⟨Z2272,(R (R Z5706 u60 60) u124 124),Z2272,Z2272⟩,⟨Z3015,Z6566,Z3015,Z3015⟩⟩,⟨⟨Z570,(R Z4322 u86 86),Z7622,Z570⟩,⟨Z1553,(R Z5213 u86 86),Z1553,Z1553⟩,⟨(R u45 (R u39 Z2384 39) 45),(R Z6000 u40 40),(R u45 (R u39 Z2384 39) 45),(R u45 (R u39 Z2384 39) 45)⟩,⟨Z3325,Z6712,Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3633,Z7022,(R u1 Z41 1)⟩,⟨Z929,Z4702,Z929,Z929⟩,⟨Z1864,(R (R Z5418 u86 86) u87 87),Z1864,Z1864⟩,⟨(R u49 Z2576 49),Z6288,(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨Z264,Z3854,(R Z7373 u40 40),Z264⟩,⟨Z1321,Z4985,Z1321,Z1321⟩,⟨(R Z2160 u44 44),(R Z5570 u87 87),(R Z2160 u44 44),(R Z2160 u44 44)⟩,⟨(R u39 Z2803 39),(R Z6418 u40 40),(R u39 Z2803 39),(R u39 Z2803 39)⟩⟩,⟨⟨Z500,(R (R Z4179 u60 60) u124 124),(R Z7486 u80 80),Z500⟩,⟨Z1427,(R Z5110 u87 87),Z1427,Z1427⟩,⟨(R u45 Z2299 45),Z5806,(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨Z3105,Z6599,Z3105,Z3105⟩⟩,⟨⟨Z606,(R Z4371 u87 87),(R Z7733 u40 40),Z606⟩,⟨(R u96 (R u88 Z1643 88) 96),Z5245,(R u96 (R u88 Z1643 88) 96),(R u96 (R u88 Z1643 88) 96)⟩,⟨Z2445,Z6046,Z2445,Z2445⟩,⟨Z3382,(R Z6780 u80 80),Z3382,Z3382⟩⟩⟩,⟨⟨⟨Z88,Z3682,Z7168,Z88⟩,⟨(R (R Z985 u84 84) u87 87),(R Z4905 u84 84),(R (R Z985 u84 84) u87 87),(R (R Z985 u84 84) u87 87)⟩,⟨(R Z1945 u40 40),(R Z5445 u86 86),(R Z1945 u40 40),(R Z1945 u40 40)⟩,⟨(R u113 Z2614 113),(R (R Z6318 u40 40) u80 80),(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨(R u39 Z319 39),Z3882,(R Z7412 u80 80),(R u39 Z319 39)⟩,⟨Z1345,Z5028,Z1345,Z1345⟩,⟨Z2185,Z5615,Z2185,Z2185⟩,⟨(R u56 (R (R Z2866 u24 24) u40 40) 56),(R Z6506 u44 44),(R u56 (R (R Z2866 u24 24) u40 40) 56),(R u56 (R (R Z2866 u24 24) u40 40) 56)⟩⟩,⟨⟨Z522,Z4219,(R Z7524 u44 44),Z522⟩,⟨(R u29 Z1475 29),(R (R Z5135 u60 60) u124 124),(R u29 Z1475 29),(R u29 Z1475 29)⟩,⟨(R u109 Z2320 109),(R (R Z5860 u60 60) u124 124),(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z3206,(R Z6640 u44 44),Z3206,Z3206⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),(R (R Z4459 u60 60) u124 124),(R Z7772 u40 40),(R u109 (R u93 Z664 93) 109)⟩,⟨Z1734,(R (R Z5300 u60 60) u124 124),Z1734,Z1734⟩,⟨(R Z2484 u80 80),(R Z6138 u40 40),(R Z2484 u80 80),(R Z2484 u80 80)⟩,⟨Z3456,Z6805,Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3735,(R Z7241 u44 44),(R u65 Z126 65)⟩,⟨(R u29 Z1057 29),Z4930,(R u29 Z1057 29),(R u29 Z1057 29)⟩,⟨Z1973,(R Z5497 u86 86),Z1973,Z1973⟩,⟨(R u49 Z2682 49),(R Z6346 u80 80),(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨(R (R u72 Z401 72) u80 80),Z4095,(R (R Z7445 u40 40) u80 80),(R (R u72 Z401 72) u80 80)⟩,⟨Z1375,Z5060,Z1375,Z1375⟩,⟨Z2218,(R (R Z5669 u60 60) u124 124),Z2218,Z2218⟩,⟨(R Z2970 u60 60),(R Z6537 u40 40),(R Z2970 u60 60),(R Z2970 u60 60)⟩⟩,⟨⟨Z548,(R (R Z4260 u84 84) u87 87),Z7556,Z548⟩,⟨(R u93 Z1497 93),(R (R Z5184 u60 60) u124 124),(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u45 Z2337 45),Z5964,(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨Z3263,Z6674,Z3263,Z3263⟩⟩,⟨⟨Z724,Z4564,(R Z7810 u40 40),Z724⟩,⟨Z1789,(R (R Z5335 u84 84) u87 87),Z1789,Z1789⟩,⟨(R u113 Z2511 113),Z6196,(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3503,(R Z6849 u44 44),Z3503,Z3503⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3577,(R Z6941 u80 80),(R u65 Z28 65)⟩,⟨(R u49 (R u1 Z846 1) 49),(R (R Z4663 u60 60) u124 124),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1852,(R (R (R Z5387 u60 60) u84 84) u124 124),Z1852,Z1852⟩,⟨(R u49 Z2532 49),Z6252,(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨(R u72 Z185 72),Z3823,(R Z7302 u80 80),(R u72 Z185 72)⟩,⟨(R u29 Z1255 29),(R Z4961 u86 86),(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨(R u45 Z2084 45),(R Z5542 u87 87),(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨(R Z2781 u120 120),Z6384,(R Z2781 u120 120),(R Z2781 u120 120)⟩⟩,⟨⟨Z483,Z4140,(R (R Z7472 u44 44) u80 80),Z483⟩,⟨Z1404,(R Z5089 u86 86),Z1404,Z1404⟩,⟨Z2279,(R (R Z5771 u60 60) u124 124),Z2279,Z2279⟩,⟨Z3025,(R Z6572 u40 40),Z3025,Z3025⟩⟩,⟨⟨Z577,(R Z4336 u86 86),Z7628,Z577⟩,⟨(R u29 Z1567 29),(R (R (R Z5219 u60 60) u86 86) u124 124),(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u45 Z2394 45),Z6008,(R u45 Z2394 45),(R u45 Z2394 45)⟩,⟨Z3333,Z6753,Z3333,Z3333⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3642,(R Z7053 u80 80),(R u1 Z45 1)⟩,⟨(R Z933 u84 84),Z4707,(R Z933 u84 84),(R Z933 u84 84)⟩,⟨Z1868,(R (R Z5424 u86 86) u87 87),Z1868,Z1868⟩,⟨(R u49 Z2586 49),(R Z6296 u80 80),(R u49 Z2586 49),(R u49 Z2586 49)⟩⟩,⟨⟨(R u72 Z275 72),Z3861,Z7384,(R u72 Z275 72)⟩,⟨Z1327,Z4996,Z1327,Z1327⟩,⟨Z2166,(R Z5576 u87 87),Z2166,Z2166⟩,⟨(R (R (R Z2836 u87 87) u103 103) u120 120),Z6426,(R (R (R Z2836 u87 87) u103 103) u120 120),(R (R (R Z2836 u87 87) u103 103) u120 120)⟩⟩,⟨⟨Z504,Z4187,(R Z7493 u40 40),Z504⟩,⟨(R (R Z1439 u32 32) u60 60),Z5115,(R (R Z1439 u32 32) u60 60),(R (R Z1439 u32 32) u60 60)⟩,⟨(R u45 Z2305 45),(R (R Z5814 u60 60) u124 124),(R u45 Z2305 45),(R u45 Z2305 45)⟩,⟨(R u109 (R u93 Z3147 93) 109),(R Z6606 u40 40),(R u109 (R u93 Z3147 93) 109),(R u109 (R u93 Z3147 93) 109)⟩⟩,⟨⟨(R Z613 u80 80),(R (R (R Z4410 u60 60) u87 87) u124 124),(R Z7743 u40 40),(R Z613 u80 80)⟩,⟨Z1659,Z5272,Z1659,Z1659⟩,⟨(R Z2458 u44 44),(R Z6074 u44 44),(R Z2458 u44 44),(R Z2458 u44 44)⟩,⟨Z3417,(R (R Z6785 u40 40) u80 80),Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3707,(R Z7180 u40 40),(R u1 Z92 1)⟩,⟨Z992,Z4909,Z992,Z992⟩,⟨Z1949,(R Z5452 u86 86),Z1949,Z1949⟩,⟨Z2626,(R Z6326 u80 80),Z2626,Z2626⟩⟩,⟨⟨(R u72 Z331 72),Z3886,(R Z7418 u80 80),(R u72 Z331 72)⟩,⟨Z1353,(R (R Z5044 u60 60) u124 124),Z1353,Z1353⟩,⟨Z2189,(R (R Z5622 u60 60) u124 124),Z2189,Z2189⟩,⟨(R u113 Z2921 113),Z6514,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨Z531,Z4235,Z7535,Z531⟩,⟨(R u93 Z1484 93),Z5158,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u109 Z2324 109),(R (R Z5867 u60 60) u124 124),(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z3211,(R Z6650 u44 44),Z3211,Z3211⟩⟩,⟨⟨Z686,Z4475,Z7788,Z686⟩,⟨Z1749,Z5306,Z1749,Z1749⟩,⟨(R u49 Z2490 49),Z6148,(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨Z3463,Z6812,Z3463,Z3463⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3741,(R Z7250 u44 44),(R u65 Z130 65)⟩,⟨Z1114,Z4935,Z1114,Z1114⟩,⟨(R u39 Z1989 39),(R Z5502 u86 86),(R u39 Z1989 39),(R u39 Z1989 39)⟩,⟨(R u113 Z2719 113),Z6351,(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨(R u1 Z421 1),(R (R Z4110 u60 60) u124 124),(R Z7451 u80 80),(R u1 Z421 1)⟩,⟨Z1382,Z5067,Z1382,Z1382⟩,⟨Z2223,(R (R Z5677 u60 60) u124 124),Z2223,Z2223⟩,⟨Z2989,(R Z6542 u44 44),Z2989,Z2989⟩⟩,⟨⟨Z556,(R Z4277 u84 84),Z7560,Z556⟩,⟨(R u29 Z1505 29),(R (R Z5191 u60 60) u124 124),(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u109 Z2357 109),(R Z5972 u80 80),(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨(R u56 Z3272 56),Z6681,(R u56 Z3272 56),(R u56 Z3272 56)⟩⟩,⟨⟨Z750,Z4584,(R Z7819 u44 44),Z750⟩,⟨(R Z1814 u103 103),(R Z5343 u84 84),(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨(R u113 Z2515 113),(R Z6205 u44 44),(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3528,(R Z6858 u40 40),Z3528,Z3528⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3536,Z6869,(R u1 Z5 1)⟩,⟨(R Z774 u80 80),Z4603,Z7835,(R Z774 u80 80)⟩,⟨Z1822,(R Z5357 u84 84),Z1822,Z1822⟩,⟨(R u113 Z2521 113),Z6214,(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨(R Z162 u8 8),Z3761,(R Z7271 u40 40),(R Z162 u8 8)⟩,⟨Z1120,(R Z4946 u84 84),Z1120,Z1120⟩,⟨(R (R u39 Z1999 39) u40 40),(R Z5512 u87 87),(R (R u39 Z1999 39) u40 40),(R (R u39 Z1999 39) u40 40)⟩,⟨(R u56 Z2737 56),Z6364,(R u56 Z2737 56),(R u56 Z2737 56)⟩⟩,⟨⟨(R u65 Z446 65),Z4118,(R Z7459 u80 80),(R u65 Z446 65)⟩,⟨Z1388,(R (R Z5073 u84 84) u86 86),Z1388,Z1388⟩,⟨Z2237,(R (R Z5695 u60 60) u124 124),Z2237,Z2237⟩,⟨(R Z2994 u124 124),Z6550,(R Z2994 u124 124),(R Z2994 u124 124)⟩⟩,⟨⟨Z562,(R (R (R Z4304 u60 60) u84 84) u124 124),Z7583,Z562⟩,⟨(R u29 Z1510 29),(R Z5198 u84 84),(R u29 Z1510 29),(R u29 Z1510 29)⟩,⟨(R u109 Z2362 109),Z5986,(R u109 Z2362 109),(R u109 Z2362 109)⟩,⟨(R u96 Z3306 96),Z6692,(R u96 Z3306 96),(R u96 Z3306 96)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3591,Z6955,(R u65 Z34 65)⟩,⟨(R u113 (R u65 Z875 65) 113),(R (R Z4683 u60 60) u124 124),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1857,(R Z5407 u84 84),Z1857,Z1857⟩,⟨(R u113 Z2553 113),(R Z6266 u44 44),(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨(R u65 Z226 65),Z3831,Z7315,(R u65 Z226 65)⟩,⟨(R u93 Z1287 93),(R Z4970 u87 87),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z2136,(R Z5553 u87 87),Z2136,Z2136⟩,⟨(R (R Z2786 u86 86) u120 120),Z6392,(R (R Z2786 u86 86) u120 120),(R (R Z2786 u86 86) u120 120)⟩⟩,⟨⟨Z491,Z4162,(R Z7478 u80 80),Z491⟩,⟨Z1410,(R (R (R Z5099 u60 60) u86 86) u124 124),Z1410,Z1410⟩,⟨Z2290,(R (R Z5786 u60 60) u124 124),Z2290,Z2290⟩,⟨Z3044,Z6580,Z3044,Z3044⟩⟩,⟨⟨Z593,(R (R (R Z4359 u60 60) u86 86) u124 124),(R Z7708 u40 40),Z593⟩,⟨(R u96 (R u93 Z1583 93) 96),(R Z5230 u87 87),(R u96 (R u93 Z1583 93) 96),(R u96 (R u93 Z1583 93) 96)⟩,⟨(R u109 Z2409 109),Z6018,(R u109 Z2409 109),(R u109 Z2409 109)⟩,⟨Z3352,Z6768,Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3652,(R Z7080 u80 80),(R u65 Z66 65)⟩,⟨Z943,(R (R Z4726 u60 60) u124 124),Z943,Z943⟩,⟨(R u45 (R u39 Z1886 39) 45),(R (R Z5430 u86 86) u87 87),(R u45 (R u39 Z1886 39) 45),(R u45 (R u39 Z1886 39) 45)⟩,⟨(R u49 Z2591 49),(R Z6309 u80 80),(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨(R u72 Z288 72),Z3875,(R Z7400 u80 80),(R u72 Z288 72)⟩,⟨Z1333,Z5012,Z1333,Z1333⟩,⟨Z2176,(R (R (R Z5585 u60 60) u87 87) u124 124),Z2176,Z2176⟩,⟨(R u56 Z2842 56),Z6440,(R u56 Z2842 56),(R u56 Z2842 56)⟩⟩,⟨⟨Z509,(R Z4194 u86 86),Z7500,Z509⟩,⟨(R (R Z1463 u84 84) u124 124),(R (R Z5124 u60 60) u124 124),(R (R Z1463 u84 84) u124 124),(R (R Z1463 u84 84) u124 124)⟩,⟨(R u109 Z2313 109),(R (R Z5844 u60 60) u124 124),(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z3179,(R Z6620 u40 40),Z3179,Z3179⟩⟩,⟨⟨(R u45 (R u29 Z628 29) 45),Z4436,Z7754,(R u45 (R u29 Z628 29) 45)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R (R Z5282 u60 60) u124 124),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨Z2467,Z6100,Z2467,Z2467⟩,⟨Z3432,(R Z6791 u80 80),Z3432,Z3432⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3716,(R Z7197 u80 80),(R u1 Z103 1)⟩,⟨Z1003,Z4919,Z1003,Z1003⟩,⟨Z1962,(R Z5476 u86 86),Z1962,Z1962⟩,⟨(R (R Z2675 u120 120) u124 124),(R Z6336 u80 80),(R (R Z2675 u120 120) u124 124),(R (R Z2675 u120 120) u124 124)⟩⟩,⟨⟨(R u88 (R u72 Z385 72) 88),(R Z4064 u86 86),(R (R Z7437 u44 44) u80 80),(R u88 (R u72 Z385 72) 88)⟩,⟨Z1358,Z5050,Z1358,Z1358⟩,⟨Z2209,Z5638,Z2209,Z2209⟩,⟨Z2946,Z6524,Z2946,Z2946⟩⟩,⟨⟨Z541,Z4246,(R Z7543 u40 40),Z541⟩,⟨(R u93 Z1489 93),Z5164,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u45 Z2330 45),(R Z5926 u44 44),(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨Z3237,Z6658,Z3237,Z3237⟩⟩,⟨⟨Z714,(R (R Z4503 u60 60) u124 124),(R (R Z7799 u40 40) u44 44),Z714⟩,⟨Z1759,(R (R Z5317 u84 84) u86 86),Z1759,Z1759⟩,⟨(R u49 Z2498 49),Z6170,(R u49 Z2498 49),(R u49 Z2498 49)⟩,⟨Z3471,Z6833,Z3471,Z3471⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3542,Z6875,(R u65 Z21 65)⟩,⟨Z784,Z4615,Z7845,Z784⟩,⟨Z1845,(R Z5373 u84 84),Z1845,Z1845⟩,⟨(R u49 Z2525 49),Z6224,(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨(R Z166 u8 8),Z3767,Z7286,(R Z166 u8 8)⟩,⟨Z1167,(R (R Z4952 u86 86) u87 87),Z1167,Z1167⟩,⟨(R u39 Z2003 39),(R Z5520 u87 87),(R u39 Z2003 39),(R u39 Z2003 39)⟩,⟨(R u56 Z2747 56),(R Z6370 u40 40),(R u56 Z2747 56),(R u56 Z2747 56)⟩⟩,⟨⟨Z462,(R Z4126 u84 84),(R (R Z7463 u40 40) u80 80),Z462⟩,⟨Z1392,(R Z5081 u84 84),Z1392,Z1392⟩,⟨Z2241,Z5700,Z2241,Z2241⟩,⟨(R Z2998 u124 124),Z6560,(R Z2998 u124 124),(R Z2998 u124 124)⟩⟩,⟨⟨Z566,(R Z4311 u84 84),(R Z7611 u40 40),Z566⟩,⟨(R u93 Z1532 93),(R Z5206 u84 84),(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨Z2381,Z5994,Z2381,Z2381⟩,⟨Z3319,Z6704,Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3613,(R Z7011 u40 40),(R u1 Z38 1)⟩,⟨Z906,(R (R Z4698 u60 60) u124 124),Z906,Z906⟩,⟨Z1861,(R (R (R Z5415 u60 60) u84 84) u124 124),Z1861,Z1861⟩,⟨(R u113 Z2557 113),Z6274,(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨Z244,Z3847,Z7348,Z244⟩,⟨Z1307,Z4979,Z1307,Z1307⟩,⟨(R Z2157 u44 44),(R Z5558 u87 87),(R Z2157 u44 44),(R Z2157 u44 44)⟩,⟨(R u56 Z2796 56),Z6408,(R u56 Z2796 56),(R u56 Z2796 56)⟩⟩,⟨⟨Z497,Z4168,(R Z7482 u80 80),Z497⟩,⟨Z1415,(R Z5106 u87 87),Z1415,Z1415⟩,⟨(R Z2294 u124 124),Z5800,(R Z2294 u124 124),(R Z2294 u124 124)⟩,⟨(R Z3049 u124 124),Z6592,(R Z3049 u124 124),(R Z3049 u124 124)⟩⟩,⟨⟨Z600,(R Z4367 u86 86),Z7725,Z600⟩,⟨(R u96 (R u88 Z1637 88) 96),Z5241,(R u96 (R u88 Z1637 88) 96),(R u96 (R u88 Z1637 88) 96)⟩,⟨(R u109 Z2421 109),Z6026,(R u109 Z2421 109),(R u109 Z2421 109)⟩,⟨Z3359,Z6774,Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3675,Z7159,(R u65 Z70 65)⟩,⟨Z962,Z4731,Z962,Z962⟩,⟨Z1924,(R Z5438 u86 86),Z1924,Z1924⟩,⟨(R u113 Z2605 113),(R Z6313 u80 80),(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨Z314,Z3879,(R Z7407 u80 80),Z314⟩,⟨Z1342,Z5023,Z1342,Z1342⟩,⟨Z2182,(R (R Z5595 u60 60) u124 124),Z2182,Z2182⟩,⟨(R u56 (R (R Z2863 u24 24) u40 40) 56),Z6500,(R u56 (R (R Z2863 u24 24) u40 40) 56),(R u56 (R (R Z2863 u24 24) u40 40) 56)⟩⟩,⟨⟨Z516,Z4203,Z7518,Z516⟩,⟨(R u29 Z1472 29),Z5131,(R u29 Z1472 29),(R u29 Z1472 29)⟩,⟨(R u109 Z2317 109),(R (R Z5854 u60 60) u124 124),(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨Z3195,(R Z6632 u44 44),Z3195,Z3195⟩⟩,⟨⟨(R u109 (R u93 Z654 93) 109),Z4447,(R (R Z7769 u40 40) u44 44),(R u109 (R u93 Z654 93) 109)⟩,⟨Z1712,Z5296,Z1712,Z1712⟩,⟨Z2475,Z6114,Z2475,Z2475⟩,⟨Z3452,(R Z6799 u44 44),Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3722,(R Z7207 u40 40),(R u65 Z117 65)⟩,⟨Z1042,(R Z4923 u87 87),Z1042,Z1042⟩,⟨Z1969,(R (R (R Z5491 u60 60) u86 86) u124 124),Z1969,Z1969⟩,⟨(R (R (R Z2679 u84 84) u120 120) u124 124),(R Z6342 u80 80),(R (R (R Z2679 u84 84) u120 120) u124 124),(R (R (R Z2679 u84 84) u120 120) u124 124)⟩⟩,⟨⟨(R u72 Z392 72),Z4084,(R Z7442 u80 80),(R u72 Z392 72)⟩,⟨Z1368,(R Z5057 u84 84),Z1368,Z1368⟩,⟨(R Z2213 u44 44),Z5646,(R Z2213 u44 44),(R Z2213 u44 44)⟩,⟨(R Z2967 u60 60),Z6534,(R Z2967 u60 60),(R Z2967 u60 60)⟩⟩,⟨⟨Z545,(R (R Z4254 u84 84) u86 86),(R Z7547 u44 44),Z545⟩,⟨(R u93 Z1493 93),(R (R Z5180 u60 60) u124 124),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u45 Z2334 45),Z5958,(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨Z3259,Z6668,Z3259,Z3259⟩⟩,⟨⟨(R Z720 u80 80),Z4510,(R Z7806 u40 40),(R Z720 u80 80)⟩,⟨Z1763,(R (R Z5322 u84 84) u86 86),Z1763,Z1763⟩,⟨(R u113 Z2508 113),Z6184,(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3495,(R Z6840 u40 40),Z3495,Z3495⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3572,Z6880,(R u65 Z25 65)⟩,⟨(R (R Z802 u8 8) u32 32),Z4651,(R (R Z802 u8 8) u32 32),(R (R Z802 u8 8) u32 32)⟩,⟨Z1849,(R Z5381 u84 84),Z1849,Z1849⟩,⟨(R u49 Z2529 49),(R Z6236 u80 80),(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨(R u72 Z178 72),Z3794,(R Z7298 u80 80),(R u72 Z178 72)⟩,⟨(R Z1172 u24 24),(R Z4957 u86 86),(R Z1172 u24 24),(R Z1172 u24 24)⟩,⟨(R u72 Z2074 72),(R Z5527 u87 87),(R u72 Z2074 72),(R u72 Z2074 72)⟩,⟨Z2754,(R Z6376 u44 44),Z2754,Z2754⟩⟩,⟨⟨Z475,(R Z4135 u87 87),(R (R Z7468 u44 44) u80 80),Z475⟩,⟨Z1396,(R Z5086 u84 84),Z1396,Z1396⟩,⟨Z2273,Z5707,Z2273,Z2273⟩,⟨Z3018,Z6567,Z3018,Z3018⟩⟩,⟨⟨Z571,(R Z4323 u86 86),Z7623,Z571⟩,⟨(R u29 Z1564 29),(R Z5215 u86 86),(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u45 Z2385 45),(R Z6002 u44 44),(R u45 Z2385 45),(R u45 Z2385 45)⟩,⟨Z3326,Z6742,Z3326,Z3326⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3637,Z7027,(R u1 Z42 1)⟩,⟨(R (R Z930 u84 84) u86 86),Z4703,(R (R Z930 u84 84) u86 86),(R (R Z930 u84 84) u86 86)⟩,⟨Z1865,(R (R Z5419 u86 86) u87 87),Z1865,Z1865⟩,⟨(R u49 Z2577 49),Z6292,(R u49 Z2577 49),(R u49 Z2577 49)⟩⟩,⟨⟨Z267,Z3855,(R Z7376 u40 40),Z267⟩,⟨Z1322,(R (R Z4988 u60 60) u124 124),Z1322,Z1322⟩,⟨(R Z2162 u44 44),(R Z5571 u87 87),(R Z2162 u44 44),(R Z2162 u44 44)⟩,⟨(R u39 Z2807 39),(R Z6420 u40 40),(R u39 Z2807 39),(R u39 Z2807 39)⟩⟩,⟨⟨Z501,(R (R Z4180 u60 60) u124 124),(R Z7487 u80 80),Z501⟩,⟨(R Z1434 u32 32),(R (R (R Z5112 u60 60) u87 87) u124 124),(R Z1434 u32 32),(R Z1434 u32 32)⟩,⟨(R u45 Z2301 45),(R (R Z5808 u60 60) u124 124),(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨(R u45 (R u29 Z3115 29) 45),Z6600,(R u45 (R u29 Z3115 29) 45),(R u45 (R u29 Z3115 29) 45)⟩⟩,⟨⟨Z607,(R Z4384 u87 87),(R Z7734 u44 44),Z607⟩,⟨(R u96 (R u88 Z1647 88) 96),Z5249,(R u96 (R u88 Z1647 88) 96),(R u96 (R u88 Z1647 88) 96)⟩,⟨Z2451,Z6062,Z2451,Z2451⟩,⟨Z3384,(R Z6782 u80 80),Z3384,Z3384⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3684,Z7172,(R u1 Z89 1)⟩,⟨(R Z986 u84 84),(R Z4906 u86 86),(R Z986 u84 84),(R Z986 u84 84)⟩,⟨(R Z1946 u40 40),(R Z5447 u86 86),(R Z1946 u40 40),(R Z1946 u40 40)⟩,⟨(R u113 Z2615 113),(R (R Z6320 u40 40) u80 80),(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨(R u39 Z320 39),Z3883,(R (R Z7415 u40 40) u80 80),(R u39 Z320 39)⟩,⟨Z1347,(R (R Z5039 u60 60) u124 124),Z1347,Z1347⟩,⟨Z2186,Z5616,Z2186,Z2186⟩,⟨Z2893,(R Z6508 u44 44),Z2893,Z2893⟩⟩,⟨⟨Z524,Z4227,Z7526,Z524⟩,⟨(R u29 Z1476 29),Z5136,(R u29 Z1476 29),(R u29 Z1476 29)⟩,⟨(R u109 Z2321 109),(R (R Z5861 u60 60) u124 124),(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨Z3207,(R Z6642 u44 44),Z3207,Z3207⟩⟩,⟨⟨Z671,(R (R Z4460 u60 60) u124 124),(R Z7776 u44 44),Z671⟩,⟨Z1735,Z5302,Z1735,Z1735⟩,⟨(R Z2485 u80 80),(R Z6140 u40 40),(R Z2485 u80 80),(R Z2485 u80 80)⟩,⟨Z3458,Z6807,Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3737,Z7242,(R u65 Z127 65)⟩,⟨(R (R Z1091 u86 86) u87 87),Z4931,(R (R Z1091 u86 86) u87 87),(R (R Z1091 u86 86) u87 87)⟩,⟨Z1974,(R Z5498 u86 86),Z1974,Z1974⟩,⟨(R u113 Z2708 113),(R Z6347 u80 80),(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨Z406,Z4096,(R (R Z7446 u44 44) u80 80),Z406⟩,⟨Z1376,Z5061,Z1376,Z1376⟩,⟨Z2219,Z5673,Z2219,Z2219⟩,⟨(R Z2972 u60 60),(R Z6538 u40 40),(R Z2972 u60 60),(R Z2972 u60 60)⟩⟩,⟨⟨Z550,(R Z4273 u84 84),Z7557,Z550⟩,⟨(R u93 Z1498 93),Z5185,(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u45 Z2338 45),Z5966,(R u45 Z2338 45),(R u45 Z2338 45)⟩,⟨Z3264,Z6676,Z3264,Z3264⟩⟩,⟨⟨Z729,Z4568,(R Z7811 u40 40),Z729⟩,⟨Z1800,(R (R (R (R Z5337 u60 60) u84 84) u87 87) u124 124),Z1800,Z1800⟩,⟨(R u113 Z2512 113),Z6200,(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3505,Z6851,Z3505,Z3505⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3581,(R Z6942 u80 80),(R u65 Z29 65)⟩,⟨(R u49 (R u1 Z849 1) 49),(R (R Z4664 u60 60) u124 124),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1853,(R (R (R Z5400 u60 60) u84 84) u124 124),Z1853,Z1853⟩,⟨(R u113 Z2549 113),Z6254,(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨(R Z191 u84 84),Z3826,(R Z7303 u80 80),(R Z191 u84 84)⟩,⟨(R u29 Z1260 29),(R (R (R Z4963 u60 60) u86 86) u124 124),(R u29 Z1260 29),(R u29 Z1260 29)⟩,⟨(R u109 Z2110 109),(R (R (R Z5548 u60 60) u87 87) u124 124),(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨(R (R Z2782 u86 86) u120 120),Z6385,(R (R Z2782 u86 86) u120 120),(R (R Z2782 u86 86) u120 120)⟩⟩,⟨⟨Z485,Z4143,(R (R Z7473 u44 44) u80 80),Z485⟩,⟨Z1406,(R Z5093 u86 86),Z1406,Z1406⟩,⟨Z2281,(R (R Z5776 u60 60) u124 124),Z2281,Z2281⟩,⟨Z3037,(R Z6573 u44 44),Z3037,Z3037⟩⟩,⟨⟨Z579,(R Z4343 u86 86),Z7629,Z579⟩,⟨(R u29 Z1568 29),(R Z5220 u86 86),(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R u45 Z2395 45),Z6010,(R u45 Z2395 45),(R u45 Z2395 45)⟩,⟨Z3335,(R Z6756 u40 40),Z3335,Z3335⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3644,(R Z7068 u80 80),(R u65 Z62 65)⟩,⟨(R Z934 u86 86),Z4708,(R Z934 u86 86),(R Z934 u86 86)⟩,⟨Z1869,(R (R Z5425 u86 86) u87 87),Z1869,Z1869⟩,⟨(R u49 Z2587 49),(R Z6298 u80 80),(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨(R u72 Z277 72),Z3866,Z7390,(R u72 Z277 72)⟩,⟨Z1328,Z4997,Z1328,Z1328⟩,⟨Z2170,(R (R (R Z5578 u60 60) u87 87) u124 124),Z2170,Z2170⟩,⟨(R (R (R Z2837 u87 87) u103 103) u120 120),Z6428,(R (R (R Z2837 u87 87) u103 103) u120 120),(R (R (R Z2837 u87 87) u103 103) u120 120)⟩⟩,⟨⟨Z505,Z4188,(R Z7494 u44 44),Z505⟩,⟨(R u96 Z1440 96),Z5117,(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨(R u45 Z2306 45),(R (R Z5815 u60 60) u124 124),(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨(R u109 (R u93 Z3150 93) 109),(R Z6608 u40 40),(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨(R Z614 u80 80),(R (R (R Z4411 u60 60) u87 87) u124 124),(R Z7744 u40 40),(R Z614 u80 80)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R (R Z5274 u60 60) u124 124),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R Z2459 u40 40),(R Z6076 u44 44),(R Z2459 u40 40),(R Z2459 u40 40)⟩,⟨Z3422,(R (R Z6786 u44 44) u80 80),Z3422,Z3422⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3708,(R Z7181 u44 44),(R u1 Z99 1)⟩,⟨Z993,Z4912,Z993,Z993⟩,⟨(R Z1950 u40 40),(R (R (R Z5470 u60 60) u86 86) u124 124),(R Z1950 u40 40),(R Z1950 u40 40)⟩,⟨Z2628,(R Z6328 u80 80),Z2628,Z2628⟩⟩,⟨⟨(R (R Z352 u87 87) u103 103),Z4051,(R Z7419 u80 80),(R (R Z352 u87 87) u103 103)⟩,⟨Z1354,Z5045,Z1354,Z1354⟩,⟨Z2203,Z5623,Z2203,Z2203⟩,⟨(R u113 Z2927 113),Z6516,(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨Z533,Z4236,(R (R Z7539 u40 40) u44 44),Z533⟩,⟨(R u93 Z1485 93),Z5159,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u109 Z2325 109),Z5868,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3216,(R Z6651 u44 44),Z3216,Z3216⟩⟩,⟨⟨Z693,Z4479,Z7789,Z693⟩,⟨Z1751,(R (R Z5310 u60 60) u124 124),Z1751,Z1751⟩,⟨(R u49 Z2492 49),Z6150,(R u49 Z2492 49),(R u49 Z2492 49)⟩,⟨Z3464,Z6813,Z3464,Z3464⟩⟩⟩,⟨⟨⟨Z139,Z3756,(R Z7257 u40 40),Z139⟩,⟨(R Z1116 u24 24),Z4936,(R Z1116 u24 24),(R Z1116 u24 24)⟩,⟨(R u39 Z1990 39),(R (R (R Z5506 u60 60) u86 86) u124 124),(R u39 Z1990 39),(R u39 Z1990 39)⟩,⟨(R u113 Z2720 113),Z6352,(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨Z429,(R (R Z4111 u60 60) u124 124),(R Z7452 u80 80),Z429⟩,⟨Z1383,Z5068,Z1383,Z1383⟩,⟨Z2224,Z5678,Z2224,Z2224⟩,⟨Z2990,(R Z6543 u44 44),Z2990,Z2990⟩⟩,⟨⟨Z557,(R Z4280 u84 84),Z7562,Z557⟩,⟨(R u29 Z1506 29),Z5192,(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u109 Z2358 109),Z5974,(R u109 Z2358 109),(R u109 Z2358 109)⟩,⟨(R u56 Z3278 56),Z6682,(R u56 Z3278 56),(R u56 Z3278 56)⟩⟩,⟨⟨Z769,Z4588,(R Z7825 u44 44),Z769⟩,⟨Z1815,(R Z5345 u84 84),Z1815,Z1815⟩,⟨(R u113 Z2516 113),(R Z6206 u44 44),(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨Z3530,(R Z6859 u40 40),Z3530,Z3530⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z3538,Z6870,(R u1 Z18 1)⟩,⟨Z776,(R (R Z4611 u60 60) u124 124),Z7839,Z776⟩,⟨Z1828,(R Z5358 u84 84),Z1828,Z1828⟩,⟨Z2522,Z6216,Z2522,Z2522⟩⟩,⟨⟨(R Z163 u8 8),Z3762,(R Z7277 u44 44),(R Z163 u8 8)⟩,⟨(R Z1121 u24 24),(R Z4947 u84 84),(R Z1121 u24 24),(R Z1121 u24 24)⟩,⟨(R (R u39 Z2000 39) u40 40),(R Z5516 u87 87),(R (R u39 Z2000 39) u40 40),(R (R u39 Z2000 39) u40 40)⟩,⟨(R u56 Z2738 56),Z6366,(R u56 Z2738 56),(R u56 Z2738 56)⟩⟩,⟨⟨(R u65 Z447 65),Z4119,(R Z7460 u80 80),(R u65 Z447 65)⟩,⟨Z1389,(R (R Z5074 u84 84) u87 87),Z1389,Z1389⟩,⟨Z2238,Z5696,Z2238,Z2238⟩,⟨(R Z2995 u124 124),Z6552,(R Z2995 u124 124),(R Z2995 u124 124)⟩⟩,⟨⟨Z563,(R Z4306 u84 84),Z7587,Z563⟩,⟨(R u96 (R u93 Z1527 93) 96),(R Z5199 u84 84),(R u96 (R u93 Z1527 93) 96),(R u96 (R u93 Z1527 93) 96)⟩,⟨(R u109 Z2363 109),Z5988,(R u109 Z2363 109),(R u109 Z2363 109)⟩,⟨(R (R Z3311 u120 120) u124 124),Z6693,(R (R Z3311 u120 120) u124 124),(R (R Z3311 u120 120) u124 124)⟩⟩⟩,⟨⟨⟨Z35,Z3593,Z6965,Z35⟩,⟨(R u113 (R u65 Z876 65) 113),(R (R Z4684 u60 60) u124 124),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1858,(R (R (R Z5409 u60 60) u84 84) u124 124),Z1858,Z1858⟩,⟨(R u113 Z2554 113),(R Z6268 u44 44),(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨(R u65 Z227 65),Z3832,(R Z7325 u44 44),(R u65 Z227 65)⟩,⟨(R u93 Z1292 93),(R (R (R Z4976 u60 60) u87 87) u124 124),(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨Z2145,(R Z5554 u87 87),Z2145,Z2145⟩,⟨Z2787,Z6396,Z2787,Z2787⟩⟩,⟨⟨Z492,Z4163,(R Z7479 u80 80),Z492⟩,⟨Z1411,(R Z5100 u86 86),Z1411,Z1411⟩,⟨(R Z2291 u124 124),(R (R Z5787 u60 60) u124 124),(R Z2291 u124 124),(R Z2291 u124 124)⟩,⟨(R Z3046 u124 124),Z6582,(R Z3046 u124 124),(R Z3046 u124 124)⟩⟩,⟨⟨Z594,(R (R (R Z4360 u60 60) u86 86) u124 124),Z7718,Z594⟩,⟨(R u93 Z1591 93),(R (R (R Z5232 u60 60) u87 87) u124 124),(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u109 Z2411 109),Z6020,(R u109 Z2411 109),(R u109 Z2411 109)⟩,⟨Z3353,(R Z6771 u40 40),Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3671,(R Z7087 u40 40),(R u65 Z67 65)⟩,⟨Z957,(R (R Z4727 u60 60) u124 124),Z957,Z957⟩,⟨(R u109 Z1905 109),(R Z5434 u86 86),(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨(R u113 Z2602 113),(R Z6310 u80 80),(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨Z291,Z3876,(R (R Z7403 u40 40) u80 80),Z291⟩,⟨Z1335,(R (R Z5018 u60 60) u124 124),Z1335,Z1335⟩,⟨Z2177,(R Z5586 u87 87),Z2177,Z2177⟩,⟨(R u56 Z2845 56),Z6448,(R u56 Z2845 56),(R u56 Z2845 56)⟩⟩,⟨⟨Z510,(R Z4195 u86 86),(R Z7514 u40 40),Z510⟩,⟨(R u29 Z1468 29),Z5125,(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u109 Z2314 109),(R (R Z5850 u60 60) u124 124),(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z3181,(R Z6624 u40 40),Z3181,Z3181⟩⟩,⟨⟨(R u45 (R u29 Z634 29) 45),Z4442,Z7755,(R u45 (R u29 Z634 29) 45)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5283,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨Z2469,Z6106,Z2469,Z2469⟩,⟨Z3434,Z6793,Z3434,Z3434⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3718,(R Z7198 u80 80),(R u1 Z104 1)⟩,⟨Z1004,Z4920,Z1004,Z1004⟩,⟨Z1963,(R (R (R Z5478 u60 60) u86 86) u124 124),Z1963,Z1963⟩,⟨(R (R (R Z2676 u84 84) u120 120) u124 124),(R Z6338 u80 80),(R (R (R Z2676 u84 84) u120 120) u124 124),(R (R (R Z2676 u84 84) u120 120) u124 124)⟩⟩,⟨⟨(R u72 Z386 72),Z4071,(R Z7438 u80 80),(R u72 Z386 72)⟩,⟨Z1359,(R (R Z5054 u60 60) u124 124),Z1359,Z1359⟩,⟨(R Z2210 u44 44),(R (R Z5640 u60 60) u124 124),(R Z2210 u44 44),(R Z2210 u44 44)⟩,⟨Z2952,Z6528,Z2952,Z2952⟩⟩,⟨⟨Z542,Z4247,(R Z7544 u40 40),Z542⟩,⟨(R u93 Z1490 93),(R (R Z5175 u60 60) u124 124),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u45 Z2331 45),Z5935,(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨Z3242,Z6660,Z3242,Z3242⟩⟩,⟨⟨Z715,(R (R Z4504 u60 60) u124 124),(R (R Z7800 u40 40) u44 44),Z715⟩,⟨Z1760,(R (R Z5318 u84 84) u86 86),Z1760,Z1760⟩,⟨(R u49 Z2505 49),(R Z6174 u80 80),(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3488,Z6834,Z3488,Z3488⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3543,Z6876,(R u65 Z22 65)⟩,⟨Z790,Z4616,Z7846,Z790⟩,⟨Z1846,(R Z5377 u84 84),Z1846,Z1846⟩,⟨(R u49 Z2526 49),Z6230,(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨(R Z167 u8 8),Z3773,(R Z7293 u80 80),(R Z167 u8 8)⟩,⟨(R Z1169 u24 24),(R Z4953 u86 86),(R Z1169 u24 24),(R Z1169 u24 24)⟩,⟨Z2067,(R Z5522 u87 87),Z2067,Z2067⟩,⟨(R u56 Z2748 56),(R Z6371 u40 40),(R u56 Z2748 56),(R u56 Z2748 56)⟩⟩,⟨⟨Z463,(R Z4128 u84 84),(R (R Z7464 u40 40) u80 80),Z463⟩,⟨Z1393,(R Z5082 u84 84),Z1393,Z1393⟩,⟨Z2269,Z5701,Z2269,Z2269⟩,⟨Z2999,Z6564,Z2999,Z2999⟩⟩,⟨⟨Z567,(R Z4312 u84 84),(R Z7612 u44 44),Z567⟩,⟨(R u93 Z1533 93),(R Z5207 u84 84),(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨Z2382,Z5996,Z2382,Z2382⟩,⟨Z3320,Z6706,Z3320,Z3320⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3620,(R Z7012 u40 40),(R u1 Z39 1)⟩,⟨Z907,(R (R Z4699 u60 60) u124 124),Z907,Z907⟩,⟨Z1862,(R (R (R Z5416 u60 60) u84 84) u124 124),Z1862,Z1862⟩,⟨(R u113 Z2558 113),Z6278,(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨Z247,Z3848,Z7349,Z247⟩,⟨Z1315,Z4981,Z1315,Z1315⟩,⟨(R Z2158 u44 44),(R Z5566 u87 87),(R Z2158 u44 44),(R Z2158 u44 44)⟩,⟨(R u56 (R u39 Z2797 39) 56),Z6412,(R u56 (R u39 Z2797 39) 56),(R u56 (R u39 Z2797 39) 56)⟩⟩,⟨⟨Z498,Z4171,(R Z7484 u80 80),Z498⟩,⟨Z1416,(R Z5108 u87 87),Z1416,Z1416⟩,⟨(R u45 Z2297 45),(R (R Z5804 u60 60) u124 124),(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨(R Z3050 u124 124),Z6596,(R Z3050 u124 124),(R Z3050 u124 124)⟩⟩,⟨⟨Z601,(R Z4368 u86 86),Z7728,Z601⟩,⟨(R u96 Z1639 96),Z5242,(R u96 Z1639 96),(R u96 Z1639 96)⟩,⟨(R u109 Z2424 109),Z6028,(R u109 Z2424 109),(R u109 Z2424 109)⟩,⟨Z3372,Z6775,Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3677,Z7164,(R u65 Z71 65)⟩,⟨(R (R Z983 u84 84) u87 87),Z4732,(R (R Z983 u84 84) u87 87),(R (R Z983 u84 84) u87 87)⟩,⟨Z1931,(R (R (R Z5440 u60 60) u86 86) u124 124),Z1931,Z1931⟩,⟨(R u113 Z2612 113),(R Z6314 u80 80),(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨(R u39 Z315 39),Z3880,(R Z7409 u80 80),(R u39 Z315 39)⟩,⟨Z1343,(R (R Z5026 u60 60) u124 124),Z1343,Z1343⟩,⟨Z2183,Z5596,Z2183,Z2183⟩,⟨(R u56 (R (R Z2864 u24 24) u40 40) 56),(R Z6502 u40 40),(R u56 (R (R Z2864 u24 24) u40 40) 56),(R u56 (R (R Z2864 u24 24) u40 40) 56)⟩⟩,⟨⟨Z518,Z4207,Z7521,Z518⟩,⟨(R u29 Z1473 29),Z5132,(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u109 Z2318 109),Z5855,(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨Z3202,(R Z6634 u44 44),Z3202,Z3202⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),Z4451,(R Z7770 u40 40),(R u109 (R u93 Z660 93) 109)⟩,⟨Z1723,Z5297,Z1723,Z1723⟩,⟨Z2478,Z6126,Z2478,Z2478⟩,⟨Z3454,Z6800,Z3454,Z3454⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3724,Z7221,(R u65 Z118 65)⟩,⟨(R u29 Z1044 29),Z4924,(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z1971,(R Z5493 u86 86),Z1971,Z1971⟩,⟨(R (R (R Z2680 u84 84) u120 120) u124 124),(R Z6343 u80 80),(R (R (R Z2680 u84 84) u120 120) u124 124),(R (R (R Z2680 u84 84) u120 120) u124 124)⟩⟩,⟨⟨(R u88 (R u72 Z395 72) 88),Z4087,(R Z7443 u80 80),(R u88 (R u72 Z395 72) 88)⟩,⟨Z1369,(R Z5058 u86 86),Z1369,Z1369⟩,⟨Z2215,(R (R Z5650 u60 60) u124 124),Z2215,Z2215⟩,⟨(R Z2968 u60 60),Z6535,(R Z2968 u60 60),(R Z2968 u60 60)⟩⟩,⟨⟨Z546,(R (R Z4256 u84 84) u86 86),(R Z7551 u44 44),Z546⟩,⟨(R u93 Z1494 93),Z5181,(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u45 Z2335 45),Z5960,(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨Z3260,Z6670,Z3260,Z3260⟩⟩,⟨⟨(R Z721 u80 80),Z4511,(R Z7807 u40 40),(R Z721 u80 80)⟩,⟨Z1765,(R (R (R (R Z5324 u60 60) u84 84) u86 86) u124 124),Z1765,Z1765⟩,⟨(R u113 Z2509 113),Z6192,(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3498,(R Z6841 u44 44),Z3498,Z3498⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3574,Z6897,(R u65 Z26 65)⟩,⟨(R (R Z803 u8 8) u32 32),Z4655,(R (R Z803 u8 8) u32 32),(R (R Z803 u8 8) u32 32)⟩,⟨Z1850,(R Z5383 u84 84),Z1850,Z1850⟩,⟨(R u49 Z2530 49),Z6242,(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨(R u72 Z180 72),Z3799,(R (R Z7300 u44 44) u80 80),(R u72 Z180 72)⟩,⟨(R Z1173 u24 24),(R Z4959 u86 86),(R Z1173 u24 24),(R Z1173 u24 24)⟩,⟨(R (R Z2077 u103 103) u120 120),(R (R (R Z5529 u60 60) u87 87) u124 124),(R (R Z2077 u103 103) u120 120),(R (R Z2077 u103 103) u120 120)⟩,⟨Z2768,Z6378,Z2768,Z2768⟩⟩,⟨⟨Z478,Z4138,(R (R Z7469 u44 44) u80 80),Z478⟩,⟨Z1401,(R Z5087 u84 84),Z1401,Z1401⟩,⟨Z2275,(R (R Z5758 u60 60) u124 124),Z2275,Z2275⟩,⟨(R Z3021 u60 60),Z6568,(R Z3021 u60 60),(R Z3021 u60 60)⟩⟩,⟨⟨Z573,(R Z4332 u86 86),Z7625,Z573⟩,⟨(R u29 Z1565 29),(R Z5216 u86 86),(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u45 Z2386 45),(R Z6004 u44 44),(R u45 Z2386 45),(R u45 Z2386 45)⟩,⟨Z3327,Z6748,Z3327,Z3327⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3639,Z7029,(R u1 Z43 1)⟩,⟨(R (R Z931 u84 84) u86 86),Z4704,(R (R Z931 u84 84) u86 86),(R (R Z931 u84 84) u86 86)⟩,⟨Z1866,(R (R Z5421 u86 86) u87 87),Z1866,Z1866⟩,⟨(R u49 Z2578 49),(R Z6294 u80 80),(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨(R Z269 u8 8),Z3856,(R Z7379 u44 44),(R Z269 u8 8)⟩,⟨Z1323,Z4989,Z1323,Z1323⟩,⟨Z2164,(R (R (R Z5574 u60 60) u87 87) u124 124),Z2164,Z2164⟩,⟨(R (R Z2834 u103 103) u120 120),(R Z6422 u44 44),(R (R Z2834 u103 103) u120 120),(R (R Z2834 u103 103) u120 120)⟩⟩,⟨⟨Z502,Z4182,(R Z7488 u80 80),Z502⟩,⟨(R Z1437 u60 60),(R Z5113 u87 87),(R Z1437 u60 60),(R Z1437 u60 60)⟩,⟨(R u45 Z2302 45),Z5809,(R u45 Z2302 45),(R u45 Z2302 45)⟩,⟨(R u45 (R u29 Z3121 29) 45),(R (R Z6601 u40 40) u44 44),(R u45 (R u29 Z3121 29) 45),(R u45 (R u29 Z3121 29) 45)⟩⟩,⟨⟨Z611,(R Z4395 u87 87),(R (R Z7741 u40 40) u44 44),Z611⟩,⟨(R u96 (R u88 Z1650 88) 96),Z5253,(R u96 (R u88 Z1650 88) 96),(R u96 (R u88 Z1650 88) 96)⟩,⟨(R (R Z2456 u40 40) u44 44),(R Z6070 u40 40),(R (R Z2456 u40 40) u44 44),(R (R Z2456 u40 40) u44 44)⟩,⟨Z3403,(R Z6783 u80 80),Z3403,Z3403⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3686,(R Z7173 u80 80),(R u1 Z90 1)⟩,⟨(R Z988 u87 87),(R Z4907 u87 87),(R Z988 u87 87),(R Z988 u87 87)⟩,⟨(R Z1947 u40 40),(R Z5449 u86 86),(R Z1947 u40 40),(R Z1947 u40 40)⟩,⟨(R u113 Z2616 113),(R (R Z6321 u44 44) u80 80),(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨(R Z321 u8 8),Z3884,(R (R Z7416 u44 44) u80 80),(R Z321 u8 8)⟩,⟨Z1348,Z5041,Z1348,Z1348⟩,⟨Z2187,Z5618,Z2187,Z2187⟩,⟨(R u49 Z2895 49),Z6510,(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨Z525,Z4228,(R Z7531 u40 40),Z525⟩,⟨(R u29 Z1477 29),Z5137,(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u109 Z2322 109),Z5862,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3208,(R Z6644 u44 44),Z3208,Z3208⟩⟩,⟨⟨Z682,Z4463,(R Z7778 u44 44),Z682⟩,⟨Z1736,(R (R Z5304 u60 60) u124 124),Z1736,Z1736⟩,⟨(R Z2486 u80 80),(R Z6142 u44 44),(R Z2486 u80 80),(R Z2486 u80 80)⟩,⟨Z3460,(R Z6810 u40 40),Z3460,Z3460⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3738,Z7243,(R u65 Z128 65)⟩,⟨Z1101,Z4932,Z1101,Z1101⟩,⟨Z1975,(R (R (R Z5500 u60 60) u86 86) u124 124),Z1975,Z1975⟩,⟨(R u113 Z2713 113),(R Z6348 u80 80),(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨(R u1 Z408 1),Z4099,(R Z7447 u80 80),(R u1 Z408 1)⟩,⟨Z1380,Z5064,Z1380,Z1380⟩,⟨Z2220,Z5674,Z2220,Z2220⟩,⟨Z2978,(R Z6540 u40 40),Z2978,Z2978⟩⟩,⟨⟨Z551,(R Z4275 u84 84),Z7558,Z551⟩,⟨(R u93 Z1499 93),Z5186,(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u45 Z2339 45),Z5968,(R u45 Z2339 45),(R u45 Z2339 45)⟩,⟨(R u56 Z3266 56),Z6678,(R u56 Z3266 56),(R u56 Z3266 56)⟩⟩,⟨⟨Z747,(R (R Z4578 u60 60) u124 124),(R Z7813 u40 40),Z747⟩,⟨(R Z1812 u103 103),(R (R Z5338 u84 84) u87 87),(R Z1812 u103 103),(R Z1812 u103 103)⟩,⟨(R u113 Z2513 113),(R Z6202 u40 40),(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨Z3506,(R (R Z6856 u40 40) u44 44),Z3506,Z3506⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3585,(R Z6944 u80 80),(R u65 Z30 65)⟩,⟨(R u49 (R u1 Z850 1) 49),Z4667,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1854,(R Z5401 u84 84),Z1854,Z1854⟩,⟨(R u113 Z2550 113),Z6258,(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨Z194,Z3827,(R Z7305 u80 80),Z194⟩,⟨(R u29 Z1261 29),(R Z4964 u86 86),(R u29 Z1261 29),(R u29 Z1261 29)⟩,⟨(R u109 Z2116 109),(R Z5549 u87 87),(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨(R (R Z2783 u86 86) u120 120),Z6386,(R (R Z2783 u86 86) u120 120),(R (R Z2783 u86 86) u120 120)⟩⟩,⟨⟨Z486,Z4152,(R Z7474 u80 80),Z486⟩,⟨Z1407,(R Z5095 u86 86),Z1407,Z1407⟩,⟨Z2283,(R (R Z5780 u60 60) u124 124),Z2283,Z2283⟩,⟨Z3038,(R Z6574 u44 44),Z3038,Z3038⟩⟩,⟨⟨Z582,(R Z4349 u86 86),Z7700,Z582⟩,⟨(R u29 Z1569 29),(R Z5221 u86 86),(R u29 Z1569 29),(R u29 Z1569 29)⟩,⟨(R u45 (R u39 Z2396 39) 45),Z6012,(R u45 (R u39 Z2396 39) 45),(R u45 (R u39 Z2396 39) 45)⟩,⟨Z3337,(R Z6757 u44 44),Z3337,Z3337⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3647,(R Z7069 u80 80),(R u65 Z63 65)⟩,⟨Z936,(R (R Z4722 u60 60) u124 124),Z936,Z936⟩,⟨Z1870,(R (R Z5426 u86 86) u87 87),Z1870,Z1870⟩,⟨(R u49 Z2588 49),(R Z6300 u80 80),(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨Z282,Z3868,Z7391,Z282⟩,⟨Z1329,(R (R Z4999 u60 60) u124 124),Z1329,Z1329⟩,⟨Z2173,(R Z5579 u87 87),Z2173,Z2173⟩,⟨(R (R (R Z2838 u87 87) u103 103) u120 120),Z6430,(R (R (R Z2838 u87 87) u103 103) u120 120),(R (R (R Z2838 u87 87) u103 103) u120 120)⟩⟩,⟨⟨Z506,(R Z4190 u84 84),Z7495,Z506⟩,⟨Z1442,Z5118,Z1442,Z1442⟩,⟨(R u45 Z2309 45),Z5816,(R u45 Z2309 45),(R u45 Z2309 45)⟩,⟨(R u109 (R u93 Z3151 93) 109),(R Z6610 u40 40),(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨(R Z616 u80 80),(R Z4415 u87 87),(R Z7747 u40 40),(R Z616 u80 80)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5278,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R (R Z2460 u40 40) u44 44),Z6078,(R (R Z2460 u40 40) u44 44),(R (R Z2460 u40 40) u44 44)⟩,⟨Z3424,(R Z6787 u80 80),Z3424,Z3424⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3710,(R Z7191 u80 80),(R u1 Z100 1)⟩,⟨Z997,Z4914,Z997,Z997⟩,⟨Z1951,(R Z5472 u86 86),Z1951,Z1951⟩,⟨Z2644,(R Z6330 u80 80),Z2644,Z2644⟩⟩,⟨⟨(R u72 Z380 72),Z4052,(R Z7421 u80 80),(R u72 Z380 72)⟩,⟨Z1355,Z5046,Z1355,Z1355⟩,⟨Z2204,Z5624,Z2204,Z2204⟩,⟨(R u113 Z2928 113),Z6517,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨Z534,(R (R Z4241 u60 60) u124 124),(R Z7540 u40 40),Z534⟩,⟨(R u93 Z1486 93),Z5160,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u109 Z2326 109),(R (R Z5872 u60 60) u124 124),(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3232,(R Z6652 u44 44),Z3232,Z3232⟩⟩,⟨⟨Z694,Z4487,Z7796,Z694⟩,⟨Z1753,(R (R Z5311 u60 60) u124 124),Z1753,Z1753⟩,⟨(R u49 Z2493 49),Z6154,(R u49 Z2493 49),(R u49 Z2493 49)⟩,⟨Z3465,Z6817,Z3465,Z3465⟩⟩⟩,⟨⟨⟨Z141,Z3758,(R Z7266 u40 40),Z141⟩,⟨(R Z1117 u24 24),(R (R Z4937 u84 84) u86 86),(R Z1117 u24 24),(R Z1117 u24 24)⟩,⟨(R u39 Z1995 39),(R (R (R Z5507 u60 60) u86 86) u124 124),(R u39 Z1995 39),(R u39 Z1995 39)⟩,⟨(R u113 Z2726 113),Z6358,(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨(R u65 Z434 65),(R (R Z4112 u60 60) u124 124),(R (R Z7453 u40 40) u80 80),(R u65 Z434 65)⟩,⟨Z1384,(R (R Z5070 u60 60) u124 124),Z1384,Z1384⟩,⟨Z2225,(R (R Z5690 u60 60) u124 124),Z2225,Z2225⟩,⟨Z2991,(R Z6544 u44 44),Z2991,Z2991⟩⟩,⟨⟨Z559,(R Z4285 u84 84),Z7563,Z559⟩,⟨(R u29 Z1507 29),(R (R Z5193 u84 84) u86 86),(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u109 Z2359 109),Z5976,(R u109 Z2359 109),(R u109 Z2359 109)⟩,⟨Z3293,Z6683,Z3293,Z3293⟩⟩,⟨⟨(R Z771 u80 80),Z4595,(R Z7828 u44 44),(R Z771 u80 80)⟩,⟨(R Z1817 u103 103),(R Z5347 u84 84),(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R u113 Z2517 113),(R Z6208 u44 44),(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨Z3531,(R Z6862 u40 40),Z3531,Z3531⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3539,Z6873,(R u65 Z19 65)⟩,⟨Z778,(R (R Z4612 u60 60) u124 124),Z7843,Z778⟩,⟨Z1834,(R (R (R Z5360 u60 60) u84 84) u124 124),Z1834,Z1834⟩,⟨(R u49 Z2523 49),Z6218,(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨(R Z164 u8 8),Z3763,Z7284,(R Z164 u8 8)⟩,⟨Z1160,(R (R (R Z4949 u60 60) u84 84) u124 124),Z1160,Z1160⟩,⟨(R (R u39 Z2001 39) u40 40),(R (R (R Z5518 u60 60) u87 87) u124 124),(R (R u39 Z2001 39) u40 40),(R (R u39 Z2001 39) u40 40)⟩,⟨Z2742,Z6368,Z2742,Z2742⟩⟩,⟨⟨Z455,Z4123,(R (R (R Z7461 u40 40) u44 44) u80 80),Z455⟩,⟨Z1390,(R Z5075 u84 84),Z1390,Z1390⟩,⟨Z2239,Z5697,Z2239,Z2239⟩,⟨(R Z2996 u124 124),Z6556,(R Z2996 u124 124),(R Z2996 u124 124)⟩⟩,⟨⟨Z564,(R Z4308 u84 84),(R Z7606 u40 40),Z564⟩,⟨(R u96 (R u93 Z1529 93) 96),(R Z5203 u84 84),(R u96 (R u93 Z1529 93) 96),(R u96 (R u93 Z1529 93) 96)⟩,⟨(R u109 Z2364 109),Z5990,(R u109 Z2364 109),(R u109 Z2364 109)⟩,⟨Z3317,Z6696,Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3594,Z6986,(R u1 Z36 1)⟩,⟨Z883,Z4687,Z883,Z883⟩,⟨Z1859,(R Z5410 u84 84),Z1859,Z1859⟩,⟨(R u113 Z2555 113),Z6270,(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨(R u65 Z232 65),Z3842,Z7327,(R u65 Z232 65)⟩,⟨(R u93 Z1293 93),(R Z4977 u87 87),(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨Z2154,(R (R (R Z5556 u60 60) u87 87) u124 124),Z2154,Z2154⟩,⟨(R u56 Z2789 56),Z6400,(R u56 Z2789 56),(R u56 Z2789 56)⟩⟩,⟨⟨Z495,Z4164,(R Z7480 u80 80),Z495⟩,⟨Z1412,(R Z5101 u86 86),Z1412,Z1412⟩,⟨(R Z2292 u124 124),Z5788,(R Z2292 u124 124),(R Z2292 u124 124)⟩,⟨(R Z3047 u124 124),Z6584,(R Z3047 u124 124),(R Z3047 u124 124)⟩⟩,⟨⟨Z595,(R Z4362 u86 86),Z7722,Z595⟩,⟨(R u93 Z1592 93),(R Z5234 u87 87),(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R u109 Z2412 109),Z6022,(R u109 Z2412 109),(R u109 Z2412 109)⟩,⟨Z3355,(R Z6772 u44 44),Z3355,Z3355⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3672,(R Z7146 u40 40),(R u65 Z68 65)⟩,⟨Z959,(R (R Z4728 u60 60) u124 124),Z959,Z959⟩,⟨(R u109 Z1906 109),(R Z5436 u86 86),(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨(R u113 Z2603 113),(R Z6311 u80 80),(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨(R Z298 u86 86),Z3877,(R Z7405 u80 80),(R Z298 u86 86)⟩,⟨Z1336,Z5019,Z1336,Z1336⟩,⟨Z2178,Z5589,Z2178,Z2178⟩,⟨(R u56 Z2851 56),Z6496,(R u56 Z2851 56),(R u56 Z2851 56)⟩⟩,⟨⟨Z511,(R Z4198 u87 87),Z7516,Z511⟩,⟨(R u29 Z1470 29),Z5126,(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R u109 Z2315 109),(R (R Z5851 u60 60) u124 124),(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z3182,(R Z6628 u40 40),Z3182,Z3182⟩⟩,⟨⟨(R u45 (R u29 Z637 29) 45),Z4443,Z7760,(R u45 (R u29 Z637 29) 45)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5284,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨Z2472,(R Z6110 u80 80),Z2472,Z2472⟩,⟨Z3439,Z6795,Z3439,Z3439⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3719,(R Z7200 u80 80),(R u65 Z115 65)⟩,⟨Z1005,(R Z4921 u84 84),Z1005,Z1005⟩,⟨Z1966,(R Z5479 u86 86),Z1966,Z1966⟩,⟨(R (R Z2677 u84 84) u120 120),(R Z6340 u80 80),(R (R Z2677 u84 84) u120 120),(R (R Z2677 u84 84) u120 120)⟩⟩,⟨⟨(R u88 (R u72 Z389 72) 88),Z4075,(R Z7439 u80 80),(R u88 (R u72 Z389 72) 88)⟩,⟨Z1360,(R (R Z5055 u60 60) u124 124),Z1360,Z1360⟩,⟨(R Z2211 u44 44),(R (R Z5644 u60 60) u124 124),(R Z2211 u44 44),(R Z2211 u44 44)⟩,⟨Z2956,Z6532,Z2956,Z2956⟩⟩,⟨⟨Z543,Z4251,(R Z7545 u40 40),Z543⟩,⟨(R u93 Z1491 93),Z5176,(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u45 Z2332 45),Z5942,(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨Z3243,Z6662,Z3243,Z3243⟩⟩,⟨⟨(R Z718 u80 80),Z4506,(R Z7803 u40 40),(R Z718 u80 80)⟩,⟨Z1761,(R (R Z5320 u84 84) u86 86),Z1761,Z1761⟩,⟨(R u113 Z2506 113),(R Z6176 u80 80),(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3489,Z6835,Z3489,Z3489⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3564,Z6877,(R u65 Z23 65)⟩,⟨(R (R Z798 u8 8) u32 32),Z4619,Z7851,(R (R Z798 u8 8) u32 32)⟩,⟨Z1847,(R (R (R Z5379 u60 60) u84 84) u124 124),Z1847,Z1847⟩,⟨(R u49 Z2527 49),Z6232,(R u49 Z2527 49),(R u49 Z2527 49)⟩⟩,⟨⟨(R u72 Z172 72),Z3774,(R Z7294 u80 80),(R u72 Z172 72)⟩,⟨(R Z1170 u24 24),(R Z4954 u86 86),(R Z1170 u24 24),(R Z1170 u24 24)⟩,⟨(R u72 Z2069 72),(R Z5525 u87 87),(R u72 Z2069 72),(R u72 Z2069 72)⟩,⟨(R u56 Z2749 56),(R Z6372 u40 40),(R u56 Z2749 56),(R u56 Z2749 56)⟩⟩,⟨⟨Z471,(R Z4130 u86 86),(R (R Z7466 u40 40) u80 80),Z471⟩,⟨Z1394,(R Z5083 u84 84),Z1394,Z1394⟩,⟨Z2270,(R (R Z5705 u60 60) u124 124),Z2270,Z2270⟩,⟨Z3011,Z6565,Z3011,Z3011⟩⟩,⟨⟨Z568,(R Z4320 u86 86),Z7618,Z568⟩,⟨(R u93 Z1536 93),(R Z5209 u86 86),(R u93 Z1536 93),(R u93 Z1536 93)⟩,⟨(R u45 Z2383 45),(R Z5998 u40 40),(R u45 Z2383 45),(R u45 Z2383 45)⟩,⟨Z3323,Z6708,Z3323,Z3323⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3632,(R Z7015 u40 40),(R u1 Z40 1)⟩,⟨Z908,(R (R Z4700 u60 60) u124 124),Z908,Z908⟩,⟨Z1863,(R Z5417 u84 84),Z1863,Z1863⟩,⟨Z2575,Z6280,Z2575,Z2575⟩⟩,⟨⟨Z255,Z3850,(R Z7371 u40 40),Z255⟩,⟨Z1316,Z4982,Z1316,Z1316⟩,⟨(R Z2159 u44 44),(R (R (R Z5569 u60 60) u87 87) u124 124),(R Z2159 u44 44),(R Z2159 u44 44)⟩,⟨(R u39 Z2801 39),Z6416,(R u39 Z2801 39),(R u39 Z2801 39)⟩⟩,⟨⟨Z499,Z4172,(R Z7485 u80 80),Z499⟩,⟨Z1421,(R Z5109 u87 87),Z1421,Z1421⟩,⟨(R u45 Z2298 45),Z5805,(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨Z3051,Z6598,Z3051,Z3051⟩⟩,⟨⟨Z605,(R Z4370 u87 87),Z7729,Z605⟩,⟨(R u96 (R u88 Z1641 88) 96),(R (R Z5244 u60 60) u124 124),(R u96 (R u88 Z1641 88) 96),(R u96 (R u88 Z1641 88) 96)⟩,⟨Z2435,Z6036,Z2435,Z2435⟩,⟨Z3373,(R Z6779 u80 80),Z3373,Z3373⟩⟩⟩,⟨⟨⟨Z87,Z3680,Z7165,Z87⟩,⟨(R (R Z984 u84 84) u87 87),Z4904,(R (R Z984 u84 84) u87 87),(R (R Z984 u84 84) u87 87)⟩,⟨Z1943,(R Z5441 u86 86),Z1943,Z1943⟩,⟨(R u113 Z2613 113),(R Z6316 u80 80),(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨(R u39 Z316 39),Z3881,(R Z7410 u80 80),(R u39 Z316 39)⟩,⟨Z1344,Z5027,Z1344,Z1344⟩,⟨Z2184,(R (R Z5614 u60 60) u124 124),Z2184,Z2184⟩,⟨(R u56 (R (R Z2865 u24 24) u40 40) 56),(R Z6504 u40 40),(R u56 (R (R Z2865 u24 24) u40 40) 56),(R u56 (R (R Z2865 u24 24) u40 40) 56)⟩⟩,⟨⟨Z519,Z4216,(R Z7523 u40 40),Z519⟩,⟨(R u29 Z1474 29),Z5133,(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R u109 Z2319 109),Z5856,(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z3205,(R Z6636 u44 44),Z3205,Z3205⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),(R (R Z4458 u60 60) u124 124),(R Z7771 u40 40),(R u109 (R u93 Z663 93) 109)⟩,⟨Z1730,Z5298,Z1730,Z1730⟩,⟨(R Z2483 u80 80),Z6131,(R Z2483 u80 80),(R Z2483 u80 80)⟩,⟨Z3455,Z6801,Z3455,Z3455⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3733,(R Z7240 u40 40),(R u65 Z125 65)⟩,⟨(R u29 Z1056 29),Z4928,(R u29 Z1056 29),(R u29 Z1056 29)⟩,⟨Z1972,(R (R (R Z5496 u60 60) u86 86) u124 124),Z1972,Z1972⟩,⟨Z2681,(R Z6344 u80 80),Z2681,Z2681⟩⟩,⟨⟨(R u88 (R u72 Z398 72) 88),Z4088,(R Z7444 u80 80),(R u88 (R u72 Z398 72) 88)⟩,⟨Z1370,(R Z5059 u87 87),Z1370,Z1370⟩,⟨Z2217,(R (R Z5651 u60 60) u124 124),Z2217,Z2217⟩,⟨(R Z2969 u60 60),Z6536,(R Z2969 u60 60),(R Z2969 u60 60)⟩⟩,⟨⟨Z547,(R (R Z4258 u84 84) u87 87),Z7552,Z547⟩,⟨(R u93 Z1495 93),Z5182,(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u45 Z2336 45),Z5962,(R u45 Z2336 45),(R u45 Z2336 45)⟩,⟨Z3261,Z6672,Z3261,Z3261⟩⟩,⟨⟨Z722,Z4556,(R Z7808 u40 40),Z722⟩,⟨(R u39 Z1770 39),(R (R Z5328 u84 84) u87 87),(R u39 Z1770 39),(R u39 Z1770 39)⟩,⟨(R u113 Z2510 113),Z6195,(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨Z3500,(R Z6848 u40 40),Z3500,Z3500⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3575,(R (R Z6938 u40 40) u80 80),(R u65 Z27 65)⟩,⟨(R u49 (R u1 Z840 1) 49),(R (R Z4662 u60 60) u124 124),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1851,(R Z5385 u84 84),Z1851,Z1851⟩,⟨(R u49 Z2531 49),Z6244,(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨Z182,Z3800,(R Z7301 u80 80),Z182⟩,⟨Z1254,(R Z4960 u86 86),Z1254,Z1254⟩,⟨Z2083,(R Z5531 u87 87),Z2083,Z2083⟩,⟨Z2777,Z6382,Z2777,Z2777⟩⟩,⟨⟨Z481,Z4139,(R (R Z7470 u44 44) u80 80),Z481⟩,⟨Z1402,(R (R Z5088 u86 86) u87 87),Z1402,Z1402⟩,⟨Z2277,Z5759,Z2277,Z2277⟩,⟨(R Z3023 u60 60),(R Z6569 u40 40),(R Z3023 u60 60),(R Z3023 u60 60)⟩⟩,⟨⟨Z576,(R Z4334 u86 86),Z7626,Z576⟩,⟨(R u29 Z1566 29),(R Z5217 u86 86),(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R u45 (R u39 Z2393 39) 45),Z6006,(R u45 (R u39 Z2393 39) 45),(R u45 (R u39 Z2393 39) 45)⟩,⟨Z3331,(R Z6749 u80 80),Z3331,Z3331⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3641,Z7030,(R u1 Z44 1)⟩,⟨(R (R Z932 u84 84) u86 86),Z4706,(R (R Z932 u84 84) u86 86),(R (R Z932 u84 84) u86 86)⟩,⟨Z1867,(R (R Z5422 u86 86) u87 87),Z1867,Z1867⟩,⟨(R u49 Z2579 49),(R Z6295 u80 80),(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨(R Z270 u8 8),Z3857,(R Z7382 u44 44),(R Z270 u8 8)⟩,⟨Z1326,Z4990,Z1326,Z1326⟩,⟨Z2165,(R Z5575 u87 87),Z2165,Z2165⟩,⟨(R (R Z2835 u87 87) u120 120),(R Z6424 u44 44),(R (R Z2835 u87 87) u120 120),(R (R Z2835 u87 87) u120 120)⟩⟩,⟨⟨Z503,Z4183,Z7490,Z503⟩,⟨(R (R Z1438 u32 32) u60 60),(R Z5114 u87 87),(R (R Z1438 u32 32) u60 60),(R (R Z1438 u32 32) u60 60)⟩,⟨(R u45 Z2303 45),Z5810,(R u45 Z2303 45),(R u45 Z2303 45)⟩,⟨(R u109 (R u93 Z3141 93) 109),(R (R Z6604 u40 40) u44 44),(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩,⟨⟨(R Z612 u80 80),(R Z4402 u87 87),(R Z7742 u40 40),(R Z612 u80 80)⟩,⟨(R u96 (R Z1655 u80 80) 96),(R (R Z5255 u60 60) u124 124),(R u96 (R Z1655 u80 80) 96),(R u96 (R Z1655 u80 80) 96)⟩,⟨(R (R Z2457 u40 40) u44 44),(R Z6072 u40 40),(R (R Z2457 u40 40) u44 44),(R (R Z2457 u40 40) u44 44)⟩,⟨Z3413,(R Z6784 u80 80),Z3413,Z3413⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3688,Z7177,(R u1 Z91 1)⟩,⟨Z991,Z4908,Z991,Z991⟩,⟨(R Z1948 u40 40),(R (R (R Z5451 u60 60) u86 86) u124 124),(R Z1948 u40 40),(R Z1948 u40 40)⟩,⟨(R u113 Z2617 113),(R (R Z6322 u44 44) u80 80),(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨(R u72 Z328 72),Z3885,(R Z7417 u80 80),(R u72 Z328 72)⟩,⟨Z1349,Z5042,Z1349,Z1349⟩,⟨Z2188,Z5620,Z2188,Z2188⟩,⟨(R u49 Z2901 49),Z6512,(R u49 Z2901 49),(R u49 Z2901 49)⟩⟩,⟨⟨Z528,Z4231,Z7534,Z528⟩,⟨(R u29 Z1483 29),(R (R Z5154 u60 60) u124 124),(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨(R u109 Z2323 109),(R (R Z5866 u60 60) u124 124),(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3209,(R Z6648 u44 44),Z3209,Z3209⟩⟩,⟨⟨Z685,Z4467,Z7783,Z685⟩,⟨Z1737,Z5305,Z1737,Z1737⟩,⟨(R Z2487 u80 80),Z6146,(R Z2487 u80 80),(R Z2487 u80 80)⟩,⟨Z3462,(R Z6811 u44 44),Z3462,Z3462⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3739,(R Z7249 u40 40),(R u65 Z129 65)⟩,⟨Z1112,(R (R Z4934 u60 60) u124 124),Z1112,Z1112⟩,⟨Z1976,(R Z5501 u86 86),Z1976,Z1976⟩,⟨(R u113 Z2714 113),Z6350,(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨(R u1 Z420 1),Z4104,(R Z7449 u80 80),(R u1 Z420 1)⟩,⟨Z1381,Z5066,Z1381,Z1381⟩,⟨Z2222,Z5675,Z2222,Z2222⟩,⟨Z2979,(R Z6541 u44 44),Z2979,Z2979⟩⟩,⟨⟨Z555,(R Z4276 u84 84),Z7559,Z555⟩,⟨Z1500,(R (R Z5190 u60 60) u124 124),Z1500,Z1500⟩,⟨(R u109 Z2356 109),(R Z5970 u80 80),(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨Z3267,Z6680,Z3267,Z3267⟩⟩,⟨⟨Z748,(R (R Z4580 u60 60) u124 124),(R Z7814 u40 40),Z748⟩,⟨(R Z1813 u103 103),(R Z5340 u84 84),(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨(R u113 Z2514 113),(R Z6204 u40 40),(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨Z3527,(R Z6857 u40 40),Z3527,Z3527⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3586,Z6946,(R u65 Z31 65)⟩,⟨(R u113 (R u65 Z866 65) 113),Z4671,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1855,(R Z5403 u84 84),Z1855,Z1855⟩,⟨(R u113 Z2551 113),(R Z6264 u40 40),(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨(R u1 Z195 1),Z3829,(R Z7306 u80 80),(R u1 Z195 1)⟩,⟨(R u93 Z1281 93),(R Z4965 u86 86),(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨(R u109 Z2122 109),(R Z5550 u87 87),(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨(R (R Z2784 u86 86) u120 120),Z6387,(R (R Z2784 u86 86) u120 120),(R (R Z2784 u86 86) u120 120)⟩⟩,⟨⟨Z488,Z4155,(R Z7475 u80 80),Z488⟩,⟨Z1408,(R Z5096 u86 86),Z1408,Z1408⟩,⟨Z2286,Z5781,Z2286,Z2286⟩,⟨Z3042,(R Z6576 u44 44),Z3042,Z3042⟩⟩,⟨⟨(R Z588 u44 44),(R Z4350 u86 86),(R Z7706 u40 40),(R Z588 u44 44)⟩,⟨(R u96 (R u93 Z1580 93) 96),(R Z5223 u87 87),(R u96 (R u93 Z1580 93) 96),(R u96 (R u93 Z1580 93) 96)⟩,⟨(R u45 (R u39 Z2397 39) 45),Z6014,(R u45 (R u39 Z2397 39) 45),(R u45 (R u39 Z2397 39) 45)⟩,⟨Z3339,Z6759,Z3339,Z3339⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3649,(R (R Z7075 u44 44) u80 80),(R u65 Z64 65)⟩,⟨Z941,(R (R Z4723 u60 60) u124 124),Z941,Z941⟩,⟨Z1871,(R (R (R (R Z5428 u60 60) u86 86) u87 87) u124 124),Z1871,Z1871⟩,⟨(R u49 Z2589 49),(R Z6306 u80 80),(R u49 Z2589 49),(R u49 Z2589 49)⟩⟩,⟨⟨(R u72 Z284 72),Z3873,Z7393,(R u72 Z284 72)⟩,⟨Z1330,Z5000,Z1330,Z1330⟩,⟨Z2174,(R Z5580 u87 87),Z2174,Z2174⟩,⟨(R (R Z2839 u87 87) u103 103),Z6432,(R (R Z2839 u87 87) u103 103),(R (R Z2839 u87 87) u103 103)⟩⟩,⟨⟨Z507,(R Z4191 u84 84),Z7496,Z507⟩,⟨(R u96 Z1445 96),Z5121,(R u96 Z1445 96),(R u96 Z1445 96)⟩,⟨(R u45 Z2310 45),(R (R Z5840 u60 60) u124 124),(R u45 Z2310 45),(R u45 Z2310 45)⟩,⟨Z3158,(R Z6612 u40 40),Z3158,Z3158⟩⟩,⟨⟨(R Z617 u80 80),(R Z4418 u87 87),(R Z7748 u44 44),(R Z617 u80 80)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5279,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R (R Z2461 u40 40) u44 44),Z6080,(R (R Z2461 u40 40) u44 44),(R (R Z2461 u40 40) u44 44)⟩,⟨Z3427,(R Z6788 u80 80),Z3427,Z3427⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3712,(R (R Z7194 u40 40) u80 80),(R u1 Z101 1)⟩,⟨Z998,Z4915,Z998,Z998⟩,⟨Z1956,(R Z5474 u86 86),Z1956,Z1956⟩,⟨(R u56 Z2647 56),(R Z6332 u80 80),(R u56 Z2647 56),(R u56 Z2647 56)⟩⟩,⟨⟨(R u88 (R u72 Z382 72) 88),Z4055,(R Z7422 u80 80),(R u88 (R u72 Z382 72) 88)⟩,⟨Z1356,(R (R Z5048 u60 60) u124 124),Z1356,Z1356⟩,⟨Z2206,(R (R Z5635 u60 60) u124 124),Z2206,Z2206⟩,⟨(R u113 Z2933 113),Z6518,(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨Z536,(R (R Z4242 u60 60) u124 124),(R Z7541 u40 40),Z536⟩,⟨(R u93 Z1487 93),(R (R Z5162 u60 60) u124 124),(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u109 Z2328 109),Z5890,(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨Z3234,Z6654,Z3234,Z3234⟩⟩,⟨⟨Z695,Z4495,(R (R Z7797 u40 40) u44 44),Z695⟩,⟨Z1755,Z5312,Z1755,Z1755⟩,⟨(R u49 Z2494 49),Z6156,(R u49 Z2494 49),(R u49 Z2494 49)⟩,⟨Z3467,(R Z6831 u40 40),Z3467,Z3467⟩⟩⟩,⟨⟨⟨Z155,Z3759,(R Z7267 u40 40),Z155⟩,⟨(R Z1118 u24 24),(R (R Z4938 u84 84) u87 87),(R Z1118 u24 24),(R Z1118 u24 24)⟩,⟨(R u39 Z1996 39),(R Z5508 u86 86),(R u39 Z1996 39),(R u39 Z1996 39)⟩,⟨Z2734,Z6360,Z2734,Z2734⟩⟩,⟨⟨(R u65 Z440 65),Z4114,(R (R Z7454 u44 44) u80 80),(R u65 Z440 65)⟩,⟨Z1385,Z5071,Z1385,Z1385⟩,⟨Z2235,Z5691,Z2235,Z2235⟩,⟨Z2992,Z6546,Z2992,Z2992⟩⟩,⟨⟨Z560,(R Z4294 u84 84),(R Z7580 u40 40),Z560⟩,⟨(R u29 Z1508 29),(R (R Z5194 u84 84) u87 87),(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u109 Z2360 109),Z5978,(R u109 Z2360 109),(R u109 Z2360 109)⟩,⟨(R u96 Z3294 96),Z6684,(R u96 Z3294 96),(R u96 Z3294 96)⟩⟩,⟨⟨(R Z772 u80 80),Z4596,(R Z7829 u44 44),(R Z772 u80 80)⟩,⟨Z1818,(R (R (R Z5349 u60 60) u84 84) u124 124),Z1818,Z1818⟩,⟨(R u113 Z2518 113),Z6210,(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨Z3533,(R Z6863 u44 44),Z3533,Z3533⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p35865 ok35865)
