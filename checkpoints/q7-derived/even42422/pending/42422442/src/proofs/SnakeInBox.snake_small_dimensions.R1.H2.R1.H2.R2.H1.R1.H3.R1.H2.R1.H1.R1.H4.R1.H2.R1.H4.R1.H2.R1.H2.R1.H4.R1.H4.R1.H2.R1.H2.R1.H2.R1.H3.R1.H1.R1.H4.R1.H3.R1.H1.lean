import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H4_R1_H3_R1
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
private def s31258 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3293455) (lf 9076861016248450646038) (lf 57349)) (node (lf 10625756967207180632080) (lf 98959536357392) (lf 10625756967207180632080) (lf 10625756967207180632080)) (node (lf 141300197728433) (lf 123157516910646) (lf 141300197728433) (lf 141300197728433)) (node (lf 1892581) (lf 1071965573368102982) (lf 1892581) (lf 1892581))) (node (node (lf 13355901063) (lf 3195235) (lf 9445777892120896274470) (lf 13355901063)) (node (lf 103915728511141) (lf 1080976068271767568) (lf 103915728511141) (lf 103915728511141)) (node (lf 128107132035269) (lf 1153006725885853704) (lf 128107132035269) (lf 128107132035269)) (node (lf 1080992019110461640) (lf 9445399573259522048008) (lf 1080992019110461640) (lf 1080992019110461640))) (node (node (lf 44531361898509) (lf 123158389325840) (lf 9445777915210640457808) (lf 44531361898509)) (node (lf 131953275027628) (lf 17046683672) (lf 131953275027628) (lf 131953275027628)) (node (lf 12396716465226405969936) (lf 1130517865612050452) (lf 12396716465226405969936) (lf 12396716465226405969936)) (node (lf 132507192107241) (lf 9002947931467330224136) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 118208171532423) (lf 963877534184423468) (lf 118208171532423) (lf 118208171532423)) (node (lf 35737953558553) (lf 116558836432926) (lf 35737953558553) (lf 35737953558553)) (node (lf 778333) (lf 1130534359494672422) (lf 778333) (lf 778333)) (node (lf 17248985321) (lf 7231862348601457147924) (lf 17248985321) (lf 17248985321)))) (node (node (node (lf 1138823) (lf 3326247) (lf 8707655926492527198244) (lf 1138823)) (node (lf 1026915284114751620) (lf 918820090991050768) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 1613893) (lf 117661166649416) (lf 1613893) (lf 1613893)) (node (lf 7315726437) (lf 1153059507275825232) (lf 7315726437) (lf 7315726437))) (node (node (lf 13422895236) (lf 3244399) (lf 8707908134668730171440) (lf 13422895236)) (node (lf 26941189316623) (lf 900805692213133336) (lf 26941189316623) (lf 26941189316623)) (node (lf 59928551661581) (lf 1130511268005314572) (lf 59928551661581) (lf 59928551661581)) (node (lf 132507057823917) (lf 7674584199774221926408) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 5436219409) (lf 109964249595928) (lf 5436219409) (lf 5436219409)) (node (lf 31339638464533) (lf 7527082315773431414812) (lf 31339638464533) (lf 31339638464533)) (node (lf 16309215443) (lf 1130511268676403222) (lf 16309215443) (lf 16309215443)) (node (lf 132506789224625) (lf 7674512144379207122956) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 31337759285257) (lf 12080930868) (lf 31337759285257) (lf 31337759285257)) (node (lf 1548467) (lf 8855301941074556616748) (lf 1548467) (lf 1548467)) (node (lf 2056395) (lf 1062946276330831899) (lf 2056395) (lf 2056395)) (node (lf 70927023792239) (lf 8560172037099036901396) (lf 70927023792239) (lf 70927023792239)))) (node (node (node (lf 4630618117) (lf 3195205) (lf 9445615761434799013924) (lf 4630618117)) (node (lf 3288653833) (lf 900814488306286608) (lf 3288653833) (lf 3288653833)) (node (lf 12027736542807803314182) (lf 698134917183275016) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 15369543845) (lf 1153059509154873452) (lf 15369543845) (lf 15369543845))) (node (node (lf 81000834017446539126980612) (lf 3252619) (lf 9445624779629170049080) (lf 81000834017446539126980612)) (node (lf 131403384971431) (lf 1080959575597105176) (lf 131403384971431) (lf 131403384971431)) (node (lf 8117504253868195217548) (lf 1130494775464869902) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 17114734831) (lf 7305703361494888349704) (lf 17114734831) (lf 17114734831))) (node (node (lf 46732801155093) (lf 878307490923020316) (lf 46732801155093) (lf 46732801155093)) (node (lf 9002839869819446395028) (lf 8265060165114212745244) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 16443416725) (lf 792723704772952100) (lf 16443416725) (lf 16443416725)) (node (lf 1675403390463279156) (lf 7305703363693911605260) (lf 1675403390463279156) (lf 1675403390463279156))) (node (node (lf 990895282651873428) (lf 13423370312) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 4094074925) (lf 7527172397661583638574) (lf 4094074925) (lf 4094074925)) (node (lf 8523604055) (lf 936849887965347896) (lf 8523604055) (lf 8523604055)) (node (lf 17249067249) (lf 6789140491931134230550) (lf 17249067249) (lf 17249067249)))) (node (node (node (lf 1543577607) (lf 3178833) (lf 9076861023945032040484) (lf 1543577607)) (node (lf 3154485291) (lf 1144013269854748688) (lf 3154485291) (lf 3154485291)) (node (lf 44535120437257) (lf 882790748243132424) (lf 44535120437257) (lf 44535120437257)) (node (lf 16040911047) (lf 6051171642093026263048) (lf 16040911047) (lf 16040911047))) (node (node (lf 25840603750411) (lf 89620666875920) (lf 8707908145663846449220) (lf 25840603750411)) (node (lf 62125695688721) (lf 1008911876090232856) (lf 62125695688721) (lf 62125695688721)) (node (lf 1071978771065159878) (lf 1130537656418992142) (lf 1071978771065159878) (lf 1071978771065159878)) (node (lf 70926084202577) (lf 7674728314962298044424) (lf 70926084202577) (lf 70926084202577))) (node (node (lf 954862087049461892) (lf 864780749256523806) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 101717107859607) (lf 7084360459103108497438) (lf 101717107859607) (lf 101717107859607)) (node (lf 14430036119) (lf 1153059504323035172) (lf 14430036119) (lf 14430036119)) (node (lf 17114783975) (lf 6789140487533087719438) (lf 17114783975) (lf 17114783975))) (node (node (lf 2080579601) (lf 14362001475) (lf 2080579601) (lf 2080579601)) (node (lf 12953575583) (lf 9371900851529957670964) (lf 12953575583) (lf 12953575583)) (node (lf 17248821471) (lf 1130531062973005892) (lf 17248821471) (lf 17248821471)) (node (lf 3318163) (lf 8781478923887937257494) (lf 3318163) (lf 3318163))))) (node (node (node (node (lf 286727) (lf 3162391) (lf 7231871364596804927524) (lf 286727)) (node (lf 1368227) (lf 112155286503440) (lf 1368227) (lf 1368227)) (node (lf 1153027620231151800) (lf 9371864829330008408128) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 1876131) (lf 1153059506604736582) (lf 1876131) (lf 1876131))) (node (node (lf 4899020807) (lf 3178857) (lf 7305739412282139934768) (lf 4899020807)) (node (lf 130304812916909) (lf 1080981565829988368) (lf 130304812916909) (lf 130304812916909)) (node (lf 15638077641) (lf 698139315498287116) (lf 15638077641) (lf 15638077641)) (node (lf 16040943787) (lf 7305586267904576503816) (lf 16040943787) (lf 16040943787))) (node (node (lf 3288473615) (lf 1597456) (lf 9076861061328427384936) (lf 3288473615)) (node (lf 3691421747) (lf 8264852999531353325596) (lf 3691421747) (lf 3691421747)) (node (lf 15101206733) (lf 1130533258775068692) (lf 15101206733) (lf 15101206733)) (node (lf 141303419363561) (lf 9003056017858387312648) (lf 141303419363561) (lf 141303419363561))) (node (node (lf 963870386419851410) (lf 1080971124496269356) (lf 963870386419851410) (lf 963870386419851410)) (node (lf 4362543129) (lf 123155906297886) (lf 4362543129) (lf 4362543129)) (node (lf 1827037) (lf 1153012774474874918) (lf 1827037) (lf 1827037)) (node (lf 16443580601) (lf 7305658332095684329492) (lf 16443580601) (lf 16443580601)))) (node (node (node (lf 1204363) (lf 3457325) (lf 9445525689442251440164) (lf 1204363)) (node (lf 88859811120685952352403462) (lf 10469212176) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 97926681115941660810297348) (lf 139651399532616) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 7315693637) (lf 1130534363923857512) (lf 7315693637) (lf 7315693637))) (node (node (lf 13624254603) (lf 3408241) (lf 9076861030542101807152) (lf 13624254603)) (node (lf 91277957943850287122169894) (lf 10469212184) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 130306155323595) (lf 1130517865075179532) (lf 130306155323595) (lf 130306155323595)) (node (lf 8855504637150434525356) (lf 9445471630853560107016) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 10134659219) (lf 117660831105048) (lf 10134659219) (lf 10134659219)) (node (lf 93089501971846011145191444) (lf 7527091322972686172188) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 1744981) (lf 1044920335768289302) (lf 1744981) (lf 1744981)) (node (lf 8892402629997261095088) (lf 6493992581253686394892) (lf 8892402629997261095088) (lf 8892402629997261095088))) (node (node (lf 253979) (lf 12215148598) (lf 253979) (lf 253979)) (node (lf 1564851) (lf 8265060173910305767468) (lf 1564851) (lf 1564851)) (node (lf 6510321749) (lf 1071953478740197424) (lf 6510321749) (lf 6510321749)) (node (lf 141304358953199) (lf 8560181044298291658772) (lf 141304358953199) (lf 141304358953199)))) (node (node (node (lf 10000343173) (lf 3342661) (lf 9076689887159191650340) (lf 10000343173)) (node (lf 7046750217) (lf 1144008871808172048) (lf 7046750217) (lf 7046750217)) (node (lf 127007083520135) (lf 698139315229851656) (lf 127007083520135) (lf 127007083520135)) (node (lf 7047274567) (lf 1130538762775740532) (lf 7047274567) (lf 7047274567))) (node (node (lf 95118293049477) (lf 3449251) (lf 9445777902016500924472) (lf 95118293049477)) (node (lf 7010555477762724118670) (lf 900818886352863256) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 8707854109071898083468) (lf 1130504671069667342) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 17114718439) (lf 9002803816279254106120) (lf 17114718439) (lf 17114718439))) (node (node (lf 83418980840614172431630340) (lf 954870333855924252) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 31339772698647) (lf 8265096193911231774748) (lf 31339772698647) (lf 31339772698647)) (node (lf 1761367) (lf 882795697320525860) (lf 1761367) (lf 1761367)) (node (lf 16443662517) (lf 8707691942095406694412) (lf 16443662517) (lf 16443662517))) (node (node (lf 2080563215) (lf 1008918479804039244) (lf 2080563215) (lf 2080563215)) (node (lf 12953559213) (lf 9371900848231422787630) (lf 12953559213) (lf 12953559213)) (node (lf 17114603743) (lf 1062950677531951160) (lf 17114603743) (lf 17114603743)) (node (lf 141304358772929) (lf 8560027923010472411158) (lf 141304358772929) (lf 141304358772929)))) (node (node (node (lf 2617368583) (lf 3391829) (lf 8560081975002093977638) (lf 2617368583)) (node (lf 1417261) (lf 12214255632) (lf 1417261) (lf 1417261)) (node (lf 12101532530700077006856) (lf 936833943771676680) (lf 12101532530700077006856) (lf 12101532530700077006856)) (node (lf 15503777959) (lf 5534689829625983565832) (lf 15503777959) (lf 15503777959))) (node (node (lf 9961448981879765196806) (lf 107212987154448) (lf 8560226107782356140102) (lf 9961448981879765196806)) (node (lf 62126769446957) (lf 963880277192015896) (lf 62126769446957) (lf 62126769446957)) (node (lf 1071978771065127054) (lf 1130493676355878932) (lf 1071978771065127054) (lf 1071978771065127054)) (node (lf 62129722695761) (lf 9002893888271801679880) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 47830836387863) (lf 918821190502998046) (lf 47830836387863) (lf 47830836387863)) (node (lf 105015642742935) (lf 100066161770526) (lf 105015642742935) (lf 105015642742935)) (node (lf 135804116066455) (lf 1130504672680280102) (lf 135804116066455) (lf 135804116066455)) (node (lf 16577650871) (lf 8560027918612425900046) (lf 16577650871) (lf 16577650871))) (node (node (lf 6509813777) (lf 16107044899) (lf 6509813777) (lf 6509813777)) (node (lf 17114325175) (lf 131953475846196) (lf 17114325175) (lf 17114325175)) (node (lf 1153045214564942032) (lf 1130534361507938372) (lf 1153045214564942032) (lf 1153045214564942032)) (node (lf 3178761) (lf 8560172038198548529174) (lf 3178761) (lf 3178761))))) (node (node (node (node (lf 286739) (lf 3375389) (lf 8707610890496253411364) (lf 286739)) (node (lf 3557138469) (lf 139646432641040) (lf 3557138469) (lf 3557138469)) (node (lf 565315) (lf 8855446067257749012544) (lf 565315) (lf 565315)) (node (lf 1892515) (lf 1130533262801600592) (lf 1892515) (lf 1892515))) (node (node (lf 4899086345) (lf 3178861) (lf 9076626843361478115376) (lf 4899086345)) (node (lf 130304812884109) (lf 1144037459110920208) (lf 130304812884109) (lf 130304812884109)) (node (lf 8560226109437932765320) (lf 738675560435449868) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 13429734148749317144652) (lf 8781325793804024987656) (lf 13429734148749317144652) (lf 13429734148749317144652))) (node (node (lf 26939175837705) (lf 89620801110040) (lf 26939175837705) (lf 26939175837705)) (node (lf 12282388627) (lf 6715389547731715719196) (lf 12282388627) (lf 12282388627)) (node (lf 16175079633) (lf 1130538756333289492) (lf 16175079633) (lf 16175079633)) (node (lf 132507191877809) (lf 9003074032256896827400) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 1677910037) (lf 864786796906020910) (lf 1677910037) (lf 1677910037)) (node (lf 12953526453) (lf 7084333445201925619756) (lf 12953526453) (lf 12953526453)) (node (lf 1810587) (lf 882802294390292528) (lf 1810587) (lf 1810587)) (node (lf 2105529) (lf 7305739396888977145876) (lf 2105529) (lf 2105529)))) (node (node (node (lf 1597587) (lf 3424567) (lf 8560118002699601379364) (lf 1597587)) (node (lf 1035923583015338118) (lf 864777994168942608) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 8412670172896167502018) (lf 123158993305676) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 16443580645) (lf 1153049058358591592) (lf 16443580645) (lf 16443580645))) (node (node (lf 1155085) (lf 3195253) (lf 7674728341350577111096) (lf 1155085)) (node (lf 97318524510375) (lf 864777994168942616) (lf 97318524510375) (lf 97318524510375)) (node (lf 121510062301381) (lf 1130533258238197772) (lf 121510062301381) (lf 121510062301381)) (node (lf 1957999) (lf 7305658325498614562824) (lf 1957999) (lf 1957999))) (node (node (lf 14161207443) (lf 548888) (lf 14161207443) (lf 14161207443)) (node (lf 103916265447573) (lf 7822284264148849655836) (lf 103916265447573) (lf 103916265447573)) (node (lf 14295916741) (lf 1071941933532561430) (lf 14295916741) (lf 14295916741)) (node (lf 1990771) (lf 7674584201973245181964) (lf 1990771) (lf 1990771))) (node (node (lf 1269899) (lf 12886237248) (lf 1269899) (lf 1269899)) (node (lf 1466539) (lf 8264952088618760306734) (lf 1466539) (lf 1466539)) (node (lf 15101305045) (lf 1107982275759226928) (lf 15101305045) (lf 15101305045)) (node (lf 9445881521099733975230) (lf 8560226080294565445652) (lf 9445881521099733975230) (lf 9445881521099733975230)))) (node (node (node (lf 11074117765) (lf 3260743) (lf 8781587017975575740452) (lf 11074117765)) (node (lf 3825508361) (lf 900815587817930768) (lf 3825508361) (lf 3825508361)) (node (lf 1646665) (lf 738675560167014408) (lf 1646665) (lf 1646665)) (node (lf 7986798663) (lf 6493884492663606050824) (lf 7986798663) (lf 7986798663))) (node (node (lf 774704907278172292) (lf 3359103) (lf 8560181070686570725444) (lf 774704907278172292)) (node (lf 1450033) (lf 12080021528) (lf 1450033) (lf 1450033)) (node (lf 14966988999) (lf 1130512367651176462) (lf 14966988999) (lf 14966988999)) (node (lf 1974385) (lf 7674674271766769500168) (lf 1974385) (lf 1974385))) (node (node (lf 117110136283283) (lf 10940022812) (lf 117110136283283) (lf 117110136283283)) (node (lf 93694038668630720082395158) (lf 117658213859356) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 12618104422856248672278) (lf 1130517866685792292) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 2023543) (lf 8560226075896518934540) (lf 2023543) (lf 2023543))) (node (node (lf 999886538786652302) (lf 13691805772) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 12684992669) (lf 7822284277342989189172) (lf 12684992669) (lf 12684992669)) (node (lf 14967038111) (lf 1130537659237564472) (lf 14967038111) (lf 14967038111)) (node (lf 141303419248833) (lf 7231871356900223533078) (lf 141303419248833) (lf 141303419248833)))) (node (node (node (lf 9597689991) (lf 3490135) (lf 8560118003799113007142) (lf 9597689991)) (node (lf 59926403915789) (lf 1008911876090232848) (lf 59926403915789) (lf 59926403915789)) (node (lf 110514274869385) (lf 1062934733338279944) (lf 110514274869385) (lf 110514274869385)) (node (lf 7047258185) (lf 7231790284410349322248) (lf 7047258185) (lf 7047258185))) (node (node (lf 96217938911367) (lf 105564055535632) (lf 8707908146763358076998) (lf 96217938911367)) (node (lf 7583703057) (lf 13690830872) (lf 7583703057) (lf 7583703057)) (node (lf 62127843418185) (lf 1130500273425743892) (lf 62127843418185) (lf 62127843418185)) (node (lf 62129722499121) (lf 8560181037701221892104) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 84022336846697872777953286) (lf 10603749406) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 9076653869361651925142) (lf 8855301933377975222302) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1761493) (lf 1130512369261789222) (lf 1761493) (lf 1761493)) (node (lf 16577896681) (lf 9076861011850404134926) (lf 16577896681) (lf 16577896681))) (node (node (lf 6509797401) (lf 1144046259834699888) (lf 6509797401) (lf 6509797401)) (node (lf 4362543153) (lf 7822284278442500816950) (lf 4362543153) (lf 4362543153)) (node (lf 827459) (lf 1130538759554515012) (lf 827459) (lf 827459)) (node (lf 3178765) (lf 8560181045397803286550) (lf 3178765) (lf 3178765))))) (node (node (node (node (lf 1138821) (lf 3326245) (lf 7231916400593078714404) (lf 1138821)) (node (lf 125905692565637) (lf 810733698323546128) (lf 125905692565637) (lf 125905692565637)) (node (lf 1614019) (lf 8855355999663247949896) (lf 1614019) (lf 1614019)) (node (lf 1990851) (lf 1130537660848177232) (lf 1990851) (lf 1990851))) (node (node (lf 109960357789828) (lf 3309933) (lf 9445624775231123537968) (lf 109960357789828)) (node (lf 8707709976289488486540) (lf 711654505045000216) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 1679437) (lf 1130500272888872972) (lf 1679437) (lf 1679437)) (node (lf 13429734148748914294828) (lf 6493992579054663139336) (lf 13429734148748914294828) (lf 13429734148748914294828))) (node (node (lf 44533509398541) (lf 100066497314840) (lf 44533509398541) (lf 44533509398541)) (node (lf 1482805) (lf 94568469331996) (lf 1482805) (lf 1482805)) (node (lf 132506252353737) (lf 792718756635082774) (lf 132506252353737) (lf 132506252353737)) (node (lf 141303419347153) (lf 9445840926023005159432) (lf 141303419347153) (lf 141303419347153))) (node (node (lf 3825410071) (lf 11678277678) (lf 3825410071) (lf 3825410071)) (node (lf 516139) (lf 98967589650476) (lf 516139) (lf 516139)) (node (lf 1826971) (lf 936845489918836784) (lf 1826971) (lf 1826971)) (node (lf 2089211) (lf 9002839851673342902292) (lf 2089211) (lf 2089211)))) (node (node (node (lf 1409359877) (lf 3440955) (lf 7674728330355460833316) (lf 1409359877)) (node (lf 3825524773) (lf 1080950779503951888) (lf 3825524773) (lf 3825524773)) (node (lf 8412670172895966150788) (lf 131955757547606) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 15906676933) (lf 1099008061853302892) (lf 15906676933) (lf 15906676933))) (node (node (lf 42334217707533) (lf 3342709) (lf 9445615772429915291704) (lf 42334217707533)) (node (lf 131403519221927) (lf 918828887084204056) (lf 131403519221927) (lf 131403519221927)) (node (lf 130306960629957) (lf 1153059502712422412) (lf 130306960629957) (lf 130306960629957)) (node (lf 16175194347) (lf 8781397851398063046664) (lf 16175194347) (lf 16175194347))) (node (node (lf 29139004465171) (lf 711654507528044572) (lf 29139004465171) (lf 29139004465171)) (node (lf 134702322458773) (lf 9371810766343270563868) (lf 134702322458773) (lf 134702322458773)) (node (lf 14832804037) (lf 1153059503383511062) (lf 14832804037) (lf 14832804037)) (node (lf 16577880243) (lf 7231871351402665394188) (lf 16577880243) (lf 16577880243))) (node (node (lf 103914386137229) (lf 918844286085726280) (lf 103914386137229) (lf 103914386137229)) (node (lf 2056363) (lf 7527136368864564609070) (lf 2056363) (lf 2056363)) (node (lf 14832803997) (lf 882806692436803640) (lf 14832803997) (lf 14832803997)) (node (lf 70927023743073) (lf 9076861015148939018260) (lf 70927023743073) (lf 70927023743073)))) (node (node (node (lf 13221798021) (lf 3457353) (lf 8707908128071660404772) (lf 13221798021)) (node (lf 7046897713) (lf 1144009971319816208) (lf 7046897713) (lf 7046897713)) (node (lf 57729796874311) (lf 792718755695558664) (lf 57729796874311) (lf 57729796874311)) (node (lf 16577798375) (lf 8559919828922833928200) (lf 16577798375) (lf 16577798375))) (node (node (lf 7527046286980775231620) (lf 3506559) (lf 8560226106682844512324) (lf 7527046286980775231620)) (node (lf 3288719377) (lf 12214255640) (lf 3288719377) (lf 3288719377)) (node (lf 16040730767) (lf 1062934733740933134) (lf 16040730767) (lf 16040730767)) (node (lf 62129856946225) (lf 9002839845076273135624) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 117110136283269) (lf 878296495940796446) (lf 117110136283269) (lf 117110136283269)) (node (lf 93696104730989123407757334) (lf 7527046288075924013086) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 14430134423) (lf 1071946881670430756) (lf 14430134423) (lf 14430134423)) (node (lf 13798732086116386390070) (lf 9445795892225754628108) (lf 13798732086116386390070) (lf 13798732086116386390070))) (node (node (lf 2080612377) (lf 14227767363) (lf 2080612377) (lf 2080612377)) (node (lf 8523341871) (lf 7822338320538517733428) (lf 8523341871) (lf 8523341871)) (node (lf 1843297) (lf 1130512371275055172) (lf 1843297) (lf 1843297)) (node (lf 3195139) (lf 9445525681745670045718) (lf 3195139) (lf 3195139)))) (node (node (node (lf 10134610055) (lf 3318163) (lf 8707745999584586399782) (lf 10134610055)) (node (lf 97318390292645) (lf 954873077803057168) (lf 97318390292645) (lf 97318390292645)) (node (lf 15638012103) (lf 1098963530357309448) (lf 15638012103) (lf 15638012103)) (node (lf 132506789404873) (lf 8707529810309797806088) (lf 132506789404873) (lf 132506789404873))) (node (node (lf 783713206178758790) (lf 112163272884240) (lf 9445840960107865620550) (lf 783713206178758790)) (node (lf 132504104607919) (lf 14362001432) (lf 132504104607919) (lf 132504104607919)) (node (lf 62127843385361) (lf 1130511268542185492) (lf 62127843385361) (lf 62127843385361)) (node (lf 70926083956785) (lf 9445624753240890982408) (lf 70926083956785) (lf 70926083956785))) (node (node (lf 84023517546408279781031942) (lf 864785697394393132) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 1515577) (lf 7896125284738862252062) (lf 1515577) (lf 1515577)) (node (lf 1843413) (lf 1130531060959739942) (lf 1843413) (lf 1843413)) (node (lf 17249001657) (lf 8707538824106122330132) (lf 17249001657) (lf 17249001657))) (node (node (lf 4362280977) (lf 85763786211344) (lf 4362280977) (lf 4362280977)) (node (lf 106115691389105) (lf 109963377180726) (lf 106115691389105) (lf 106115691389105)) (node (lf 942187) (lf 1044943975603830854) (lf 942187) (lf 942187)) (node (lf 3162383) (lf 8707800033984021921814) (lf 3162383) (lf 3162383)))))) (node (node (node (node (node (lf 90117) (lf 3457297) (lf 9445795897723312766998) (lf 90117)) (node (lf 303139) (lf 100059182202896) (lf 303139) (lf 303139)) (node (lf 141300197695665) (lf 131953610063926) (lf 141300197695665) (lf 141300197695665)) (node (lf 1925349) (lf 1130534361642156102) (lf 1925349) (lf 1925349))) (node (node (lf 13356032135) (lf 3228003) (lf 9076861025044543668262) (lf 13356032135)) (node (lf 97318390243469) (lf 13690830864) (lf 97318390243469) (lf 97318390243469)) (node (lf 114912455598217) (lf 1153059502443986952) (lf 114912455598217) (lf 114912455598217)) (node (lf 1925227) (lf 6124994647185017716744) (lf 1925227) (lf 1925227))) (node (node (lf 1140973577) (lf 131954482479120) (lf 8781713142954398154832) (lf 1140973577)) (node (lf 1080969475564880044) (lf 6715326497336932417564) (lf 1080969475564880044) (lf 1080969475564880044)) (node (lf 12396716473473078722576) (lf 1044920335634071572) (lf 12396716473473078722576) (lf 12396716473473078722576)) (node (lf 141303419363565) (lf 9076734907762302648328) (lf 141303419363565) (lf 141303419363565))) (node (node (lf 118209782210711) (lf 1008900885470511148) (lf 118209782210711) (lf 118209782210711)) (node (lf 3825655833) (lf 8265105202209998159902) (lf 3825655833) (lf 3825655833)) (node (lf 778315) (lf 1098969578946330662) (lf 778315) (lf 778315)) (node (lf 2105589) (lf 7305649324896429572116) (lf 2105589) (lf 2105589)))) (node (node (node (lf 1204359) (lf 3375405) (lf 8781442902787499622436) (lf 1204359)) (node (lf 1026919682161262724) (lf 954848888546885648) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 46734412161093) (lf 123158724870216) (lf 46734412161093) (lf 46734412161093)) (node (lf 7852597349) (lf 1062977065811017832) (lf 7852597349) (lf 7852597349))) (node (node (lf 1138699) (lf 3285391) (lf 8781695110963702595632) (lf 1138699)) (node (lf 61026184060967) (lf 954848888546885656) (lf 61026184060967) (lf 61026184060967)) (node (lf 100344237589254090412032012) (lf 891797947766325260) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 132507057627309) (lf 8560027915313891016712) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 82209907429028706310520840) (lf 112155286855704) (lf 82209907429028706310520840) (lf 82209907429028706310520840)) (node (lf 64325255864357) (lf 8264952078723155656732) (lf 64325255864357) (lf 64325255864357)) (node (lf 14430134419) (lf 891797948437413910) (lf 14430134419) (lf 14430134419)) (node (lf 141303419117745) (lf 8707529812508821061644) (lf 141303419117745) (lf 141303419117745))) (node (node (lf 3825410057) (lf 1144013272338382900) (lf 3825410057) (lf 3825410057)) (node (lf 1548459) (lf 7527172396562072010796) (lf 1548459) (lf 1548459)) (node (lf 1663131) (lf 1062946279485440048) (lf 1663131) (lf 1663131)) (node (lf 115457138711704186634616894) (lf 8707745989688981749780) (lf 115457138711704186634616894) (lf 115457138711704186634616894)))) (node (node (node (lf 4630683653) (lf 3227973) (lf 7674737337554715590692) (lf 4630683653)) (node (lf 7046832167) (lf 918828887084204048) (lf 7046832167) (lf 7046832167)) (node (lf 98531217821732469624815622) (lf 1130480481410842632) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 1892455) (lf 1130537662861443182) (lf 1892455) (lf 1892455))) (node (node (lf 81000834017453136398098436) (lf 3277175) (lf 8560226100085774745656) (lf 81000834017453136398098436)) (node (lf 131403384971407) (lf 11677319192) (lf 131403384971407) (lf 131403384971407)) (node (lf 8707800064226900869260) (lf 792718756098211854) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 140203907735727) (lf 7674638242969750470664) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 29139004465157) (lf 900827138327379996) (lf 29139004465157) (lf 29139004465157)) (node (lf 9002857884217955877012) (lf 8855355975473992138780) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 121510330671253) (lf 1130500274499485732) (lf 121510330671253) (lf 121510330671253)) (node (lf 1675403390463148084) (lf 7674638245168773726220) (lf 1675403390463148084) (lf 1675403390463148084))) (node (node (lf 990895282651873420) (lf 1144024269602144328) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 4094074909) (lf 7822320302841473335342) (lf 4094074909) (lf 4094074909)) (node (lf 6376054815) (lf 1130517868027969592) (lf 6376054815) (lf 6376054815)) (node (lf 17249067233) (lf 7231862349700968775702) (lf 17249067233) (lf 17249067233)))) (node (node (node (lf 2617319431) (lf 3211601) (lf 9445795905419894161444) (lf 2617319431)) (node (lf 11745468587) (lf 864791188308672528) (lf 11745468587) (lf 11745468587)) (node (lf 57729259970569) (lf 1130511267736879112) (lf 57729259970569) (lf 57729259970569)) (node (lf 16040911015) (lf 6124958618387998687240) (lf 16040911015) (lf 16040911015))) (node (node (lf 81604190059559036492267526) (lf 85766403489808) (lf 9076843027138708570180) (lf 81604190059559036492267526)) (node (lf 4362477613) (lf 1080969471201902616) (lf 4362477613) (lf 4362477613)) (node (lf 999913480043151502) (lf 1153059502846640142) (lf 999913480043151502) (lf 999913480043151502)) (node (lf 70926084202545) (lf 8560172030501967134728) (lf 70926084202545) (lf 70926084202545))) (node (node (lf 954862087519248516) (lf 878307491057238046) (lf 954862087519248516) (lf 954862087519248516)) (node (lf 135802102669479) (lf 98966650126366) (lf 135802102669479) (lf 135802102669479)) (node (lf 16577650839) (lf 792724804284579878) (lf 16577650839) (lf 16577650839)) (node (lf 17114783959) (lf 7231862345302922264590) (lf 17114783959) (lf 17114783959))) (node (node (lf 4362330137) (lf 15033720928) (lf 4362330137) (lf 4362330137)) (node (lf 17114341567) (lf 8855446060660679245876) (lf 17114341567) (lf 17114341567)) (node (lf 15101305041) (lf 1062957274601717828) (lf 15101305041) (lf 15101305041)) (node (lf 3326211) (lf 9076626829067826954262) (lf 3326211) (lf 3326211))))) (node (node (node (node (lf 155659) (lf 3277079) (lf 7305658340891777351716) (lf 155659)) (node (lf 1400995) (lf 123151744958480) (lf 1400995) (lf 1400995)) (node (lf 1153027620231151792) (lf 8855392024062220468288) (lf 1153027620231151792) (lf 1153027620231151792)) (node (lf 1925351) (lf 1044949473161969744) (lf 1925351) (lf 1925351))) (node (node (lf 1140924421) (lf 3211625) (lf 7674674293757002055728) (lf 1140924421)) (node (lf 130304007577741) (lf 14362001424) (lf 130304007577741) (lf 130304007577741)) (node (lf 14027399305) (lf 1130484879725854732) (lf 14027399305) (lf 14027399305)) (node (lf 9224444023324234301610) (lf 7674521149379438624776) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 5435957263) (lf 89620666875928) (lf 9076870070726705397868) (lf 5435957263)) (node (lf 12282405043) (lf 8855148809891132719132) (lf 12282405043) (lf 12282405043)) (node (lf 16174948557) (lf 1071941933398343700) (lf 16174948557) (lf 16174948557)) (node (lf 132507192074449) (lf 9076842994153359736840) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 963870385950048390) (lf 11544059948) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 106115288719541) (lf 131951999451166) (lf 106115288719541) (lf 106115288719541)) (node (lf 1810643) (lf 1153059504457252902) (lf 1810643) (lf 1810643)) (node (lf 2007225) (lf 6789194534027151147028) (lf 2007225) (lf 2007225)))) (node (node (node (lf 1335435) (lf 3359023) (lf 7231952429390097743908) (lf 1335435)) (node (lf 100617059360903) (lf 1144000075715018768) (lf 100617059360903) (lf 100617059360903)) (node (lf 97926681115943859833552900) (lf 116561923440716) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 7852564549) (lf 1130537662458789992) (lf 7852564549) (lf 7852564549))) (node (node (lf 11476787339) (lf 3457393) (lf 9445831940813982957616) (lf 11476787339)) (node (lf 91277957880799342247591950) (lf 1144000075715018776) (lf 91277957880799342247591950) (lf 91277957880799342247591950)) (node (lf 114912724082829) (lf 1044920335097200652) (lf 114912724082829) (lf 114912724082829)) (node (lf 1080994218401956012) (lf 6494001586253917896712) (lf 1080994218401956012) (lf 1080994218401956012))) (node (node (lf 12013707411) (lf 123156241842200) (lf 12013707411) (lf 12013707411)) (node (lf 101716973740197) (lf 7822239228152575868956) (lf 101716973740197) (lf 101716973740197)) (node (lf 64327135043605) (lf 1130531059885998102) (lf 64327135043605) (lf 64327135043605)) (node (lf 9445818464107209818288) (lf 6789140486433576091660) (lf 9445818464107209818288) (lf 9445818464107209818288))) (node (node (lf 1286299) (lf 900827140743299136) (lf 1286299) (lf 1286299)) (node (lf 1564843) (lf 8855355984270085161004) (lf 1564843) (lf 1564843)) (node (lf 6510321741) (lf 1130534360165761072) (lf 6510321741) (lf 6510321741)) (node (lf 141304358887647) (lf 8707754996888236507156) (lf 141304358887647) (lf 141304358887647)))) (node (node (node (lf 11074084997) (lf 3162439) (lf 9445624768634053771300) (lf 11074084997)) (node (lf 3825606693) (lf 810743593928343568) (lf 3825606693) (lf 3825606693)) (node (lf 15503909063) (lf 1130484879457419272) (lf 15503909063) (lf 15503909063)) (node (lf 7047274535) (lf 1153059509691744372) (lf 7047274535) (lf 7047274535))) (node (node (lf 112710479093893) (lf 3187075) (lf 9076861034940148318264) (lf 112710479093893)) (node (lf 8781505959783715651750) (lf 954862082686615576) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 14027415751) (lf 882790748645785614) (lf 14027415751) (lf 14027415751)) (node (lf 16040911023) (lf 9445525674049088651272) (lf 16040911023) (lf 16040911023))) (node (node (lf 83418980840616371656237060) (lf 963856087936163868) (lf 83418980840616371656237060) (lf 83418980840616371656237060)) (node (lf 65424767508519) (lf 8855392004271011168284) (lf 65424767508519) (lf 65424767508519)) (node (lf 65426780905495) (lf 891802896575283236) (lf 65426780905495) (lf 65426780905495)) (node (lf 16443547829) (lf 8560172032700990390284) (lf 16443547829) (lf 16443547829))) (node (node (lf 86441664369572064459407374) (lf 1080976068271767587) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 12953559197) (lf 123156980039726) (lf 12953559197) (lf 12953559197)) (node (lf 15101321375) (lf 1130533261190987832) (lf 15101321375) (lf 15101321375)) (node (lf 17248952545) (lf 8707601875600417259542) (lf 17248952545) (lf 17248952545)))) (node (node (node (lf 4764852231) (lf 3424597) (lf 9076590809066900946982) (lf 4764852231)) (node (lf 26941055082509) (lf 900825483422728208) (lf 26941055082509) (lf 26941055082509)) (node (lf 114912455614661) (lf 1130517864806744072) (lf 114912455614661) (lf 114912455614661)) (node (lf 9076870068535266164902) (lf 6051198663690790535176) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 96217938911371) (lf 94568939094032) (lf 8707800060372300988486) (lf 96217938911371)) (node (lf 62125695672337) (lf 1080973869248479256) (lf 62125695672337) (lf 62125695672337)) (node (lf 1071978770662473870) (lf 747682760227078164) (lf 1071978770662473870) (lf 1071978770662473870)) (node (lf 62129722695729) (lf 9076680864566774104072) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 47832447000599) (lf 918841536971112478) (lf 47832447000599) (lf 47832447000599)) (node (lf 135801968320663) (lf 7527136360068471586846) (lf 135801968320663) (lf 135801968320663)) (node (lf 9076798001593970114710) (lf 882796796832153638) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 140204310192311) (lf 8707601871202370748430) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 6510092319) (lf 16107462768) (lf 6510092319) (lf 6510092319)) (node (lf 12819226783) (lf 139650057355316) (lf 12819226783) (lf 12819226783)) (node (lf 843877) (lf 1098986071620747332) (lf 843877) (lf 843877)) (node (lf 3211529) (lf 8707745990788493377558) (lf 3211529) (lf 3211529))))) (node (node (node (node (lf 548883) (lf 3473693) (lf 8781397866791225835556) (lf 548883)) (node (lf 88255274414894044026257412) (lf 711654505045000208) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 581699) (lf 123158187999296) (lf 581699) (lf 581699)) (node (lf 1990891) (lf 1071971070926241872) (lf 1990891) (lf 1990891))) (node (node (lf 4899151881) (lf 3195245) (lf 9445561724836340236336) (lf 4899151881)) (node (lf 6936768500368374268044) (lf 16107044880) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 1679563) (lf 747682759690207244) (lf 1679563) (lf 1679563)) (node (lf 13429734148749317144620) (lf 9076473698983914684424) (lf 13429734148749317144620) (lf 13429734148749317144620))) (node (node (lf 44531361882121) (lf 107212987154456) (lf 44531361882121) (lf 44531361882121)) (node (lf 16308953267) (lf 7084324429206577840156) (lf 16308953267) (lf 16308953267)) (node (lf 123709085556937) (lf 1153059503249293332) (lf 123709085556937) (lf 123709085556937)) (node (lf 141303419347177) (lf 9076861008551869251592) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 13745439023113) (lf 954870335063883822) (lf 13745439023113) (lf 13745439023113)) (node (lf 105565532897460) (lf 7527055302971760164908) (lf 105565532897460) (lf 105565532897460)) (node (lf 1827027) (lf 1130511270421233712) (lf 1827027) (lf 1827027)) (node (lf 1908921) (lf 7674674278363839266836) (lf 1908921) (lf 1908921)))) (node (node (node (lf 7158066364012550996100) (lf 3473719) (lf 8707691955289546227748) (lf 7158066364012550996100)) (node (lf 1035927981061849222) (lf 918821190502694928) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 7822338331541218279556) (lf 131955086458956) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 15638241477) (lf 1153059508886437992) (lf 15638241477) (lf 15638241477))) (node (node (lf 24740957888523) (lf 3228021) (lf 8560172056890246201400) (lf 24740957888523)) (node (lf 131403519221931) (lf 1008893184392282136) (lf 131403519221931) (lf 131403519221931)) (node (lf 130306155323589) (lf 1071941932861472780) (lf 130306155323589) (lf 130306155323589)) (node (lf 69826572574767) (lf 7674593206973476683784) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 7748434236364146507923) (lf 1597464) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 101716973625493) (lf 7896071240443822080028) (lf 101716973625493) (lf 101716973625493)) (node (lf 16443416787) (lf 1130534358420930582) (lf 16443416787) (lf 16443416787)) (node (lf 7986913395) (lf 8560027917512914272268) (lf 7986913395) (lf 7986913395))) (node (node (lf 1286173) (lf 12885450816) (lf 1286173) (lf 1286173)) (node (lf 1466523) (lf 7084369475098456277038) (lf 1466523) (lf 1466523)) (node (lf 15101305037) (lf 1130538758212337712) (lf 15101305037) (lf 15101305037)) (node (lf 9445881521099197104318) (lf 8707800032884510294036) (lf 9445881521099197104318) (lf 9445881521099197104318)))) (node (node (node (lf 13221601413) (lf 3293511) (lf 9002947946860493013028) (lf 13221601413)) (node (lf 7046897701) (lf 954858784151683088) (lf 7046897701) (lf 7046897701)) (node (lf 44535120453701) (lf 1130493675550572552) (lf 44535120453701) (lf 44535120453701)) (node (lf 7986798631) (lf 6789032397843495747592) (lf 7986798631) (lf 7986798631))) (node (node (lf 918820095354028164) (lf 3383707) (lf 8707755023276515573828) (lf 918820095354028164)) (node (lf 3288719405) (lf 864791188308672536) (lf 3288719405) (lf 3288719405)) (node (lf 16040730823) (lf 1130517865209397262) (lf 16040730823) (lf 16040730823)) (node (lf 62129856946281) (lf 8560117987306438590472) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 99516339626117) (lf 10469531676) (lf 99516339626117) (lf 99516339626117)) (node (lf 93696104730989123407855654) (lf 123155772080156) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 12618104419007622332438) (lf 1044925283906158628) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 69826975260759) (lf 8707800028486463782924) (lf 69826975260759) (lf 69826975260759))) (node (node (lf 999903581552459926) (lf 1144026466477916236) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 4362592303) (lf 105565196386356) (lf 4362592303) (lf 4362592303)) (node (lf 2089183) (lf 1130538758749208632) (lf 2089183) (lf 2089183)) (node (lf 1157564758318907584) (lf 7674593214670058078230) (lf 1157564758318907584) (lf 1157564758318907584)))) (node (node (node (lf 10134560903) (lf 3359067) (lf 8707691956389057855526) (lf 10134560903)) (node (lf 90671650296583557193433100) (lf 1080969471201902608) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 14027399367) (lf 1130533257969762312) (lf 14027399367) (lf 14027399367)) (node (lf 7584161865) (lf 7305577260705321746440) (lf 7584161865) (lf 7584161865))) (node (node (lf 10671480967) (lf 107215269134352) (lf 9076843028238220197958) (lf 10671480967)) (node (lf 62126769446929) (lf 1008922871206674456) (lf 62126769446929) (lf 62126769446929)) (node (lf 44535388905489) (lf 828747553519894548) (lf 44535388905489) (lf 44535388905489)) (node (lf 70926084153425) (lf 8707754990291166740488) (lf 70926084153425) (lf 70926084153425))) (node (node (lf 84023517438318590189256710) (lf 13087522846) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 9076626847213796245654) (lf 105563719991326) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 1843415) (lf 936839992360697894) (lf 1843415) (lf 1843415)) (node (lf 2023669) (lf 6789077440436839301140) (lf 2023669) (lf 2023669))) (node (node (lf 4362313745) (lf 17046986878) (lf 4362313745) (lf 4362313745)) (node (lf 70922862534705) (lf 8265006136212335362102) (lf 70922862534705) (lf 70922862534705)) (node (lf 876647) (lf 1153029267149291588) (lf 876647) (lf 876647)) (node (lf 3195149) (lf 8707754997987748134934) (lf 3195149) (lf 3195149))))) (node (node (node (node (lf 1204357) (lf 3211559) (lf 7305703376888051138596) (lf 1204357)) (node (lf 125906229436549) (lf 819740897712504848) (lf 125906229436549) (lf 125906229436549)) (node (lf 1630403) (lf 112163608428616) (lf 1630403) (lf 1630403)) (node (lf 1990819) (lf 1107999867945271376) (lf 1990819) (lf 1990819))) (node (node (lf 109960357789828) (lf 3342701) (lf 8560226095687728234544) (lf 109960357789828)) (node (lf 8707709974640019669132) (lf 783712100156669976) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 59928820162629) (lf 828747552983023628) (lf 59928820162629) (lf 59928820162629)) (node (lf 132507057873101) (lf 6789140484234552836104) (lf 132507057873101) (lf 132507057873101))) (node (node (lf 3288473609) (lf 100060054863896) (lf 3288473609) (lf 3288473609)) (node (lf 31339638579237) (lf 7527055294175667142684) (lf 31339638579237) (lf 31339638579237)) (node (lf 1080987069898653896) (lf 1130500273559961622) (lf 1080987069898653896) (lf 1080987069898653896)) (node (lf 141303419347121) (lf 6051171644292049518604) (lf 141303419347121) (lf 141303419347121))) (node (node (lf 31337759301641) (lf 819754099167117364) (lf 31337759301641) (lf 31337759301641)) (node (lf 417835) (lf 7527091331768779194412) (lf 417835) (lf 417835)) (node (lf 1728715) (lf 1130517867491098672) (lf 1728715) (lf 1728715)) (node (lf 2056435) (lf 9076626827968315326484) (lf 2056435) (lf 2056435)))) (node (node (node (lf 2483101701) (lf 3473723) (lf 8560172045895129923620) (lf 2483101701)) (node (lf 2617548809) (lf 10603446288) (lf 2617548809) (lf 2617548809)) (node (lf 1630279) (lf 131956428636256) (lf 1630279) (lf 1630279)) (node (lf 15906676901) (lf 1130537662727225452) (lf 15906676901) (lf 15906676901))) (node (node (lf 42334217805837) (lf 3162487) (lf 7674737348549831868472) (lf 42334217805837)) (node (lf 105015240155279) (lf 11543085080) (lf 105015240155279) (lf 105015240155279)) (node (lf 121509793800333) (lf 1130485979371716622) (lf 121509793800333) (lf 121509793800333)) (node (lf 132507192090799) (lf 9445480638052814864392) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 46731190509587) (lf 878288799225069596) (lf 46731190509587) (lf 46731190509587)) (node (lf 6936804533563976614036) (lf 7527172387765978988572) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 14832803989) (lf 747687700647411739) (lf 14832803989) (lf 14832803989)) (node (lf 9224480056519836713138) (lf 7674593209172499939340) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 121506572181645) (lf 918844288233209928) (lf 121506572181645) (lf 121506572181645)) (node (lf 2056347) (lf 7822284274044454305838) (lf 2056347) (lf 2056347)) (node (lf 14832738461) (lf 1130511270958104632) (lf 14832738461) (lf 14832738461)) (node (lf 70927023743041) (lf 9445795896623801139220) (lf 70927023743041) (lf 70927023743041)))) (node (node (node (lf 7231862348606289805445) (lf 3375437) (lf 8781695104366632828964) (lf 7231862348606289805445)) (node (lf 7046832137) (lf 900818886352863248) (lf 7046832137) (lf 7046832137)) (node (lf 44535120453641) (lf 1130500272620437512) (lf 44535120453641) (lf 44535120453641)) (node (lf 15638257863) (lf 8707493781512778776584) (lf 15638257863) (lf 15638257863))) (node (node (lf 918828892453707908) (lf 131954482479139) (lf 8707800059272789360708) (lf 918828892453707908)) (node (lf 7583703087) (lf 1144014369366392856) (lf 7583703087) (lf 7583703087)) (node (lf 13624729743) (lf 1130533258372415502) (lf 13624729743) (lf 13624729743)) (node (lf 70926084202601) (lf 9076626821371245559816) (lf 70926084202601) (lf 70926084202601))) (node (node (lf 810733704834072708) (lf 783715955963707422) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 101717107957927) (lf 94568603549726) (lf 101717107957927) (lf 101717107957927)) (node (lf 14967038151) (lf 1130534359360454692) (lf 14967038151) (lf 14967038151)) (node (lf 13798700558169410289718) (lf 6051207674188580175886) (lf 13798700558169410289718) (lf 13798700558169410289718))) (node (node (lf 2080612369) (lf 14228676692) (lf 2080612369) (lf 2080612369)) (node (lf 8523341855) (lf 112162266251316) (lf 8523341855) (lf 8523341855)) (node (lf 8657838161) (lf 936856485035114564) (lf 8657838161) (lf 8657838161)) (node (lf 3219847) (lf 7231952421693516349462) (lf 3219847) (lf 3219847)))) (node (node (node (lf 11208351879) (lf 3375457) (lf 7674737338654227218470) (lf 11208351879)) (node (lf 97318390292621) (lf 1080973869248479248) (lf 97318390292621) (lf 97318390292621)) (node (lf 13490512009) (lf 1130537656016338952) (lf 13490512009) (lf 13490512009)) (node (lf 15638257865) (lf 8781316786604770230280) (lf 15638257865) (lf 15638257865))) (node (node (lf 9346855575561) (lf 117653516083216) (lf 8707908152260916215888) (lf 9346855575561)) (node (lf 132504104607917) (lf 1080987063388209176) (lf 132504104607917) (lf 132504104607917)) (node (lf 62128917192721) (lf 891797948303196180) (lf 62128917192721) (lf 62128917192721)) (node (lf 111225344864161882050265136) (lf 8560226073697495678984) (lf 111225344864161882050265136) (lf 111225344864161882050265136))) (node (node (lf 100615985488019) (lf 918828887084204067) (lf 100615985488019) (lf 100615985488019)) (node (lf 3825655861) (lf 8265060166213724373022) (lf 3825655861) (lf 3825655861)) (node (lf 1745097) (lf 1062940781927301158) (lf 1745097) (lf 1745097)) (node (lf 2023657) (lf 9445408587055846572052) (lf 2023657) (lf 2023657))) (node (node (lf 6509764625) (lf 86863432056848) (lf 6509764625) (lf 6509764625)) (node (lf 141300197744825) (lf 7896125297933001785398) (lf 141300197744825) (lf 141300197744825)) (node (lf 876611) (lf 1130531063107223622) (lf 876611) (lf 876611)) (node (lf 3211535) (lf 8707908120375079010326) (lf 3211535) (lf 3211535)))))) (node (node (node (node (node (lf 155653) (lf 3277077) (lf 6494001601647080685604) (lf 155653)) (node (lf 319523) (lf 105557411430416) (lf 319523) (lf 319523)) (node (lf 869299194305118384) (lf 109964048269376) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 1990885) (lf 1130537660177088582) (lf 1990885) (lf 1990885))) (node (node (lf 7305658333200028598407) (lf 3309923) (lf 9445831935316424818726) (lf 7305658333200028598407)) (node (lf 130304007577765) (lf 14227767312) (lf 130304007577765) (lf 130304007577765)) (node (lf 15638012101) (lf 698136016963354636) (lf 15638012101) (lf 15638012101)) (node (lf 7449976939) (lf 6789077433839769534472) (lf 7449976939) (lf 7449976939))) (node (node (lf 26939175854089) (lf 1335312) (lf 9076861048134287851600) (lf 26939175854089)) (node (lf 131954281685166) (lf 7084261378811794538524) (lf 131954281685166) (lf 131954281685166)) (node (lf 101553901350691461164236816) (lf 1130531059751780372) (lf 101553901350691461164236816) (lf 101553901350691461164236816)) (node (lf 132507192107217) (lf 9445669789237164769288) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 819742003734659206) (lf 1008913530458210348) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 4362543157) (lf 117658348077086) (lf 4362543157) (lf 4362543157)) (node (lf 680011) (lf 1130537658029604902) (lf 680011) (lf 680011)) (node (lf 17248985273) (lf 7674584206371291693076) (lf 17248985273) (lf 17248985273)))) (node (node (node (lf 1335431) (lf 3391789) (lf 9002803831672416895012) (lf 1335431)) (node (lf 1368103) (lf 1008892084880637968) (lf 1368103) (lf 1368103)) (node (lf 97926090784102505085681668) (lf 131954818023496) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 7047258181) (lf 1130533264412213352) (lf 7047258181) (lf 7047258181))) (node (node (lf 1006739467) (lf 3309935) (lf 9445777897618454413360) (lf 1006739467)) (node (lf 61026184060943) (lf 1008892084880637976) (lf 61026184060943) (lf 61026184060943)) (node (lf 100344827939109294114947084) (lf 1130512367516958732) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 1080994218402152652) (lf 8707601867903835865096) (lf 1080994218402152652) (lf 1080994218402152652))) (node (node (lf 1204243) (lf 112163272884248) (lf 1204243) (lf 1204243)) (node (lf 64325255864341) (lf 98966515908636) (lf 64325255864341) (lf 64325255864341)) (node (lf 16309182611) (lf 1130512368188047382) (lf 16309182611) (lf 16309182611)) (node (lf 9445818464107210014928) (lf 6051207673089068548108) (lf 9445818464107210014928) (lf 9445818464107210014928))) (node (node (lf 10330428896601853558792) (lf 864791194952532022) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 1548443) (lf 7822338316140471222316) (lf 1548443) (lf 1548443)) (node (lf 9224371956932425629850) (lf 1062946277337956400) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 115457138711704186097745982) (lf 9076680871163843870740) (lf 115457138711704186097745982) (lf 115457138711704186097745982)))) (node (node (node (lf 4630814725) (lf 3260741) (lf 8560181053094384680996) (lf 4630814725)) (node (lf 3825524745) (lf 954857684640038928) (lf 3825524745) (lf 3825524745)) (node (lf 12027736550504384708614) (lf 698136016694919176) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 7449944167) (lf 1130538762373087342) (lf 7449944167) (lf 7449944167))) (node (node (lf 95118293049483) (lf 3309943) (lf 8707800052675719594040) (lf 95118293049483)) (node (lf 131404458746023) (lf 819754091852234776) (lf 131404458746023) (lf 131404458746023)) (node (lf 8707854109071898132620) (lf 1130500273023090702) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 16175194287) (lf 8560081958509419560968) (lf 16175194287) (lf 16175194287))) (node (node (lf 46732801187861) (lf 918820090991370268) (lf 46732801187861) (lf 46732801187861)) (node (lf 9002857885867424645268) (lf 112160655638556) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 134704470204565) (lf 828752501791981604) (lf 134704470204565) (lf 134704470204565)) (node (lf 13724904574675183108148) (lf 8707655913298387664908) (lf 13724904574675183108148) (lf 13724904574675183108148))) (node (node (lf 8117414155484147122316) (lf 954875276826345507) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 4094009373) (lf 8855337970971087274030) (lf 4094009373) (lf 4094009373)) (node (lf 8523603999) (lf 1044936279022436408) (lf 8523603999) (lf 8523603999)) (node (lf 17249067201) (lf 7305649325995941199894) (lf 17249067201) (lf 17249067201)))) (node (node (node (lf 4764803079) (lf 3244369) (lf 9445831934216913190948) (lf 4764803079)) (node (lf 11611234443) (lf 918834384642424848) (lf 11611234443) (lf 11611234443)) (node (lf 57729796874249) (lf 891797947497889800) (lf 57729796874249) (lf 57729796874249)) (node (lf 16577781959) (lf 7674485120582419595272) (lf 16577781959) (lf 16577781959))) (node (node (lf 9961376916589078724614) (lf 107212852920336) (lf 9445777908613570691140) (lf 9961376916589078724614)) (node (lf 3288702993) (lf 12885426200) (lf 3288702993) (lf 3288702993)) (node (lf 1071971074081079438) (lf 698140415546802196) (lf 1071971074081079438) (lf 1071971074081079438)) (node (lf 62129856716849) (lf 8707745983091911983112) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 1237015) (lf 900806791724818462) (lf 1237015) (lf 1237015)) (node (lf 135802102669463) (lf 7084369466302363254814) (lf 135802102669463) (lf 135802102669463)) (node (lf 118211661586583) (lf 1130500274633703462) (lf 118211661586583) (lf 118211661586583)) (node (lf 17114783927) (lf 7305649321597894688782) (lf 17114783927) (lf 17114783927))) (node (node (lf 6509813785) (lf 15033172035) (lf 6509813785) (lf 6509813785)) (node (lf 12819292335) (lf 123157382692916) (lf 12819292335) (lf 12819292335)) (node (lf 17248821469) (lf 1130533261996294212) (lf 17248821469) (lf 17248821469)) (node (lf 3350935) (lf 7305793441184017317910) (lf 3350935) (lf 3350935))))) (node (node (node (node (lf 286731) (lf 3326231) (lf 7674593222366639472676) (lf 286731)) (node (lf 1466531) (lf 131948911722512) (lf 1466531) (lf 1466531)) (node (lf 1153027620231119024) (lf 116561118134336) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 1990887) (lf 1130531063778312272) (lf 1990887) (lf 1990887))) (node (node (lf 1677860873) (lf 3228009) (lf 8560118009296671146032) (lf 1677860873)) (node (lf 103915460010125) (lf 1080987063388209168) (lf 103915460010125) (lf 103915460010125)) (node (lf 128107132035209) (lf 698140415009931276) (lf 128107132035209) (lf 128107132035209)) (node (lf 1941613) (lf 8559964864919107715080) (lf 1941613) (lf 1941613))) (node (node (lf 44533509398543) (lf 85766403489816) (lf 9076897092324469669996) (lf 44533509398543)) (node (lf 12148170899) (lf 86871887822876) (lf 12148170899) (lf 12148170899)) (node (lf 15101206729) (lf 1130537656821645332) (lf 15101206729) (lf 15101206729)) (node (lf 132507192074417) (lf 9445777875628221857800) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 963870386419851398) (lf 13087637548) (lf 963870386419851398) (lf 963870386419851398)) (node (lf 12416639157) (lf 9372026940224896368670) (lf 12416639157) (lf 12416639157)) (node (lf 1810635) (lf 828759098861748272) (lf 1810635) (lf 1810635)) (node (lf 2105577) (lf 8707655917696434176020) (lf 2105577) (lf 2105577)))) (node (node (node (lf 1597579) (lf 3457327) (lf 7305739405685070168100) (lf 1597579)) (node (lf 819750800901554310) (lf 783713199668314128) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 117111747289221) (lf 117661435084876) (lf 117111747289221) (lf 117111747289221)) (node (lf 6778560549) (lf 1108013062084804712) (lf 6778560549) (lf 6778560549))) (node (node (lf 13624270987) (lf 3482023) (lf 9445840948013237714992) (lf 13624270987)) (node (lf 91277957943850287122169870) (lf 774706000279355416) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 130305886871749) (lf 1130531059214909452) (lf 130305886871749) (lf 130305886871749)) (node (lf 1067481769849749676) (lf 6789149491433807593480) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 14161191059) (lf 286744) (lf 14161191059) (lf 14161191059)) (node (lf 101716973740181) (lf 7379562406379015110684) (lf 101716973740181) (lf 101716973740181)) (node (lf 12544308438262509879364) (lf 1062934734277804054) (lf 12544308438262509879364) (lf 12544308438262509879364)) (node (lf 9445818464106941382832) (lf 7231862344203410636812) (lf 9445818464106941382832) (lf 9445818464106941382832))) (node (node (lf 1302683) (lf 918841539252813888) (lf 1302683) (lf 1302683)) (node (lf 1564827) (lf 112161729380396) (lf 1564827) (lf 1564827)) (node (lf 6241820749) (lf 1098975076504469552) (lf 6241820749) (lf 6241820749)) (node (lf 9445881521099734106334) (lf 9076689878363098628116) (lf 9445881521099734106334) (lf 9445881521099734106334)))) (node (node (node (lf 13221568645) (lf 3211591) (lf 8560226089090658467876) (lf 13221568645)) (node (lf 3288637449) (lf 819750793317302288) (lf 3288637449) (lf 3288637449)) (node (lf 14430036103) (lf 698140414741495816) (lf 14430036103) (lf 14430036103)) (node (lf 7986864231) (lf 1153059509825962102) (lf 7986864231) (lf 7986864231))) (node (node (lf 112711552835717) (lf 3219847) (lf 9445840952411284226104) (lf 112711552835717)) (node (lf 8781505959783715651726) (lf 963869282075574296) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 16040730827) (lf 1130511268139532302) (lf 16040730827) (lf 16040730827)) (node (lf 17114718383) (lf 7231952413996934955016) (lf 17114718383) (lf 17114718383))) (node (node (lf 99516339626131) (lf 1008895937198424092) (lf 99516339626131) (lf 99516339626131)) (node (lf 65424767508503) (lf 116558702215196) (lf 65424767508503) (lf 65424767508503)) (node (lf 12618104422856248672326) (lf 1130512369127571492) (lf 12618104422856248672326) (lf 12618104422856248672326)) (node (lf 16443416757) (lf 7674737324360576057356) (lf 16443416757) (lf 16443416757))) (node (node (lf 122606218043535) (lf 1080976073842098252) (lf 122606218043535) (lf 122606218043535)) (node (lf 12685058221) (lf 7084369478396991160372) (lf 12685058221) (lf 12685058221)) (node (lf 1827031) (lf 1071957876786708536) (lf 1827031) (lf 1827031)) (node (lf 17248952513) (lf 9445471638550141501462) (lf 17248952513) (lf 17248952513)))) (node (node (node (lf 4764917767) (lf 3473749) (lf 9445525690541763067942) (lf 4764917767)) (node (lf 59926672416805) (lf 918839882200645648) (lf 59926672416805) (lf 59926672416805)) (node (lf 13490512069) (lf 1044920334828765192) (lf 13490512069) (lf 13490512069)) (node (lf 1908841) (lf 6493920521460625080328) (lf 1908841) (lf 1908841))) (node (node (lf 10671480971) (lf 94562496643088) (lf 9076734941847163109446) (lf 10671480971)) (node (lf 4362477585) (lf 13422362648) (lf 4362477585) (lf 4362477585)) (node (lf 1712209) (lf 1130494775867523092) (lf 1712209) (lf 1712209)) (node (lf 70926084186193) (lf 9445615746041636225032) (lf 70926084186193) (lf 70926084186193))) (node (node (lf 47830836371475) (lf 1008895937332641822) (lf 47830836371475) (lf 47830836371475)) (node (lf 7010591510958326464662) (lf 7896071241543333707806) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 15101255893) (lf 1130511269750145062) (lf 15101255893) (lf 15101255893)) (node (lf 9372058511608756486326) (lf 9076536752677232869390) (lf 9372058511608756486326) (lf 9372058511608756486326))) (node (node (lf 1946361873) (lf 16107044931) (lf 1946361873) (lf 1946361873)) (node (lf 17114325151) (lf 7379562420672666271798) (lf 17114325151) (lf 17114325151)) (node (lf 876645) (lf 1130537660042870852) (lf 876645) (lf 876645)) (node (lf 3227913) (lf 9445615753738217619478) (lf 3227913) (lf 3227913))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3490079) (lf 9445480653445977653284) (lf 77978150488493595035746308)) (node (lf 99517413499013) (lf 774704900767711248) (lf 99517413499013) (lf 99517413499013)) (node (lf 614467) (lf 131954281152576) (lf 614467) (lf 614467)) (node (lf 1925315) (lf 1130534362313244752) (lf 1925315) (lf 1925315))) (node (node (lf 79791760533807327459983364) (lf 3244397) (lf 8707755012281399296048) (lf 79791760533807327459983364)) (node (lf 8707709976289488486564) (lf 1144046255204073488) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 13758980235) (lf 1130494775330652172) (lf 13758980235) (lf 13758980235)) (node (lf 110016382146554406048989228) (lf 9445408580458776805384) (lf 110016382146554406048989228) (lf 110016382146554406048989228))) (node (node (lf 3288473613) (lf 95668450738200) (lf 3288473613) (lf 3288473613)) (node (lf 16308920467) (lf 7379472334386467536924) (lf 16308920467) (lf 16308920467)) (node (lf 132505178579145) (lf 738675561106538518) (lf 132505178579145) (lf 132505178579145)) (node (lf 132507057856721) (lf 9445795890026731372552) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 31337759301653) (lf 1008901984982138926) (lf 31337759301653) (lf 31337759301653)) (node (lf 516157) (lf 7527082324569524437036) (lf 516157) (lf 516157)) (node (lf 1827019) (lf 891809493645049904) (lf 1827019) (lf 1827019)) (node (lf 1153056760913526968) (lf 8560117993903508357140) (lf 1153056760913526968) (lf 1153056760913526968)))) (node (node (node (lf 1089541) (lf 3506487) (lf 9445561718239270469668) (lf 1089541)) (node (lf 8486322024707295297670) (lf 954849988058529808) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 8412634141899923931268) (lf 117661971955796) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 15638241445) (lf 1071986464089030764) (lf 15638241445) (lf 15638241445))) (node (node (lf 24740957921293) (lf 3277173) (lf 8707746009480191049784) (lf 24740957921293)) (node (lf 105015240155303) (lf 1080950779503951896) (lf 105015240155303) (lf 105015240155303)) (node (lf 114912724033677) (lf 1130534357749841932) (lf 114912724033677) (lf 114912724033677)) (node (lf 110621361578709332567834670) (lf 8560036922513145774088) (lf 110621361578709332567834670) (lf 110621361578709332567834670))) (node (node (lf 1220629) (lf 139646432731160) (lf 1220629) (lf 1220629)) (node (lf 134702591025317) (lf 8265006121918684200988) (lf 134702591025317) (lf 134702591025317)) (node (lf 14295916693) (lf 1130537656955863062) (lf 14295916693) (lf 14295916693)) (node (lf 16443662547) (lf 8707601870102859120652) (lf 16443662547) (lf 16443662547))) (node (node (lf 1946329101) (lf 13087801408) (lf 1946329101) (lf 1946329101)) (node (lf 2056371) (lf 7896026214343152943150) (lf 2056371) (lf 2056371)) (node (lf 15101304989) (lf 1153018272033013808) (lf 15101304989) (lf 15101304989)) (node (lf 9408965512754617893054) (lf 8707908119275567382548) (lf 9408965512754617893054) (lf 9408965512754617893054)))) (node (node (node (lf 11074183301) (lf 3342663) (lf 9076734923155465437220) (lf 11074183301)) (node (lf 7046733833) (lf 1008901980485435408) (lf 7046733833) (lf 7046733833)) (node (lf 57729259987013) (lf 747682759421771784) (lf 57729259987013) (lf 57729259987013)) (node (lf 6912794663) (lf 7231754255613330292744) (lf 6912794663) (lf 6912794663))) (node (node (lf 918828891447050372) (lf 3441023) (lf 9076689904751377694788) (lf 918828891447050372)) (node (lf 62125695688749) (lf 900819985864507416) (lf 62125695688749) (lf 62125695688749)) (node (lf 14027382927) (lf 1044920335231418382) (lf 14027382927) (lf 14027382927)) (node (lf 70926084202605) (lf 8707691939896383438856) (lf 70926084202605) (lf 70926084202605))) (node (node (lf 117108525670533) (lf 13087506460) (lf 117108525670533) (lf 117108525670533)) (node (lf 93696104730989123407855638) (lf 6420241643651337650206) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 14430134471) (lf 1130531060825522212) (lf 14430134471) (lf 14430134471)) (node (lf 69826975031351) (lf 8707908114877520871436) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 999903581552459918) (lf 1144026463994478659) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 4228309039) (lf 7527172400960118521908) (lf 4228309039) (lf 4228309039)) (node (lf 1826975) (lf 1153059505665212472) (lf 1826975) (lf 1826975)) (node (lf 3162371) (lf 6789194535126662774806) (lf 3162371) (lf 3162371)))) (node (node (node (lf 11208302727) (lf 3391835) (lf 9445561719338782097446) (lf 11208302727)) (node (lf 90673421238059478307651596) (lf 12885426192) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 128107132035271) (lf 1071941932593037320) (lf 128107132035271) (lf 128107132035271)) (node (lf 13282160193960349040712) (lf 7674512142180183867400) (lf 13282160193960349040712) (lf 13282160193960349040712))) (node (node (lf 11745222791) (lf 109964249595920) (lf 9445777909713082318918) (lf 11745222791)) (node (lf 106114751783085) (lf 14227767320) (lf 106114751783085) (lf 106114751783085)) (node (lf 62128917192781) (lf 1130504671472320532) (lf 62128917192781) (lf 62128917192781)) (node (lf 70926084153393) (lf 9002902895471056437256) (lf 70926084153393) (lf 70926084153393))) (node (node (lf 84023517546404981246148614) (lf 783720904101576748) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 9076653869361651826838) (lf 9371810767442782191646) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1761481) (lf 1130517866820010022) (lf 1761481) (lf 1761481)) (node (lf 16577896633) (lf 7305586274501646270484) (lf 16577896633) (lf 16577896633))) (node (node (lf 6509797393) (lf 17046683715) (lf 6509797393) (lf 6509797393)) (node (lf 8657575993) (lf 105565330604086) (lf 8657575993) (lf 8657575993)) (node (lf 942183) (lf 1153059506470518852) (lf 942183) (lf 942183)) (node (lf 3244301) (lf 9445624760937472376854) (lf 3244301) (lf 3244301))))) (node (node (node (node (lf 1335429) (lf 3227943) (lf 7674638258362913259556) (lf 1335429)) (node (lf 810742502000967812) (lf 864776894657298448) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 1663171) (lf 9371864833728054919240) (lf 1663171) (lf 1663171)) (node (lf 8929278100447367282850) (lf 1130538760359821392) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 109960357789828) (lf 3162479) (lf 8707800048277673082928) (lf 109960357789828)) (node (lf 8707709976289488437388) (lf 810733698323546136) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 44535388872717) (lf 1130504670935449612) (lf 44535388872717) (lf 44535388872717)) (node (lf 132507057873069) (lf 7231862342004387381256) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 5435957257) (lf 105564055535640) (lf 5435957257) (lf 5435957257)) (node (lf 31339638579221) (lf 7084360458003596869660) (lf 31339638579221) (lf 31339638579221)) (node (lf 5839167571) (lf 828747553654112278) (lf 5839167571) (lf 5839167571)) (node (lf 132507057660081) (lf 8707502790911056789516) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 1677893641) (lf 963869287243235380) (lf 1677893641) (lf 1677893641)) (node (lf 94905178124558540946620442) (lf 7527136367765052981292) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 2056403) (lf 1044931880975925296) (lf 2056403) (lf 2056403)) (node (lf 2056427) (lf 7305793440084505690132) (lf 2056427) (lf 2056427)))) (node (node (node (lf 4630585349) (lf 3350935) (lf 8707745998485074772004) (lf 4630585349)) (node (lf 7046750245) (lf 783720896249823248) (lf 7046750245) (lf 7046750245)) (node (lf 47833655336967) (lf 139653010145376) (lf 47833655336967) (lf 47833655336967)) (node (lf 16443547845) (lf 1108015261108060268) (lf 16443547845) (lf 16443547845))) (node (node (lf 80999653353768227677749252) (lf 3211639) (lf 8560181064089500958776) (lf 80999653353768227677749252)) (node (lf 131404458762415) (lf 864786790262095896) (lf 131404458762415) (lf 131404458762415)) (node (lf 130305886822541) (lf 738675560569667598) (lf 130305886822541) (lf 130305886822541)) (node (lf 16175194343) (lf 6789194527430081380360) (lf 16175194343) (lf 16175194343))) (node (node (lf 29139004497941) (lf 810737553593761820) (lf 29139004497941) (lf 29139004497941)) (node (lf 9002857885867424759972) (lf 109961632350236) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 16443416773) (lf 747687708499165220) (lf 16443416773) (lf 16443416773)) (node (lf 2007157) (lf 8707610877302113878028) (lf 2007157) (lf 2007157))) (node (node (lf 846763051944411276) (lf 1080973874818842696) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 9224227824150015983770) (lf 8265006131814288850990) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 6510338135) (lf 891813891691561016) (lf 6510338135) (lf 6510338135)) (node (lf 70927023611969) (lf 6125057705276382412822) (lf 70927023611969) (lf 70927023611969)))) (node (node (node (lf 1105927) (lf 3391821) (lf 9076843009546522525732) (lf 1105927)) (node (lf 7046897673) (lf 954862082686615568) (lf 7046897673) (lf 7046897673)) (node (lf 57729259986953) (lf 828747552714588168) (lf 57729259986953) (lf 57729259986953)) (node (lf 15638257831) (lf 9076428662987640897544) (lf 15638257831) (lf 15638257831))) (node (node (lf 1171471) (lf 10938941456) (lf 9076734940747651481668) (lf 1171471)) (node (lf 35737416622097) (lf 900825483422728216) (lf 35737416622097) (lf 35737416622097)) (node (lf 14966907023) (lf 1071941932995690510) (lf 14966907023) (lf 14966907023)) (node (lf 62129856913489) (lf 9445561702846107680776) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 954848892909928580) (lf 810734798842003486) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 101717107957911) (lf 6715398556030482104350) (lf 101717107957911) (lf 101717107957911)) (node (lf 14967038103) (lf 1130537657895387172) (lf 14967038103) (lf 14967038103)) (node (lf 17114783987) (lf 6125057700878335901710) (lf 17114783987) (lf 17114783987))) (node (node (lf 4362330141) (lf 1144030864524427348) (lf 4362330141) (lf 4362330141)) (node (lf 12953575607) (lf 8265096207105371308084) (lf 12953575607) (lf 12953575607)) (node (lf 12987084341976450695248) (lf 1130517868833275972) (lf 12987084341976450695248) (lf 12987084341976450695248)) (node (lf 3227907) (lf 7305739397988488773654) (lf 3227907) (lf 3227907)))) (node (node (node (lf 13355835527) (lf 3514795) (lf 8560226090190170095654) (lf 13355835527)) (node (lf 130304007577771) (lf 13422362640) (lf 130304007577771) (lf 130304007577771)) (node (lf 128106595147913) (lf 1107970729612066824) (lf 128106595147913) (lf 128106595147913)) (node (lf 16175145189) (lf 9002677715489687502856) (lf 16175145189) (lf 16175145189))) (node (node (lf 1140973581) (lf 117660831105040) (lf 8781695128555888640080) (lf 1140973581)) (node (lf 105564995961004) (lf 15033171992) (lf 105564995961004) (lf 105564995961004)) (node (lf 12396716473473078755400) (lf 1130512368053829652) (lf 12396716473473078755400) (lf 12396716473473078755400)) (node (lf 111225898279995991998988336) (lf 8707800026287440527368) (lf 111225898279995991998988336) (lf 111225898279995991998988336))) (node (node (lf 118208171532435) (lf 918828892922937388) (lf 118208171532435) (lf 118208171532435)) (node (lf 31339772813337) (lf 112160789856286) (lf 31339772813337) (lf 31339772813337)) (node (lf 1843401) (lf 1130533259983028262) (lf 1843401) (lf 1843401)) (node (lf 16577798329) (lf 6125057704176870785044) (lf 16577798329) (lf 16577798329))) (node (node (lf 6510092313) (lf 94560952975376) (lf 6510092313) (lf 6510092313)) (node (lf 106115557171377) (lf 112162400469046) (lf 106115557171377) (lf 106115557171377)) (node (lf 942147) (lf 1062958374113345606) (lf 942147) (lf 942147)) (node (lf 3244303) (lf 9076843001849941131286) (lf 3244303) (lf 3244303)))))) (node (node (node (node (node (lf 90119) (lf 3326229) (lf 6789149506826970382372) (lf 90119)) (node (lf 1351843) (lf 109955994812432) (lf 1351843) (lf 1351843)) (node (lf 9445602264933595545776) (lf 112163071557696) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 1876163) (lf 1130538759688732742) (lf 1876163) (lf 1876163))) (node (node (lf 1122313) (lf 3342691) (lf 7231952435987167510576) (lf 1122313)) (node (lf 103915728511117) (lf 1144030862041055248) (lf 103915728511117) (lf 103915728511117)) (node (lf 13490495625) (lf 1130481581190922252) (lf 13490495625) (lf 13490495625)) (node (lf 16040960235) (lf 7231799291609604079624) (lf 16040960235) (lf 16040960235))) (node (node (lf 44531361898505) (lf 548880) (lf 8781713156148537688168) (lf 44531361898505)) (node (lf 131954281685164) (lf 7895918118056491204636) (lf 131954281685164) (lf 131954281685164)) (node (lf 14027432137) (lf 1062934734143586324) (lf 14027432137) (lf 14027432137)) (node (lf 132507192107185) (lf 8707908112678497615880) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 963857191810515078) (lf 1080958479508570156) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 3825639449) (lf 8855446048566051340318) (lf 3825639449) (lf 3825639449)) (node (lf 104576584825608356753915930) (lf 1130538757541249062) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 2007273) (lf 8560027921910960783380) (lf 2007273) (lf 2007273)))) (node (node (node (lf 1597575) (lf 3440941) (lf 9076590807967389319204) (lf 1597575)) (node (lf 3691372583) (lf 1080949679992307728) (lf 3691372583) (lf 3691372583)) (node (lf 97926681079912863791333380) (lf 9372026963314640552008) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 7852630117) (lf 1071984265065775208) (lf 7852630117) (lf 7852630117))) (node (node (lf 9597722763) (lf 3375473) (lf 8781713125362212110384) (lf 9597722763)) (node (lf 61026049777679) (lf 1080949679992307736) (lf 61026049777679) (lf 61026049777679)) (node (lf 114912724082885) (lf 936833944040112140) (lf 114912724082885) (lf 114912724082885)) (node (lf 1080994218402152620) (lf 9076536749378697986056) (lf 1080994218402152620) (lf 1080994218402152620))) (node (node (lf 1543675923) (lf 117653516083224) (lf 1543675923) (lf 1543675923)) (node (lf 64324987297813) (lf 7084369465202851627036) (lf 64324987297813) (lf 64324987297813)) (node (lf 8929188018558074372242) (lf 1130517865746268182) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 9445818464107210014896) (lf 6125057699778824273932) (lf 9445818464107210014896) (lf 9445818464107210014896))) (node (node (lf 237595) (lf 954863187500105782) (lf 237595) (lf 237595)) (node (lf 2056381) (lf 7896125292435443646508) (lf 2056381) (lf 2056381)) (node (lf 1810525) (lf 1130533260654116912) (lf 1810525) (lf 1810525)) (node (lf 115457101795695841518534718) (lf 7674737328758622568468) (lf 115457101795695841518534718) (lf 115457101795695841518534718)))) (node (node (node (lf 9463472261) (lf 3293509) (lf 8707755005684329529380) (lf 9463472261)) (node (lf 7046897703) (lf 11543085072) (lf 7046897703) (lf 7046897703)) (node (lf 14430052551) (lf 1130481580922486792) (lf 14430052551) (lf 14430052551)) (node (lf 7986815079) (lf 1153059509289091182) (lf 7986815079) (lf 7986815079))) (node (node (lf 112710479093899) (lf 3342711) (lf 8707908139066776682552) (lf 112710479093899)) (node (lf 131403384938639) (lf 864790088797028376) (lf 131403384938639) (lf 131403384938639)) (node (lf 8707854107422429315212) (lf 828747553117241358) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 17114718443) (lf 8707655911099364409352) (lf 17114718443) (lf 17114718443))) (node (node (lf 83418980840616371656237074) (lf 918841536836894748) (lf 83418980840616371656237074) (lf 83418980840616371656237074)) (node (lf 1499191) (lf 7896161312436369653788) (lf 1499191) (lf 1499191)) (node (lf 9003002017000365523092) (lf 1130504672546062372) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 1675403389523623988) (lf 7674674273965792755724) (lf 1675403389523623988) (lf 1675403389523623988))) (node (node (lf 1302559) (lf 963882476215304259) (lf 1302559) (lf 1302559)) (node (lf 12953559221) (lf 109962840309806) (lf 12953559221) (lf 12953559221)) (node (lf 1843423) (lf 1130531062167699512) (lf 1843423) (lf 1843423)) (node (lf 141304358904001) (lf 7674584207470803320854) (lf 141304358904001) (lf 141304358904001)))) (node (node (node (lf 1543626759) (lf 3375445) (lf 6789194543922755797030) (lf 1543626759)) (node (lf 8633859947400709554314) (lf 954863182198259728) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 12101532526851584983048) (lf 1130512367248523272) (lf 12101532526851584983048) (lf 12101532526851584983048)) (node (lf 16577781927) (lf 8707502788712033533960) (lf 16577781927) (lf 16577781927))) (node (node (lf 9961448974183116652550) (lf 89620801110032) (lf 9076861041537218084932) (lf 9961448974183116652550)) (node (lf 7583703085) (lf 954873077803057176) (lf 7583703085) (lf 7583703085)) (node (lf 1071978771065159822) (lf 738675560972320788) (lf 1071978771065159822) (lf 1071978771065159822)) (node (lf 70926084186217) (lf 8781532959386884407304) (lf 70926084186217) (lf 70926084186217))) (node (node (lf 30238650343447) (lf 900806791725080606) (lf 30238650343447) (lf 30238650343447)) (node (lf 100617327796375) (lf 7527091324072197799966) (lf 100617327796375) (lf 100617327796375)) (node (lf 135804116164759) (lf 828753601303609382) (lf 135804116164759) (lf 135804116164759)) (node (lf 16577781943) (lf 7674584203072756809742) (lf 16577781943) (lf 16577781943))) (node (node (lf 4362330129) (lf 15033983072) (lf 4362330129) (lf 4362330129)) (node (lf 12819292319) (lf 9371954894725486215220) (lf 12819292319) (lf 12819292319)) (node (lf 17248821457) (lf 1071964473856475204) (lf 17248821457) (lf 17248821457)) (node (lf 3482023) (lf 7674728322658879438870) (lf 3482023) (lf 3482023))))) (node (node (node (node (lf 548875) (lf 3490073) (lf 8560036937906308562980) (lf 548875)) (node (lf 1351717) (lf 196624) (lf 1351717) (lf 1351717)) (node (lf 1153027620096901296) (lf 117660629778496) (lf 1153027620096901296) (lf 1153027620096901296)) (node (lf 1892547) (lf 1062963871671484496) (lf 1892547) (lf 1892547))) (node (node (lf 40133852274697) (lf 3309929) (lf 8707691961886615994416) (lf 40133852274697)) (node (lf 130303739076749) (lf 15033171984) (lf 130303739076749) (lf 130303739076749)) (node (lf 15638012041) (lf 1130485979237498892) (lf 15638012041) (lf 15638012041)) (node (lf 62129722466349) (lf 8707538817509052563464) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 1140957193) (lf 107212852920344) (lf 1140957193) (lf 1140957193)) (node (lf 16308936883) (lf 6420241642551826022428) (lf 16308936883) (lf 16308936883)) (node (lf 16174948553) (lf 1107970730417373204) (lf 16174948553) (lf 16174948553)) (node (lf 141303419363505) (lf 8781713103371979554824) (lf 141303419363505) (lf 141303419363505))) (node (node (lf 7896026205551422750854) (lf 819750800632234030) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 12953526455) (lf 139648580960286) (lf 12953526455) (lf 12953526455)) (node (lf 2056413) (lf 1130504673351368752) (lf 2056413) (lf 2056413)) (node (lf 17248886969) (lf 7231952420594004721684) (lf 17248886969) (lf 17248886969)))) (node (node (node (lf 1335443) (lf 3424565) (lf 7674674287159932289060) (lf 1335443)) (node (lf 1035927981531652258) (lf 819741997224149008) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 125907840311429) (lf 8855446073854818779212) (lf 125907840311429) (lf 125907840311429)) (node (lf 15906709733) (lf 1130538761970434152) (lf 15906709733) (lf 15906709733))) (node (node (lf 7453250302387237781643) (lf 3178869) (lf 7305793459875714990136) (lf 7453250302387237781643)) (node (lf 91277957943850287122137102) (lf 819741997224149016) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 112713566560397) (lf 1062934733606715404) (lf 112713566560397) (lf 112713566560397)) (node (lf 1080994217999302828) (lf 7231871349203642138632) (lf 1080994217999302828) (lf 1080994217999302828))) (node (node (lf 12013723795) (lf 1335320) (lf 12013723795) (lf 12013723795)) (node (lf 103916265447589) (lf 7527136358968959959068) (lf 103916265447589) (lf 103916265447589)) (node (lf 12544200348022960848916) (lf 1130533258909286422) (lf 12544200348022960848916) (lf 12544200348022960848916)) (node (lf 9445818463007429755056) (lf 7305649320498383061004) (lf 9445818463007429755056) (lf 9445818463007429755056))) (node (node (lf 1269907) (lf 1008911880586788928) (lf 1269907) (lf 1269907)) (node (lf 2056383) (lf 123156845821996) (lf 2056383) (lf 2056383)) (node (lf 6241820701) (lf 1130537658700693552) (lf 6241820701) (lf 6241820701)) (node (lf 9445881521099734106302) (lf 9445624759837960749076) (lf 9445881521099734106302) (lf 9445881521099734106302)))) (node (node (node (lf 10000375941) (lf 3227975) (lf 8707800041680603316260) (lf 10000375941)) (node (lf 7046832165) (lf 864786790262095888) (lf 7046832165) (lf 7046832165)) (node (lf 8486466154191170060422) (lf 1130485978969063432) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 7449927751) (lf 5460866824533992112136) (lf 7449927751) (lf 7449927751))) (node (node (lf 112711552966797) (lf 3416479) (lf 7674737355146901635140) (lf 112711552966797)) (node (lf 8781505959233624260750) (lf 1008905279020367896) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 14027415695) (lf 891797947900542990) (lf 14027415695) (lf 14027415695)) (node (lf 9372026984762366017710) (lf 7305739390291907379208) (lf 9372026984762366017710) (lf 9372026984762366017710))) (node (node (lf 117108525670547) (lf 1080971123422527516) (lf 117108525670547) (lf 117108525670547)) (node (lf 65424633159703) (lf 9371900838335818137628) (lf 65424633159703) (lf 65424633159703)) (node (lf 12617996332616565440534) (lf 936838892849070116) (lf 12617996332616565440534) (lf 12617996332616565440534)) (node (lf 1103514964915290292) (lf 8707754992490189996044) (lf 1103514964915290292) (lf 1103514964915290292))) (node (node (lf 855771350710796430) (lf 13690830915) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 12685058205) (lf 7527091336166825705524) (lf 12685058205) (lf 12685058205)) (node (lf 17114587351) (lf 1130534360702631992) (lf 17114587351) (lf 17114587351)) (node (lf 17248821441) (lf 6494001593950499291158) (lf 17248821441) (lf 17248821441)))) (node (node (node (lf 4765048839) (lf 3408215) (lf 7674674288259443916838) (lf 4765048839)) (node (lf 59926672416781) (lf 954868679756480528) (lf 59926672416781) (lf 59926672416781)) (node (lf 128106595147973) (lf 1130531058946473992) (lf 128106595147973) (lf 128106595147973)) (node (lf 7047274569) (lf 6789068426640514777096) (lf 7047274569) (lf 7047274569))) (node (node (lf 11745222795) (lf 95668450738192) (lf 9445669823322025230406) (lf 11745222795)) (node (lf 7583834161) (lf 1144024264971190296) (lf 7583834161) (lf 7583834161)) (node (lf 53331750395977) (lf 792718756500865044) (lf 53331750395977) (lf 53331750395977)) (node (lf 70926084186161) (lf 7674737322161552801800) (lf 70926084186161) (lf 70926084186161))) (node (node (lf 47832447049751) (lf 10940039198) (lf 47832447049751) (lf 47832447049751)) (node (lf 9076653869361651925158) (lf 8265006123018195828766) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 14430150857) (lf 891803996086911014) (lf 14430150857) (lf 14430150857)) (node (lf 17249001717) (lf 9445471634152094990350) (lf 17249001717) (lf 17249001717))) (node (node (lf 4362313753) (lf 16107724912) (lf 4362313753) (lf 4362313753)) (node (lf 1581121) (lf 7527136373262611120182) (lf 1581121) (lf 1581121)) (node (lf 942181) (lf 1107993270875504708) (lf 942181) (lf 942181)) (node (lf 3326217) (lf 7674737329858134196246) (lf 3326217) (lf 3326217))))) (node (node (node (node (lf 1106053) (lf 3277089) (lf 6789194542823244169252) (lf 1106053)) (node (lf 125906229502117) (lf 783712100156669968) (lf 125906229502117) (lf 125906229502117)) (node (lf 680003) (lf 7822338331533634011208) (lf 680003) (lf 680003)) (node (lf 1925283) (lf 1098992668690514000) (lf 1925283) (lf 1925283))) (node (node (lf 9195012228) (lf 3260781) (lf 9002902917461288992816) (lf 9195012228)) (node (lf 8707655931444491223180) (lf 17046683664) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 1663115) (lf 792718755963994124) (lf 1663115) (lf 1663115)) (node (lf 13429734148749316948012) (lf 6125057697579801018376) (lf 13429734148749316948012) (lf 13429734148749316948012))) (node (node (lf 5435957261) (lf 98960543219736) (lf 5435957261) (lf 5435957261)) (node (lf 8929043885775664726162) (lf 7527046286976412385308) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 132506252353741) (lf 1130493676490096662) (lf 132506252353741) (lf 132506252353741)) (node (lf 132507057856689) (lf 9445804897225986129928) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 1677910025) (lf 1080959579020197934) (lf 1677910025) (lf 1677910025)) (node (lf 516147) (lf 7822230229749414133804) (lf 516147) (lf 516147)) (node (lf 2056415) (lf 1130512369932877872) (lf 2056415) (lf 2056415)) (node (lf 1040507) (lf 8707691946493453205524) (lf 1040507) (lf 1040507)))) (node (node (node (lf 872488965) (lf 3359035) (lf 7305793448880598712356) (lf 872488965)) (node (lf 3288653861) (lf 1008893184392282128) (lf 3288653861) (lf 3288653861)) (node (lf 8412670170696942895236) (lf 123159664394326) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 16443613413) (lf 1130534364192292972) (lf 16443613413) (lf 16443613413))) (node (node (lf 42333143965709) (lf 3309941) (lf 9076680890955053170744) (lf 42333143965709)) (node (lf 97318524477583) (lf 10603446296) (lf 97318524477583) (lf 97318524477583)) (node (lf 130306155323533) (lf 1098963530625744908) (lf 130306155323533) (lf 130306155323533)) (node (lf 13503521126143666995246) (lf 8707610875103090622472) (lf 13503521126143666995246) (lf 13503521126143666995246))) (node (node (lf 15944596496403) (lf 734173611149213724) (lf 15944596496403) (lf 15944596496403)) (node (lf 134702591025301) (lf 105563585773596) (lf 134702591025301) (lf 134702591025301)) (node (lf 117112149942421) (lf 1130538756467507222) (lf 117112149942421) (lf 117112149942421)) (node (lf 16577880275) (lf 9445471633052583362572) (lf 16577880275) (lf 16577880275))) (node (node (lf 85837127663780156267462668) (lf 918844280247222307) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 1400987) (lf 7379562416274619760686) (lf 1400987) (lf 1400987)) (node (lf 14832804045) (lf 1153059505128341552) (lf 14832804045) (lf 14832804045)) (node (lf 2105473) (lf 9076843000750429503508) (lf 2105473) (lf 2105473)))) (node (node (node (lf 13221666949) (lf 3408201) (lf 9445669804630327558180) (lf 13221666949)) (node (lf 3825606665) (lf 11677319184) (lf 3825606665) (lf 3825606665)) (node (lf 40136939708425) (lf 1130494775062216712) (lf 40136939708425) (lf 40136939708425)) (node (lf 16040927463) (lf 7674476113383164837896) (lf 16040927463) (lf 16040927463))) (node (node (lf 918828892453707914) (lf 3473791) (lf 9445624786226239815748) (lf 918828892453707914)) (node (lf 4362477615) (lf 1008906378532012056) (lf 4362477615) (lf 4362477615)) (node (lf 16040845521) (lf 1130531059349127182) (lf 16040845521) (lf 16040845521)) (node (lf 62129856946257) (lf 8781478916191355863048) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 117110136348821) (lf 1144000075715338268) (lf 117110136348821) (lf 117110136348821)) (node (lf 93696104703966975552176150) (lf 7084324430306089467934) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 16577650899) (lf 1062939682415673380) (lf 16577650899) (lf 16577650899)) (node (lf 13798732086116386390102) (lf 9076861010750892507148) (lf 13798732086116386390102) (lf 13798732086116386390102))) (node (node (lf 8191210140077751713934) (lf 963886879429279828) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 8523341879) (lf 7822320306140008218676) (lf 8523341879) (lf 8523341879)) (node (lf 17114587295) (lf 891820488761327684) (lf 17114587295) (lf 17114587295)) (node (lf 3187075) (lf 9076590800270807924758) (lf 3187075) (lf 3187075)))) (node (node (node (lf 13355786375) (lf 3440987) (lf 7674728331454972461094) (lf 13355786375)) (node (lf 90673421238059478307602444) (lf 1144019866924613648) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 114912455614601) (lf 1130534357481406472) (lf 114912455614601) (lf 114912455614601)) (node (lf 16175145191) (lf 8559955857719852957704) (lf 16175145191) (lf 16175145191))) (node (node (lf 11745353871) (lf 112155286855696) (lf 9076861042636729712710) (lf 11745353871)) (node (lf 132503030849709) (lf 1008923970718318616) (lf 132503030849709) (lf 132503030849709)) (node (lf 62127843418129) (lf 882790749048438804) (lf 62127843418129) (lf 62127843418129)) (node (lf 62129454063665) (lf 9076689871766028861448) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 84023517546408279848181766) (lf 878297596391964716) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 9076653868811560468630) (lf 109961766567966) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 15101239497) (lf 1044926383417786406) (lf 15101239497) (lf 15101239497)) (node (lf 2105591) (lf 7674521155976508391444) (lf 2105591) (lf 2105591))) (node (node (lf 6510092317) (lf 17047249022) (lf 6510092317) (lf 6510092317)) (node (lf 8657575985) (lf 7896107283534492270646) (lf 8657575985) (lf 8657575985)) (node (lf 843811) (lf 1130517868967493702) (lf 843811) (lf 843811)) (node (lf 3260685) (lf 8560226081394077073430) (lf 3260685) (lf 3260685))))) (node (node (node (node (lf 1597573) (lf 3309863) (lf 8560081973902582349860) (lf 1597573)) (node (lf 1026919682631049378) (lf 900805692213133328) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 1728707) (lf 8855401035659521736776) (lf 1728707) (lf 1728707)) (node (lf 1876069) (lf 1153035864219058256) (lf 1876069) (lf 1876069))) (node (node (lf 13422895238) (lf 3211631) (lf 8781587024572645507120) (lf 13422895238)) (node (lf 1433647) (lf 864776894657298456) (lf 1433647) (lf 1433647)) (node (lf 59928820162573) (lf 882790748511567884) (lf 59928820162573) (lf 59928820162573)) (node (lf 132507057823949) (lf 7305649318299359805448) (lf 132507057823949) (lf 132507057823949))) (node (node (lf 44533509398537) (lf 107215269134360) (lf 44533509398537) (lf 44533509398537)) (node (lf 29140480991253) (lf 7379508363183486566428) (lf 29140480991253) (lf 29140480991253)) (node (lf 14430150867) (lf 1130504671606538262) (lf 14430150867) (lf 14430150867)) (node (lf 141303419314353) (lf 6051198665889813790732) (lf 141303419314353) (lf 141303419314353))) (node (node (lf 3825410069) (lf 1008905283517022260) (lf 3825410069) (lf 3825410069)) (node (lf 1564861) (lf 8265006130714777223212) (lf 1564861) (lf 1564861)) (node (lf 1728667) (lf 1130531061630828592) (lf 1728667) (lf 1728667)) (node (lf 2089087) (lf 7674728321559367811092) (lf 2089087) (lf 2089087)))) (node (node (node (lf 1409392645) (lf 3178821) (lf 8781532974780047196196) (lf 1409392645)) (node (lf 3825606695) (lf 864785690750451728) (lf 3825606695) (lf 3825606695)) (node (lf 12027664485213765386246) (lf 139654083887216) (lf 12027664485213765386246) (lf 12027664485213765386246)) (node (lf 16443547813) (lf 1130538762238869612) (lf 16443547813) (lf 16443547813))) (node (node (lf 81000833945388945089052676) (lf 3228023) (lf 8707755016679445807160) (lf 81000833945388945089052676)) (node (lf 131403519221903) (lf 900815587817930776) (lf 131403519221903) (lf 131403519221903)) (node (lf 8707854109071898132676) (lf 747682759824424974) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 132507192058031) (lf 7231916385199915925512) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 46731190542357) (lf 864780749122306076) (lf 46731190542357) (lf 46731190542357)) (node (lf 9002857885867424759956) (lf 7822338307344378200092) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 14295802005) (lf 1130494776941264932) (lf 14295802005) (lf 14295802005)) (node (lf 1675403390463279188) (lf 6789194529629104635916) (lf 1675403390463279188) (lf 1675403390463279188))) (node (node (lf 990878240020267148) (lf 13422362691) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 4362575917) (lf 8855301942174068244526) (lf 4362575917) (lf 4362575917)) (node (lf 8523620447) (lf 1130512370469748792) (lf 8523620447) (lf 8523620447)) (node (lf 70926084087873) (lf 6493992586751244533782) (lf 70926084087873) (lf 70926084087873)))) (node (node (node (lf 1006706695) (lf 3440973) (lf 9445777891021384646692) (lf 1006706695)) (node (lf 1400875) (lf 12080021520) (lf 1400875) (lf 1400875)) (node (lf 57729796874309) (lf 1130504670667014152) (lf 57729796874309) (lf 57729796874309)) (node (lf 16577847527) (lf 5460875831733246869512) (lf 16577847527) (lf 16577847527))) (node (node (lf 25840603766799) (lf 13086425104) (lf 9445669822222513602628) (lf 25840603766799)) (node (lf 62126769446959) (lf 954868679756480536) (lf 62126769446959) (lf 62126769446959)) (node (lf 16040648847) (lf 1130534357884059662) (lf 16040648847) (lf 16040648847)) (node (lf 62129856913457) (lf 7305793433487435923464) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 954862087519248530) (lf 819741998096760862) (lf 954862087519248530) (lf 954862087519248530)) (node (lf 105015777091751) (lf 95668115193886) (lf 105015777091751) (lf 105015777091751)) (node (lf 16577650887) (lf 1107975678689460260) (lf 16577650887) (lf 16577650887)) (node (lf 16577880247) (lf 6493992582353198022670) (lf 16577880247) (lf 16577880247))) (node (node (lf 6509813789) (lf 1080981571400237142) (lf 6509813789) (lf 6509813789)) (node (lf 12953575599) (lf 116560312827956) (lf 12953575599) (lf 12953575599)) (node (lf 15101321425) (lf 1044942876092203076) (lf 15101321425) (lf 15101321425)) (node (lf 3293443) (lf 7674674279463350894614) (lf 3293443) (lf 3293443)))) (node (node (node (lf 11208417415) (lf 3162467) (lf 8707908129171172032550) (lf 11208417415)) (node (lf 95119232770189) (lf 1144024264971190288) (lf 95119232770189) (lf 95119232770189)) (node (lf 14027399365) (lf 1130538755527983112) (lf 14027399365) (lf 14027399365)) (node (lf 16175145161) (lf 9076464691784659927048) (lf 16175145161) (lf 16175145161))) (node (node (lf 26939175854093) (lf 123156241842192) (lf 9076843033735778336848) (lf 26939175854093)) (node (lf 1080969475564880044) (lf 16107044888) (lf 1080969475564880044) (lf 1080969475564880044)) (node (lf 12396644407632368042000) (lf 936833944576983060) (lf 12396644407632368042000) (lf 12396644407632368042000)) (node (lf 111225898279995991730552880) (lf 8781587002582412951560) (lf 111225898279995991730552880) (lf 111225898279995991730552880))) (node (node (lf 100615985488007) (lf 918841537910636588) (lf 100615985488007) (lf 100615985488007)) (node (lf 4362543159) (lf 8855392005370522796062) (lf 4362543159) (lf 4362543159)) (node (lf 123159665344712) (lf 1071947981182058534) (lf 123159665344712) (lf 123159665344712)) (node (lf 2023609) (lf 6493992585651732906004) (lf 2023609) (lf 2023609))) (node (node (lf 6510092305) (lf 95660598820880) (lf 6510092305) (lf 6510092305)) (node (lf 141300197728441) (lf 9371909859828724056118) (lf 141300197728441) (lf 141300197728441)) (node (lf 106994141370981130044981282) (lf 1130533262130511942) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3260687) (lf 9445777883324803252246) (lf 3260687) (lf 3260687)))))))
set_option maxRecDepth 524288 in
private def p31258 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x45ba91ac209046548ce2428436a4530ae48b5507ba0f648a47509231890e0282917c3ed0bae074a916c017004e18f429e8436a45714fc0ae507ba0f63a84914c1031ece01ec124900ca44f0a1c13d83bca44b45044264337802e008c2a0833702c141ee02e904f207201dc821807520f601cc7e3900d048e40bc22a84110efe1e4482a905724221b9c911c853243f487c33a47d78fae20fa910c28b01aa126425e9039007a109a2aec017004218848278625051640e425e80d48ab315742ac85a4a43f21e444751a3883611c48d1521d8016039290dc41100da11542a59219a422484c0ba52178c7a14f48d2511f8832447a90ac8b10e81484e9018850a42319442a5844286eb199403b844e86e70dcc1d48374a41f011c84e417380ce07240b9520d8316006c04c520b91821ff230cc6190c1a48262b0844ea40f006c00b8184a40b005c0c352039146202a1a2c48f01410d061a283a1068144fe041913ea40314448ffc5c70bd147f62ff87571102233445e51fb8ba61b043d6418d808e025c01080d4831306340118188a26b1d9489a51f98c8e188c39986751112232c45d8758a3ef081c028821c95a70e1c1bd838515a547d624984e28d5f00a406391208d571abc30186aaa3e7122c2f44829915a20a28f8c4e909c202b407c4b5395fa07b45a951ef8a6e16928f6d1ed155207d457e51ed83da07ec5a951eb814e03420eac3a5073e172c0ea51e781da00ca571c6b109c12ad68f38ae303ce2ad28f4d1e9123a079c48851e983c207e44b051e783c207e45b851e58252061a8f1c6010c061b3a8f0c1e103f62e228efc59709c544761568797223947763eb8888a0f71924325907aa13f04a40b0509d814e035284dd09d213e1b4c84d512b835a44ac2d24b87970e2bec0f48ab4970f07840fd8b8696172c2c0f68aa703b62ad28edc5890b1a13828ecd1d903f22bf28ecd1d315c1475e0ff81fb15c947560fd891c966b07e44954b09966a2c225b7c35511aa20c6464883096132c2455281db15652c260f081ed16112ac65b791d503fe07a455851d596de2acc0f38ae096df07840fd81f916dd45261f59148a3a707ec0fc8c12838706ac0e1416382c647460ff81fb03ea2a7a54cd1d103f2079c0f98a98a3a3474454f81db156147460f081ed1609473e05380d2a39b06c40d580d2a397222c8e4c8cd1161099610582650065471e4fd89f903be282a3ebc7d7109647028e2c0250c39470e32a91c18826110245ac8a3116946fe02b815ca37b0824331861ca37704c42ac8526a37306d40ce89f8a36f171c27151b58cc601d411851b38fae212c22051b1919a1faa8d7d19b10c146b642588cb0fd146ae232845918cd46a613182c89a1b37441908d0c90d7232443551a78d9a03e427151a58832121c8d1c04d086d46865398a2703ba28e28cfc61d0f361cdc2d2519d8822109a8cdc8cb109546662c885a30981465e03980989e87043c08e811b1e853dce0ce819703463dca8cac9fb03ba28128c9c071232301dc271518f80f646228c6d18b189a0644624518b833a065c67251898106138a8c1c79b2305461e208862508be109a8c2c4930981460e39a85a4a30304a40ae40db8bae0fb43d940d781ae006406d476b8f32173c3b587b083a706b40e9517f8b921e643e483e30f652c2e55381e1161545f60fd81f515512cd60fd81f503d22a620b1c163154a07cc570416383da07e459a415f82be006c0b1440f840e012c31f833504451036207839f081902860508017013d1f6e039809e8fb3015c219475d802a1f6c3ec40a9815212ac06a45938f321d743d885930e7545ee88a887aa2670bd489951798c6610c28bbc6350d0145d61048230a2df08248b751578836455a8b9c2b722e308243348230a2df0d84119513587d244d28b6c55f089d45ae104865d046145a620d84750cb6113a8b3c30b06dd459602b8160a2ab06ac8aa51638252062a8b0c7990f69457e104822c99bf10641038059006522de31c84b9086122762db85a48fc3232c44e45658fc222da268c4cb09a215942d24cdd99be33742d2515d8c82016421a515b90f2211a8acc7210609455e2b08473089d206609583bc8fcb1f9440c48078fca201a057c1b1015d0ac615a82b1077945562d283a70389454e2d984930a1213028a8c4d509a60b328a7c667046545360948184a21f16d4887414f82aa053c019514b81ee098c16651498baa06b407b81d4a27306ac89c4235841219a411a51478b66144c260514590861fd646087f4a26f06ac89b48059146201244ac8c11129450e2d984c0a2832334420513f8cd208ca89ec8951182210a412c8cf104921c643e8870a27721c443e8834a27316ec89bc3cb038544462dd9110a22717fc889883ea26b1e643d748d19082233444548a7914e1bf2455c2630595229e46888d3114d1f9e3f388aaa2670f2420251318196070a897c20b041a0ef2896c263053144ae09881d2a253107420f85a4a24f14742a85125819a085414d512386162a8613183cd0779287e55081ef03f2287a550ca0703e62a82890c1c3037e0f3c0b0511f8c7a10da43fc7d710fe17fa88ec7a52237235c416c8ad105920ae469882aa23304a40195117835a075240ac8d910fa205288ac8d311a1444e465887ea22306ac067910f87a2070a0e0c1ab03811a2e34583b70b49) (ReplayFast.packedGroup 6 0x1ccc42988790f2215f444788c520ae2bdc33a87b90ead493e10483630cce08ba574cae90a962d7291ccea100223f1c124900d125201ec7b3904308ba19b481c8491007a2ba491c854b20a924a67e38ea1032e24a291fc5d52477124c2704acd841208cc118835b056124a6750801104ba40bc56d8f852086104c22e8249201a220482a921110a2228c405854b041219b46a7892915d2124429f8057159a08c41168601068e10e40ba812500660574357c5bb0d5d2b360088ea1049240344638acd20392b6e0088ea120860924806803903262b6c03d8f67247648e482a523b80223a84124900d00f63d9c00b819308ba104c908854b109a49cc46680fb10821574798523980223a8422e8249201a082412e902f118e40741b18667045e2b2c910c84b11961fa49424adb9d42064c0938011208611742098249201a082412e902f118e407444090552422152c42888a3101605d41a38adb046522061048880a4131b6c8fec79120ad21a64678868a3df460c2d281310a4d150e2a191ee959b0adc56646378c6e1a9283dc52b209b10442144b5d8efe415256dc22d0cc60adc2724acd85721392565c2b9249d1576463901d1d420044010855d244241ea49ac6492381224e104889281df03bc01948c79d42096c00848b180c622c4104900c9163018c030900d1f8e224e1b0913e9103199c91f46838d0e1a92008d04d0f2600422b4c081241114d629a85a489bb13742d24445883602042b4844e88832334458873e813f07241538b5c802340bc008900d013e413432d844108a2106c2228077089e48ec2a4916d20aa194c3c390530e661d6c45e88cd11624a4493a90391f0a0c9453044459d420044944900c8023027c826865b0882114420d8083089e40bc904878d0f0e15c47e3905300223a84948927520723e141a08325032a14ac5654011a09a027c041916d20aa48247e3834d20a61ccc32d844108a2106c22785550b9a1524104926100c21a0c828864d0eb600444639039107a48cc406925c8023414482990550e664134208862b088a0044317904e8d07413404f80832452095c80e4445a0a618ac20890550e66415c826809f0cb6106c6a890510f5a19343d08adb126a47f4341861d06261cea008c64d0d0a1d6c45e88c7119a20f4440880d0bfe00440ba409fa09a027c91c44378e1a1a0204fc09f086e3a8403a900d00e63f1c1a490430caa0174209904d0ef61e1c82a90530a961ccc3ad8445118510de04f8017004e410c2208451209a115c81c87930ef61e1c3199233086e40bc82a90531f0a0d042b881a1064a0914566900d0a9601fc7e344e9919a224a04fd04d0f26027a15ac4930b49027e821904d0ef61e343c382b5013e3a82272c4e50b2a13a294ac5290e7d4a4e81c9291809a0272530c62b0a561d1204fc44108a2027a3d7c1c7030d0ad6829902f0882413422b903924663e141a0832504ae4074122900d20ae4154220904d1aa248a48b59051056a1e843d7809114c11116451885108894a3e07387f991961fe2450c8c111414a3613786290942497a919c633246547c62e691f0a51717242f4527d839203a2919c53f246520de469883707391106826844124fa1e4c03b8083201a3a84944c245205d4a1e1a788a48a8315048d29038a4fb4134220879324f94a160818094a50749ac9265273807249cc04a527da50601cc03a900d205e3f1c1a4848f0ef649f2941d0431d4240bc941807f048a4032941d02f082601747e3877b0f0e415482986510a960d34908873311494a0631786870e021aa293cc5eb238149ce3f7883d10aa10fe209843ea433152c1a69218a43b48740b8444188823a8482692790f264824939527f841244fa939d02f08fa49cc7e3527d86e6066456a527988823a848268793091e49e293dc049012d49e6821902f08261dec3c3905520a61ccc04e8035009a012481c8f850c560c9429584290aca1d1293bc3c9052549ce93981951f0a49d6024809ca4e70274024878724e33e14817905306820c94564526f883210da936d1c124d7039c934d20b109d494e2dc81bea4872104466806f248520264658808a48f106402992528be317c42f785eb0a9648441a688a590a6491c3ad45418a7e15044529038a4cf0a7c35b52658926139a931cf6701f63cc291dc34b069248ec82a5261833648247e3525f8d0a1a52889c685222549767c2812702e9482632d841b08f2482292dc2b722d5496630786110065495e1ae83bca4ab040c7b35253897a10d225dc4bb095e16928b6c41b0cb211e48b652518c9e1ada927d051249b193c8e048a58c56414a220d04d114a110491c475988de1a02220c77b20aa18bc1228257201a4074104865d046608c438b8347056e1a047b3805f2452414432684790f1a1e1c821905720a6104c22087a10e66214c9238758a49720f44635249919a22042ff524790f22312423c73f0acb159442348bb919622ea452c8a50cb6106c23c8793089e40bc2b08fc703362bb2922d1b1012922968279043114a197480682452471229603284130f1a1dec3c9905720aa40bc328824504ae403480e8209046248a414f905108821a1436a88530d6e21e44525243909a470a920c6870d5148fe1b18232a47b104401e8428a4671064919523b8ad23f1a8d8d1b1108148e63c9902ea467015c91952378cba)) (q (ReplayFast.packedGroup 6 0x106421c444f8836113a18bc20d062d149e20f8526843b081c10e41d1835a07420ebc1ad03ad073e0d681ce886b106421a4431883210c2222c66508891ed603f92368ed701ec92d429d87d21daa06dc79901b508d60418234845b10648ae41cd80d601bc7ae408b896a10d2008c011011620342ba87da82eb0824116818301f1004614e904302ea01bc806808b101a01cc463905500d63d9c0088d4f1aa21f6c04b801b0092011c0c581871f0a3cc41b08369039a40bc12c819f036a407411882b70cc641448ed87b5037e2aac4fc8a9b0afa1e84359816320ae1f345534ae9812e006c0c348c58ff220fa14ec29d0142022a14ec47b011508c603a8209056e08c214bc29707460a72406c08b101a022c7e3806d0852410a405c80b11461ffa45ec6d30ce922c605280e6909700a4068480d82ea10a623d80a086eb11ec20d855f06e905d6045817507cb114405042c18c72491a0bac2c1101a004482186490826022c1f28f8502ea3f1c56d903900861e2c214905287cb0b040458049209e05d6160817515d2410a162c3e522450b060ba88b1205d05d600890430116403403a88c5201a05d4425423380ea08248da866305820b14119484b81162d747c2482180ea025a0bad00d0022410c32481751042214c43c888f201a0044406867523fa082404580110dea1b6c80e9051057246d2410c08b0aba415403a8011208619242098443242215247e38361109505d60ba819f205d203604580110c46189482992172071157603a88808a8320f4410417582ea410c0458ea108a2004422a90390a7e453c7e3921720a61504324913f201a1574817877f20aa152c1a78733101a1d6c09288bd22ca233418c92148abb00447508451227e15728a7c049232d44fe045913580921d5a24ac495098908ce119835b07793a8604580491d424034458902f15d2413e7e380730252465c2ba857b22c60e340b047fd909e23043fe80e49d43022c5aec07524f5150604580110c3e18942a04929836a02fa213c493098905d60458011208624a422a9039242e414c2138175201a3e143248adb1f8e049c5ae880d8e66152c1a7880c97ef071c8e0921302e124a62138175201a410c4948fc715d3004432484130efe1e2c82a90530e66152c94392109253410c7c2808b00221924209892920a6188c56d9039008610a6295842895b70134243919692531e2c2134429885246cc41f4175811601d4821801102ea23162288455252505d62138f852086022c03a888120aa08240088649082624a47e381270a964844429885110f2228c447880b02ea0d1c1198663118a4142494c08b00ea0824008864908260d84119866320a2212c2a4844310a621e444788c58f16414c31192090ce9212e045818b0036025a420c64923b9109e81780112086109c228845520721574045804d0ead20360ba875b249620323abc0750139109e8178011084e1576123900c884f3e143ab8fc7109640e400886252086157442084271ecd21060458073118e08247c28011208619246a88d4f056e025c118822d0032011c331836901f23cc482891db0baa06d40df91c10f6a2a6c4298aab0d66487a213c0430022189404580730c92104c6a88d4f118a213442988cd10f221043f9888f084e19d424c86d112520da41b38acb1e6203f40da80a5094202f482782690d552b2e913818c92531b44104808b00e6004411986010c16198c82886a50da6413a463c20906d6453a462c20915964934118866320a1212e0459217090e49c23abd02f1f0a410c045812710964154458900d00ea1d5c2ae48b1848e00423abd0430cce1d5a425c41324311d5e104823304620d1c15b8acb1ece21440e488a3101605c22aed02f0022096480e43378b3615aa198c34d0a962fda045c0111d420974817808b00ca22c4821408b9d42004412e902f0492403404588931f8e065c463901d00223a84124900d0412022c041866904620ae4828825d205e220482a913f068e1e443c5913520ae414c36d87a123f202445084173853e039a045c7571f0a0044821864908263a8422e83310a92110c42788c10ffa0924806820904ba40bc463901d02e63f1c1b0807f229a08b40e3829f056e3d9c074808d011615720b9cea1032e0044821864908263a8422e83310a92110c42888a31016212c46587e9109a23344208249201a231403d83371ece02540028172918b0044821864908263a8422e83310a92110c42888a31016213c46087fd0492403410488c7203a23140018005011605d41a3822d053e0adc0738f66918b3a8400890430c92104c22e83310a92110c42888a31016212c46587e904924034463901d012a49542a48209056e08c41168663068e05dc0e391f0866f00447508249066e40323abcea100720044124900d0412097481788c7203a2b6c7e3836100fe08b415b8f67033a157682180110c92104c750845d066215249108442866f005c03d855d24c50cc60088ea120861174124900d0412097481788c7203a0cc41b0807f045a2b2c42788c10ffa231c80e80111d420924806807f041209748178361045a0adc7b3829f0312071c08180e886633a847e3819700223f1c56d8f851d4209748178929066e414c311802320861174324841304924034463901d1aa2353c91c853f22ca0cb419882b115d2493c82a92110a96) (ReplayFast.packedGroup 6 0x1b74811806b039203a4072829f044e002c0bc854b204e197c3d446378086467482684990a5618dc81248c58c520294020826f018245148ce40698542043403480a50082127407387fb0ff21fcc43080c105ce14023fec0a1091e0384050847b22dd1f5e1f088ca8f5f071c7e382288de7126c8c34503a30e10069048500865b11ec93942bd853e0c020e6c0430216029424e892881c3028424780a1002210a40708f5d1ed23d9492381cd090e3d8c22886252486448c78d82bd1112466c221888500e63d6c123854b24ba3d8215ed2790cea3dac36886f3048e0a2c7b792871ec10ace312867481c310a405084510022121c0708d3d1a7e403c805900900d61924312810b23822134427919b2282482c444912324f219d479390110da21b74379828b06020c1c8099015053e0acc15e840101d20ef40e391b5025e01cc0c340e188a21ebc3eb810b08a2491c2098d4f109a2154427920b233622240708865228201a43fe8d551aa640ec7e491c301d2039414f82a70006029482d8f33008e221493892532096008c294819120be3e1c2ed816109fe140c19684990da22b2c1fc83048ffb11446a7919b1112213c905884d228201a492392790ffa231407480e5053e0a9c0018f1f0c4a461c33a84990da21bcc0c683050516100c8314f1fa07a40fc1458707060123162288d4f2336222493c884f10ca23140e481e51f9613fc1458499031923162be8791141607242ed8fcc8ffb353c8cd8889109a45049238f250ffa448c46240e18a8201a41028073110a414494280e101ca029479688c58c4a19d437987911e6d03868a08069040a071c0c3818923ca04941a3822901c21d744628f2d00863c7a462d123007e3e023ebc8c50216353c4289203109e482c03487d720623f248e18199069248723ebcd4f23362224427920b00d2491c93c824720561f5c7e090330c4a03a41458675053e1b4418048c59a9e213c9058855082601a41028073110a41443eb824725091ebe034924708a2411481b8247205a1ebc462504b88061c3c18248c59f8a07240858625118a3cbc9259289111222343fc886501d2140c14f86d10de60c14201904aa51349e433a90470da21bcc145904b250f100c18348c5814a231489147af821640dc8228069040a01cc44287af1e5d4a1603988851e66029407281c7030e47940928f87007e1f8a93cc6210dd219d21aec35d03151ebe20880a52246010441f87f90faa039409287aea4e7121c81b47a98da21bcc36787a9205105b60b6875ca4e3109482684990936187c82c828b0e0e4902931c5b3097d489691291228faf40c479587d72055448e0209122a4c318ac826525d8efe3db292dc53f24dd49563198434a4a746ec4fd524d8b2a17a2925c5db0f22412a923c64b0caa4112557c199069a2aba91cc2591ebd48de3629174a4430f2c0e0521f87c2073a90ccfbd1f92090c7df5215861a04ca909c0470135413e8279031200e090c80b52118b7606fa3fec0671e5a40ec81b80a50c9207243fe91c092cb03944b2920b00293f0e02086492246489422147d78082448c32487d69e4b3c947e48fc51f86192403580410fae448a906c2b91d4148264328842a3fb172c0e851fb911219d28fcc639084d15162a2911ea3e301dc46051ef8bae075a8eecd4b1a9a16928e1c1c91f9146ee2ea81d0a36b07247de4fc183923f028d9d279233945e631787010d0145de3c38546a0af415c81648c5918a03928b7d0452016090c80d515d8cc2113a8abc6490dee44fe8e09133a35e140a898c6f70dca416a891c49d230d448609488cca21f1dec3c3873b0c39415e80d825920891a462748690a0ab1f3c20648178fa21032100c5cb222d02fe05281b5007e02fc10088170fed414e2da81bea0a3042c08b8f1aa09f413c12382592009413e80f823f201d410e2729039857240be3319174a03b1f34206500d8b8e47d27e3c3470311234e2ea83ed222d233e5708ab303ba2a92466c18703160f9c465c5d5222d232645086b6918719a422748c18cb6113a456d12923dd05d603f8174914701e49064887835644822f8c06d0be11a2e3ce868a811710640454885808e025a441c071012d10de32b843690fb1b6494648798826484241ec5bb2261084e1018212836f069c0db442588221092215c4110855072e0d481ca8453081411444438826110a3d3c7970f4d1e8e3cb87a28f4b1e5c3d2480f90fa203a3f1c83d0fc51fbe41e87ee8fbf21e43ef485390f2214a400c879100121664568858900722b4401482f919220ba41cc8cf10712176467885c9077234c41d48779146230a40bc8a3102d219646088648fe723343f947d591961f522ffc8870bfd21d644285fe90e7220c2ff458790ee161a41dc8730b0d20e643a8586873b20e41ce47dd90760e7200ac7dd00291f563ea80148fbf1f7c00a47e38fc600527c2c6130d4d3d9e0d592529e6301ac926461981021862750c2092369107e20f91ba9aa31e648fd4d4f80de470a3ecc4190fb12d761ef9132916f106445b4aab883245e2553c07f22dd2a6e0409156918f19748bb480d8356443a099c1af02651cee3cd873a84cf082c13347ad8f321eb23d8c7990f611ece3cc87b2845f082411741bd835606f20dfc1ab037d07160d581c48447081c111421f840e087a110c207044110ce20c84328873))) (q (q (ReplayFast.packedGroup 6 0x2ae602f8ab8851b01a4789828d20c23db611d9083049a42a412a910904a2432c3da90010ed63dc40348f131ec6040c7b890010392494a7b1c069032e3c4a3fed20b0ff91fc62448680851b01a47898f2521960a34841824904821fc2792c0691e26095c12e87f1a15244241418f60851b01a47898e3f1c7a0a34854825b0fe10a361468283044247dc300860306562b341588021045e099c1af83bc95733cc40b8d1ad012901a60b890a900d2011c55c848f2212090c4109082851b0cbc1464ab980d2011c7b190cb02e242a404e80752106090c3f8c793221101a60348f37220901a6918817121523d5c08c8f252002439c2088041093a3db455c8f71014a019c3f8807700ea43dc841845300d11fc679290011eae05c48549275013a3ee4025812720c2080c13587d50fe2030255ccf25200205c40389275013a3ee40258191157241827b6c1712152114423d848f21ee442403686f70f5d3c967ab817121522b6c8738f2508a2122c24791052212046424e91230dee1002792c1712152465c0258f2520c13d8e0b890a91ec608fc8414f6b8f0e44327b1c17121523d8c12c91089ed318fc1114f6382e242a471f8e3d1ec6092c8304f65879a44b27b1c04b00ea0b127b0c63504412ae627690e7041e42a47ab8297098609ac24e8ab89eb706d450a4f25849e08dc125910921061ed4865428d851a0872162c65d0c6a48d48ba8223058a08824b2c641044500563fa801482e30f940b84231839228ca0b8cf2521064834885807504623dc44b290f700d63cc4426884f2282482c43281711eae029479b91050202039c14f916b22ea442430086dd224614048738499009a121c21a4f378916028278dc7210d013a860268483013505c6792908300ea011c04d848b02e1259e320822082e325941188f2502e2420a4b2cf25210601d44b28f57008e3c6a4b2c96508ee02824b2c2311ee244140808f2521063a847dc803f014a01d423d88c30ac246ec8008067024e07244b389649e670a0c1104f2780e6025a792c3e51d423ee4050848708f6122c24790e721ee441488480431a9e21348a09187224612647ab818d050608f48304ea180923a8487b8f1f80ee3c6e23d809c9d43012441090830142121c873848f2212122c88282311ee201ac3248451238221348a091231eae012412390cb047a41841418333043908c60388ea100e2025c11890830142012c830823d091e4422118c231219601c415b915f06c20d7c04b801901f22ba62ea81d28463028422880711c7e38f478d906100960d1488484c915d2091c7ab908304620adc300866922be088411190f706160a0413c83bd06d20f74800830500da143c8e0922522093c6e129823922121dac8414ea1a1ce0134243809a95d3190c32582312105132603888848987130c2c684c895971624270453b858e40ba29ac03302f603e2272c3e706e1038629d85348017004405080e1001610a47b28acb1eb601b403a8451091e121c7b48f6309ca3d842ae8f6d0a963f0c4428f1a89cb002c05080e1085213942478f69241a48e2565c00b01c201d4050848f1ed22b2c331920d246a3d7c1b082591ec12b2e21484e49017010424e87ae901320a43ee47af8a02218c4309141233646ca3d4c06b1e620a94935463782524592148c6f70dba408a119c30b067505de3339174821715ec0ae40e3911619d205fc7fd101605da005c0110216028424780e1017e1574005806b002201d40508451090e038c11982910cc63a8491a829f06c21ea48ab905d0c6e3f223d4c06b204e3efc31bc7fd24d221e2148c06b0c6e0a448988649227d18de80f90192046192431286dd24463cc2071c0a1090e02fc005806b0022038422885db01c61e4482f90412052192431286f7065b488c8e040e98b32168c27140bf8022042c050848f017d038e21d8170817f004407080750142038c8188487207603a4119901f07e202fc04b4291a0b644c48998f30817f011c0248f331f0e12740cf80be81d3002c0358011014211442ed905f01d24704328877720b903a6427920b00d610ec070807509ca198c8ba829f0ffa03a47e481c715d108ce005843b02e20382071c00b00d6004421d80e100ea0284228864923822134427919b2282482c444927901c6189433a86d10dee1b740b890212046198c34391750c6e0a7c7bf87fd01d23efc0e391e482e301d482140e3890e10ec03a902b2086096480c40a38c161a92005c0a1065a1ebc3d484291a9a352c00886f70c4a0434070807508a22b2c2ae90490c8e19d4445888922821fe440491231e5e011c27286631d4208cc91a829f068e0d847e280670392038c05180030016461c0b88499093606448238f83052206e406c4acb8cda0b4482b47fd80ce49f23d7c47b091e41123d4c0e100ea10a4821901a8cbf448c24e840082f3234433a40e182f23d7405080e11ebe123c1218f6885670f8420541798ffa004407080a102f24014159848f201d0ace03584510c921bdc8e0919b1112121c159900882f3028424780a108a21ff40088d4f10aa1504427920b0caa042c0358179054203a432f8243238505e605084510ffa0044070848702f2406232fc7af01d105e680f86251a9e466c44488512406213c905884d22821954085867524f21b4436e902120461a1c31b8f7f02f24864039912082f3) (ReplayFast.packedGroup 6 0x199c11741cb8b8a0f6c3aa81caa0bb01ec8af505b8c76088282bc12d20a31cdc293504b86c201fc8a6481585aa404a0e5c16f0f4e20540e550498f924a2a413c39108110ca603f915e84ef0f04184837b04220ca44138276a08b1f3480050438b6a4802820c5b1240140fe1e58408a0130f7c17c840a90eb16d4804482f892612fa413c82f104d1f7e3ef8874a0771a8434e861ca0131f2c9004b77a0122dda2c1c8710aa1129645386fd0b06129445447a58d661e922cac595098940de31c926ea05f198c117502d8b6a0702815c6c50595409e11d90689f0f0f2417a8f8686a7089c1a9502580f600ca809c6b3114d3dc63028f70906720b441947dd8b6a1f72804d00915d9402e3e783910819229e45387a4a013078453e44a590ba12923eec7d124010aa618482270fba20b4154500187ba0e3c2044fc387560a527dcc15703813e1e1ef840a9f0716d491047a38eaa1e8a46cc145036d21c643888d89ee3184c3524f6380aa08727abc635043d3c962da91369e2716d40e14e3f8c6a208e02582208a7711f48f8443f80f24462095c12b062d039627b843e817b14ac930406981ca02f40b98069210505ce03d853a80d301a47898245049205ca3acc837104609d21fcc70b0d010396072908300d23c4c1fc824521951a2632b86808c0718cc3ac443fa48646721fcc79322120394841806904923c4a1afc6411f710ce602a8f6281cb0ce48848f8700d23c4c072825721510d6e2e89116867301a478980e504b642a217fc0550c7e0ce411142c590de1532140c053086509e6236925a84cf190402c843881cb02f43318f7100d23c4c71f8e3d057245d41178021002e0394386910904ba0954865906106be0d6c7e183bd04f205b6344826681cb02f415c8663045e01a478980e50c061b3c2e983e90f6205b48848635058905b605e82b90cc645d400b822f00d23c4c71f8e3d04ba0954865906106b6100c7e183f905fd039605e82b90cc645d403f8083002e08bc0348f131c7e38f4072910904ba0954865906106be0d6c7c140e5a1ee104c80080691e26017c1408793219609440cd90611e4a3d5c01b80a501f602543f587e923361fe48e0843f01ca17dc0b6428180d23c4c228845705021a027e6c5a51f9704b42934fc9856e0c027e3c129066605827e2c56108da230a7e0c33504453ee602c926e9f03132c2adc55b0aaa16927b7c53f0fb13db6320847f0115120631984810115151602b85448117014c04544dd89b613727b5c8650fd93d8e31a8bf78666088a566c7211573120434042b18cb61a02146c30b06e10a1e2b888c0850318cc87340bda21601a47898e3f1c7a02f400b803505024424158828d1eae014c028804f21ce41847dc823b049a094431690832152432c32e876b159a1ed47b883fd050e400402f8f630576441408380950fd64504826852b1ed50aee39083068563005c00d801900d23c4c15890a91572439c23082bb0e42441255cc0691e26337c162c79320c2094486542bb88a201a4789845721ee196c3c98681219618d41289060856301a41588f12851b0a0488480691e260a3485482b184ae3e1a146c281221200d400b80691e263f040348f130ed645ac7b8829f00be029407d928321ee0a3404a928f0fd10a360348f130ad20aea140c035002e00640348f130492191412e825b04aa420c86590a920c2016402a805121ce3ee47ab8463050243dc032828d20020d848af829f056e3dc405280fb25050a360348f1300ca064c0938ab91ee20adc8af80f9068e2fda140c62500d23c4c231825520c2096c854825d219609248418e3f1c7a3dbc44986691ee24004566805f01f6064c140832f012a087c3f5863f228241ec88640bda21601a47898e3f1c7a0a347ab80bd0562418416291090492097412d845d2106432c8548fc521ed0b16158906108a201a47898e3f1c7a1e4c8658257048a42a484182c5118e020c39090f708b64412158c0691eda3c4a0b9cf87221102f60348f1302e602f488482b120c208ec128908321961ed415dc19720010ac60348f131c7e38f431a8223056240047e0807f05890ac60348f130336064c86583331f7102f60348f1302e6023401b8e3f1c7a092412e825b04aa420c86590a920c20ac4011808300fe01ec87b90011ee2064c0528f311f72213419987f3043a056c13481b301790ac67e18acd0c02088c110832b04f20ac41de835f22bd05ce0348f13006e38fc71e82bb21ee3e047b8805f01f602543f587e90fe61fe40b991090492097412d82552106432c85490611f8b020c3348acd1f870a04197821c82e701a478980fb014a017c7e190610476420c041817322d53f0e32d80691e2600dc71f8e3d0c6a088413480c109323f0c873849d220a11d4340872121520904841808305893f0e23784349f0301a47898f6f22123e04854876b1f83420c1228f878f26432a7b7c07d00d23c4c124825b210645cc85442bb80d23c4c71f8e3d1ede441455c8f7105764424124825d04b6095484190cb2152418403d82b722be45d41ad835f0c023e0e1118221065e0fe613c83bc857701a47898e3f1c7a3e04854876b210608ec1229061219618d41118221050209e419583bd05760fe48ac4f8180d23c4c71f8e3d04820934841906100f60b1255cc03701f62ae27b7c64f00ca00dc08981712381)) (q (ReplayFast.packedGroup 6 0x131c1d283b30916134c5d18cfb08aa340c3c383430f261f9244cc1ab223110ae620804d0096012465f8c91049e32ac3c38c891922327c1d285910766167c65b83430a8e10aa398c7310426096c655865719560e941db82990482093412b8c931922326c91a8635071a087a398c21312ea1cc444d897b1132096c26c8cd49133096c44c8ddf00b22ae61268d529133044422b889892f7134c12d8df8918b1284231919c9137168c2c884c50e62044413783a5076e0a64521849f04b6382a398c24d0e611f962c885a3098e2eb42508db91bd633dc1928b988e631cc4043913704de25d41d283b70532168c0d785910b3e06c466f80550c6a131c12b87e5221a151c1208d6b19d6360c250852b17491f961208d668e63095c1098657022225d41d283b7053206bc0d8817322ea48d43f28cdf1eae1cc435d88c7071a11446638db91133128446247e58f263512398c01f074a0ecc02a86351eae46f43458749067d1a2e1d9859f11022e5a109c975003a007c1d283b70532168c2cc83ad0b220ecc2cf868b15720b2c109824d04b6095c44c87311ab2389c3f28dcc91330ecc2cf8c911956326c3f2c6350cba220465947318b22168c4ba85990b3e1a2c1db83ad15720b2c109824d04b6095c3f284c7059a00d400e801f074a0a6408887311132128466e489984de290a398c7311bbe18a443e84a108ae224644c915b23391cc6327841304de1a1432e889b1a8a36e431a862910fa128430e889112f61cc443f489b8cba0ecc2cf87b51102226c31a8cb38c3a2e5e886873a9137166421d859f0ad6352468a8d5f0942152c5d347e5803a007c1d9859f00b2354c44d8d4484270edc1d68ab9059616442cc85a30b3e1a2c4ba801d003e0ecc10987e5084245ac127824b18da317444dc65d0c66220430e87890e751f961098c4104de0e941db829912ea2ae465986d90d0a0a7c2d18591098e318443e84a111221f84521925122dd084e4ba804d074a0edc14c8cb3042645ac12783451bbd084e1db83ad157225d40258cbf0b22168c02684c700921b6434282cb053e00d41d282990b32167c1098c9110fa12844488a430fc2046435b80110c9e45448ee42138db2093c125821309420d14655442b8a560c9c5cb42138c521a140d58b170d2a224444c889b0fc2456c3f286b70856084c321864d028a48d467983631a1d32ce2d181ab0b2232cc63a826f009a01242638de71a16128488c516f876e0eb46208c6502324544634516ba2d601640268c50a2d731840258d48a27f0d84903512d993e115c64f8ca308c213546534cdd9bae135489f4b93835e06b40d081931a8a34541b0818495732ae45c98cdd225945666a484571a95455e02b8ce6a25b314489b825b22ea19746a94cdd97262ae489b824d049e45d432e8c6c97272ae45c98c91049e08dc655916b19252e4e2c885a312ea013426383a5076e0a6455c8cbf009a2e4c66e8d48972701341278237172612846ef916b1ad544660da8b16957316442d181b1035e337c263897500960e941db8299157231041208c9322ea197412d8caa957309bc55c8cdd89422e4e5c982d914852ae663082411ad645d432e825b1bbd25f654d89778abe0dc24bac3a5076e0a648a28977074a0edc14c81af075a06c44be8cbf12ea0b2c104898d006525d665f8975130e168c0d7859903622ae41048033083613aa65fccbf225a32ba65fc26b04de355a55ccab9054a0a846bf4ab98b4616642c8859f197e0a8c66e4987836206b407c497d92ee0e941db82990b4606bc1d68591036206b46d18c971b5235044be8271098e106401982090596358c4ba82a701f2330a4bbc3a5076e0a642d181af0b2206c44bb8da3192e261c6a0897d098a131c20c80330412358c3088609047a36743858ab892fb350413881af036225f424f84a11b32364420c8033041218246b184350906262611d8c58930f0e941db8299228925de1d283b7053244648b783ad12ee0b244bb85a3035e16440d8915904de25d416d91452266262401989870e1613148ab49898b46166420d89890e16138a8a2c1af036245128b7d119074a0edc14c89770b46164426c84c522ae45666498237048632447b08caaa2af06bc0d8826f12fa44fc24f8cdf1ae6453611b8010a28b08841038607006525f60d781b112fa25fc019513fa27e127c24d8c9ea27f329c2508ddaa26f44dc11b824d18a944de69e824118a144ce899824f048634f2899cd53046e35da88cc3a5076e0a644bb81af036235ec88c8033040e44ca88cc3a5076e0a644bb8d7b223244ce11b8d5692ef168c0d785910362082401984190c0e131c4bb8caf226608846ab51338832378c303866304d625fc24e8e0f049e388c385824d0d02123463849778b22168c20c84c712ee09b44c649778c0e10644bb826f12fe12841108d4892ef08846484975835e06c44bb8975006544b61368c90a233181c1104b0583fe2c12886c335043d1a6e34d869f0c39442e1058209059144262dc80ad014e16941d381c2a20b07dc0fe89f8830305f40c08032a1ef106420e84be83070f9c2e8818303a50cde2e6833709d5439e2859264a19728740ef8a30960b07d40f48b04a153436477d845721d1420e3829240a0f7114c2308ece8aaf155c2d250639d4a41641249010a0c31d8c2e787b08b8b1f043b18d5087b7) (ReplayFast.packedGroup 6 0x1a246ef4443800e0edc0d783a503621ea45e78bad0a0a337c14984428a0b134c60b846308ba141260bcc6508aa31825d6c7a902e206bc0d88c1d19be2eb45cb4bcf8f5206bc0d88bcf182e337c60ecc1d08c611946ed4c1d98d2117c6304c1782e2096c5cb4bcf82e2096c5e78b9702e12f3e3d48171076e06bc1d681b119be2eb4630845518ca1354166824322e231525d6c25b02e11ea60b8825b0f51110e31c8442951314f421846138c261ab2540c11f0222329a3d4c7a9182e2a2463a81710dbe2eb46308c41179e31a23d4c7a9151231d40b886df175a318462085a30b22307463484c1093a04645404c1d835a11cc5bb47a982e22a2463a86df18820e940d583ad035a2f8460b87a9081604548d04c17835a143c5bb4be18b46166427047a982e21e4412c8c5c81ff029407f87a895132eb46208171000e2a24381824304b2315462e866322ea05cc4408aa7053e311463e8c4d014a03fc323806717c2134c9368c6497c3310462280ff18c2168c2c88c6909821bdc24e8a809513001c6208bad18c205c46408be118d2134c3828c6519021bd42cc859f0486096462a8c5d0cc605cc4408aa7188a31f4626856b01fe152c5444be18dea2f3e891849d023210025d6c171035e06c466f8b97849e3142282c4d31bad110e2599082885301942214213835e06ac02a815c82e3084c6ce8c97035a14142148d950c9205c462c804d009636446a0845504a608f45cb8d8d1ac636642ae9123227e36c441f8d19233601b42a5844282e3095412e845d049235046c68d6300aa22046778db100ca00d40d6810f227e346443c819302e110a628280350426367464b842918b209545d68d4100aa33ba5d6c1af0362095412e82491a8236346b18cdf112624f43348d911a3245d42318193175a3664891811324892eb61db83ad22a12eae0d781ad0ac2061a49ec06500c601846ca8d6311263462282c1af036224f401986070a091f9612e82551b1a2fdc6a045058a0a084c6ce8007162e36440d881af127a00cc20d8d9508aa2e5c62c889b04ba09541248d8d1a82358c3f28222927b084c49e8d9c972f06b42458b76962f18e423f89d3896610d2282c2131b3a06bc0d88505006624f610382091a8208f46b145059b32084c6ce8c97000e168c0d58591035a106430386151b22130424e894712d6141436886a48a0b448c4218865093a117c08b81df0a09084e64b85a3035e16440d88213127a00cc20c841b1b2236544e98d990982127422989bb091e316408988f893a7084c44d80070e2a18bc3f8493d800e18bc1db83a5040e185c1498b17074a0edc10382930c2e084c003862f192e168c2cc83ad0b22366449e8d910982127435487130e0236d46d487b313a61e846d8916d09c124f61038d41074a06ac1d99233090a33bc937853d1b5a0d0c19381b512792c5e38a86a6913706bc0d892588e63141c34046838e021a0a109c73118b2084c6c8801d003e325c00385a30b32226c6cc811308c22c5c23c8d9500ca2e5c32b84e0972f18bc1d9859f172e36a4343910e972f202c370878d1b692c5e3988c5904263644003889b1b32118464b849d233218bc2cc83ad14821a048bc87130ef636a46da87b31b622c563d08c1c9483168c2cc86570cb6138244dc62f0e2a12243c986811b1a19741228d628e63084c003862f0092123c39887150d02195c44d47318426123c6c8804b1a8201241d283b70526325c0d68d99233212743988211148236542298b7694830e941d683b30ad245b43c98d1906e236c46c6833b069a2f3a4bac5910b3e45dc60b49298c161ab244dcda919de36441d28599075a16441d9859f0f0e1e343bd87931b5a151c6da87b31b62363419f852b0f420c945f0421380b201346a08c5904a22122003c9750426001c6c88059009a350462c825504a23674424c7931b19001e1098c971b4625d41d283b70532168c2c884210c521284263889b04e2350402a8cef009631642108035035616442cf89291482467442188490fea1fbc10f863f1b5a151c2958bd9167e02d409e80069483118c7ab8d9c9253012c62c8055074a0ecc49484631b3a1e4c3c3833e92530154677804b18b200d48ce884310921fd43f78a41021e001e04a80071251290602a8cef0096067462c489b8b22168c21084c70426325c6d184a1074a0edc14c8bac8e6306ac58b8049036a33ba109c975074a0edc14c85a30b22084c6578731098e378c44d8c71009632fc5cb8a411486122c7074a43823212745214a419bfa06ac5d48a41162a02dc5d14ba988aa2e961a28e22973b06b45bb4b97842625d444d8c710096355c1278e2316b311f4050489b84260e941db82991136096c711489b849a355c31a824104ae087c6bd8dc90cba1f961c692348e6301640268d57049a31c2215c0a501fe0302109c3a5076e0a644ba82130e6210ac13785a30b221f9444d84c518d2127c08c8a4291371cc41d283b7053225d4215826f0b46164444d84210942131c0d68b5903562c5c1d283ad03be07745d48b9d0bce102a44dc3a5076e0a644ba82130e621f94215826f0356318402b889b189125ee125824f18ba1e4c63647e5885609bc0d5804d00921f9467b889b822a3d6a3f2c5910b4601342638049009609bc250889919ce1f9467f86f1175608dc6758663246d1f9625085910b46)))) (q (q (q (ReplayFast.packedGroup 6 0x1c0b8844308ea005402f862f0b4606bc2c881b1016604ec6288cdf09821a0c5f0413b802a11d42d1859909c20e941db820f052605c4003844308ea005402f862f0add02ce0038171088611d400a805f0c5e0edc0d783a5036202cc22d84611bae337c149813b0ade380209dc5a30b322b8a059c17108ea110c00a805f0166095c3c98c9a816705c412680b3006e05c423a8a810886005402f85a3076e06bc1d285990b22167c0d8813b052647740328257226e1cc421682090f6a220442a8d150ad6357c3f7854b012a26045d38b930066455c8cc413b82e211d4221801500be04ec12b87931b7904ee23a81711502110c00a805f0276213c432824104ae17aa212cde7084a332a2f5c5010df2168c2cc84e109c605cc6b3878f1b1104ee23a80b302e22a04221801500be095c09d442582e635aa09dc79300ca06c40d78cdf006e36e41208d6702761fac4318095084a210c3fa842b198e05cc3ea8dcc884b06c40d78cdf1b7206b48ce84250bd614a421482130a9233cc0c381931a3904ee8a091b2816705c423a80070886005402f826b01661fa48cd8689027610b23eac6e50a0110b62d185990b22167c8ee8d4500ca10b43da88811a2a21e46af468984ae05c22b7c68708df1c04353442d9a9e34f209dc2690b4606bc2cc85910362337c2608137a5021382059c17108ea110c00a805f0166019403180611ade348c3da82571b7902ce0b8826b006e11d45408443002a017c04a824104ae02cc6b78d4b1b7a1ed419c8d23032633ea059c17105ce0b8c1698257048209ac23a8a810886005402f8007035e06c4209850110c2466c8e086430c9e02cc20c8cdf1a7a35646758d44816705c41358269088611d400a805f000e168c2c884c12502379c0598d591b9a0ce468540b3806e0edc1d281ab075a064c09d80b316362cbc5a187130e02101c16587b51a6102ce0d781ad016604fc09b8425107e1f544e289cb0ade1c040c38d30827704d40d58b3b027e25d202fc5a3035e06ac2c881b1035a32ac6368e0b1bf200dc540845b0826019402f842d04d6354c1038cdf098212446ef8b3b136e26ec059803300aa340c09d87eb012a090412b81931aee33dc6e2413ba2821d7409d8424885b32ac6368e0b1bf22a0402f806508b600dc2d181af035616440d8824d1aa6081c66f84c10922377c59d8ba3137600cc02a82151a062f5409e8145012a46c4212405f835e06c424e8cb71bbd0056221817108de31b466e8171088611d42378e0b002a389c3728c6d150232ac0d881af08361a241048033006a377c230849d049a354c02a8d03085a017c694442d91262f3a02fc0610326292200ac17108ea110c2378c6d1502382c65581b1035e106c34482090066168c0d58591002a13046ef849d049a354c02a8d03036a288200ac0070d0e110c2378cab036206bc20d8689041200cc23a8171076e0e9431c8cdf0526354c101826b0d5a015c6818c6d150232ac01a81ab093210b426f8cd5148a2854476805f014a10ac09d801488df1a2423a800708de343e31786870e0219a42d185910c0613043524ceb84123662237c79308dd29262808f6b012911be3c6846f149211d42cc85a309ce36b42c884c102e20e941d687b3080e33ac6348c7518c23174640849d07e630248b68d0e99d70eb42cc87b3150233ac8b68db508c2370470f8db11c3536d66dc8df31bde36c61f987a114ed36b68968c40949311e45ce446f82e211d40038689074a0edc0d881af19be0a4c23781b1035e337c3b4c7930e6111be23788c3036206bc20d8209006610843348c4118d231d48b5811904d649fc30187130b8a1da46408a491a1f1e8463e46899a1e31543448171047e36a63c98c5c9b3318bc1d9859f0d0e18743c4877d0e75343e34481710482095c3c98d6699d7384c2308de68d171c04352468988861a2a23ac171088611d46368ceb076e1a241d684d5059a09048b88d7699d7110c23a8c6d02e232ac34483b7035e0eb40d88df919d60b2c65b8e271bf2193c6368111006e377c22b8d0e9b0706bc0d580550666056a687c065035a470412b88551b8a1fbc04a819d032e340c8258d2899ef44fc6944ceb888611d463686891c4e32ac0b88ceb1bbe115c07f898719a933ae0b88cdd835e06c465bccdf15712a2623f8a888d1731b465b817088eb1a2c34485a30b3211d432d84ea88eb1a2c34480070e2a18bc3f884750d0130766de84571b711a2e1d283b70d160a4c00387150d120eb460e8451118e0b2c4c34cbf8c5e028c3404c1d835a12245bb4b57806e00f464f4b13973e2c4c0ef8b568fe3168c2cc84ea8e63093412b8d448d17001c31787150d561a9c30587308d13001c34387050d121a2c31786a6807700ec01b8c908d17001c344844302e21a2c63647a988ae32fa345c6870482093412b8d771aa6371410486630c764514345801f0c391a26003844302e20edc1d282930f521fc465587050c761a2460e4cbf89a637e260ecc1d0cc632de1208d76996715242144c1d89a637e40328111183a38b432882411aee05cc8ba8cd5053e2eb260ec77f179f095c6e24bad814a49b23f8c657000e1a1c38283a5076e0a4c31d87310d491ea62218007074a0edc1498c6d0cae18ec38287f08d1306c40d78cdf08a2134c282868918d91416228850508ae1a246fc450588a2) (ReplayFast.packedGroup 6 0x15be0d881ad00e203e2281c665089d13be2d185990cbd00ee2d1859909de00ec281871d0ade0adc32fc50509c117ae33a88d1224515be281871d0e361c5c27785910b3217a432f8731035606b454c856f0bd6176c34447318b2216642f481ab035a31a464085db0df32a64344c8cf0d0728dc0ec8a248cbf168c2cc80a10cab11ec27045eb9c6209246c4456f9c1609246b94503807613bc00a807d0b461664270801500f601c4173871508dd03a66ce845d1b2900ee27783b7075a140c38e87150e320b342878b9d0076005400b817101420b9c2b78d9d1c4e03a4718456f88c6096c58b8d90807700546618cd50076096c173403b807601dc6658455199d141604191708a07110c277c4ef0e021c1438380150b46166428182e7231211ba281c5a30b324642277c7070e02005403d807108de0b9a241c1af035648aa237c46f1ac6096c6bb446f848209246ce44438b461664273442d84ae359a173c015002e31641738c4500f6110c1d283b7085a0a647b09136885b110c00a82e7188a01f403d807918aa31641db83ad047e31742378c7505960a8c3be842c88df009401386571b31110e00a82e7188a01ec62a8c59048631b2216cc4d18aa31942cc83ad0766167c63e83770ad6152c1a78bb485cf0054173807f189a310462c8171074a06ac1d681ad0392284c4bd81b518a231246c1840518ba0fc45184425982e31b2173c0dd18b20edc1d68c5505920a840b881ab035a285c51681d913fd0736317868082e300540b88c97021e03f462c8071198505c608d8115021231040388c84827706ac0d688e511d2077447940e987ee0a9452740b38c0e1824019403b8c72013424189d2802b02cc0b881cd002a0b9c024804b01d205c41278c9119ce0e941db801500960a4c0b88115036a00ec0b88007074a06ac1d6813b142a1c64171840b14390b9e01d8015041f122c04e40e981d202cc0b881cd840e0824899413b802a05c41db81af074a06ac0d88a2711ca0b9c0198a1500960a4a074c0b3195600ec00a8171035e06ac0d881ad01d200cc04d85070a1e143409d88e511d2077c480413b85e2253c05b89cc81d300540598cab02e20edc1d2804b00920a4c6a98d0304d604540d58f5a816700ec00a80070b460edc2cc83ad0c5e1c5424686810cae197432d82cb130e13aa01dc007016600ec074813b08de382a09dc015016603a401d866302e2001c91a813b0c76012c1118259071a370209dc0e9027605c2074c0150166082423a80e9039a083c22c845f1bad083e0e680e9016600ec3319175053e05c422181190d6200541048475044a083c6eb84250c9201ac5d6420f836206bc0598209085a00cc0b884430232168c2c8801508ea1304107442d82e203a437b8007016600541048475007611bc22181190cbe10b20e6c17101d2001c0598015041211d401d846f02e6110c0d781b1083600cc0258049085a448c42187f5049e32f40e68ce6885b012c21640e9800e02cc2d18591002a082423a84c1007611bc0b9817108860edc0d783a50362377c24e80e9083600cc02580490526354c681826b113111be0b985a30b3211ba221c0b30076001c2d1859902e6110c655846f9a1e138a221c171016600ec0b980150412168c0d785990362110c02580330836138a221c24f192100ee2218015016608240b881af036200ec7058be1083600cc025813b849e004201dc015016608242d181af0b3206c401d804b027500ee0b880150166110c01d85a30b22082423a84c1076e0e94149846f148610b66ef824f1a9104ee019805f8836138201dc26900be10b41048475027600ec22f8cab04d6354a01dc20908ea04ec0d781b10076141420d8033006a11bc08c826b093a354c898850288df32441278caa8887168c00a859916b21382216cca704d6004209dc42d193d02ce00a8171000e0edc1d281ab075a06b4059813b0526110c23782cb17c244cc3178a410a7611f434085730e26102c27782e3161e07745aa44ef8b4616444c88bb7177a11d427784c1177111be0b8813b08dd14162d185990b22167c651826b23b9110e09d81712266110c0038171002a04ec1d283b7052644cc520862f035a06ac1d68be10a7611f416b82d30d0215cc389840b162511d60d781b108320134019446fa266110e0038687074a0edc09d82930c5e11ba216c26b1a9104ee05981b1035e337c2d185910982081c00a804b006604ec0b881ad085a327c649845316ee123c1218caa885b06c40d78207009600cc66f842d1ad6110c12187931bbd110e11f8db8885b0464107c49d11f104ee20d81ab035a328c6eb849d128e25ac0ec8924826f081c0258032816735cc653801502e206bc0d585910b3e06c41218237047e382c0088dc1040e337c0258339081e00cc6ed8cff1c2e151c29581b51291017e0259144807710ec5f0401588ea00ec634801502e2168c2cc84e109c609040b98d728077001c0b8844308ea005402f862f0b460edc0d783a50b3206c40598499026e2a0401d84e109c61c04940829319be14140b9813b093a09046b5413b9946324c32a813a807706bc0d8803b19be2d5a09dc06523820904126825710aa324c6488c9b0fde0ce43da80951912064c6464137816612640b8844308ea005402f80070b460edc0d783a50b3206c4620849d18c2337c14981368167)) (q (ReplayFast.packedGroup 6 0x1a1c27582b7084a252612e82451aed249638e808511a21fa438b8cbf0966240411c825118a924068ac8c5091a3094c12e8c508fd331b41288d528e2f1c5c32e81cc8f6b0adc275428f8c760a3c110413b827606ac0d687b512c607cc49d47b583b6079c4a0471b896e473232fca990cbd0216042871b01410ac638b862f05611c6e00b8047002a168c2cc847b091623b4271465fa32a27e223ac1ad03562c248e3413782ba0d0a059c1af036202ca042cf37012e168c2cc919280b70a1482d4007826e383c02d8925000e355c02d81371c1e12243da400780b604dc70788d10e36012c63880851bc6016c09b8e0f00ca12247118649000e11d43f4400780b604dc70784891c46001c38d804b18e2019402a8d07006a11440d680950cbe09740c98dc9227e34b2003c71b009631c400b8051000e32bc07d890119b11c6e09b8e0f00b61c6c2448e228e37016c09b8e0f0e3624962458c708e37016c09b8e0f0e3623462398dfc8e3702146f1803d0cda016c228865f04b609746d18dc91b06341c38d8e350fd638e405e883f23363cc466c807b11370adc4c347eb8c7e3f0238dc0851bc640e433182b900fe08bc9278d2d068e01a40938193243511d68cd8688810b016c09b847f1c1d016e02d80171136378c5ce88d11af6021466c807d00e211d2042c8d11af62e7444d8de300b6005c0428d2d00e6020423acc711bfa1174711922d08ea48cc319871a8c071e4c19f4085924a23440b2805b01ba021c042889b1bc604dc70787eb0cbe196c39086028fd723443f58d7a91a32e7444d8de300b6005c09b8e0f010601d46fe8c7108ba388c24086330cba2b341db83a51b460a641268f611aad226e0d68b7700b6005c013889b18e2118c22b8e231bfa23446bd847500b6009c00b88d11af6196c09b8e0f0fd6251e31a8f1a9137016c03b8ba91bf9016e02d8e231136378c5ce8463124b02846384901836206b407c82b71af6092411e8c710096355a44dc05b1c4606c40d78cdf1aae106444d8033041208f46bd489b836206bc66f8d5700b6388c026825518e118c631e8a88886f0edc1d281ab0362034c06b80510529016e02d8437242631c221bc05b086e35ec120823b1b46355c0288283228910de09b8e0f00b612046f183b7074a0eb42c883b30b3e19748ba843708364544468872100a2013c3408d571a0e18c471c83430a8e0c9c2958bd70122297221bc1371c1e016c2408de3035a10dc6fe468988ae470202dc6891bfa04dc707841b0142196c8b480070e4206bc1d281ab076606c430186810c1218c431a803300b61e4c2b8833d02bd1a260d68b77000e10ec44d8d7b014231c40d781b108ae1a246f1489b8b4616643b5922909d51a2666f84758476355a21bc45716ed04de2d1859909da11d42718689026e32bc029843708e201dc04c443798e210dc23a889a91a306bc0d88209010600ca44dc5990b4613b4271443788ea10dc6ab84ed0b461664126823b1b4635ec041856e8d1313b42c885a3097e11d421b8d57026e32bc1db83a50b321a248e68295002e011c638823b1af615be81c84e688eb10dc6ab8137195e13b42d18591036206b44688da308ea01f444d80f9097e0adc8e68d7b008e15ba23ac8d11b4610dc6ab84ed11da01c4638807b08e923b62d18599036206b407c82bf09c1226e09b8caf00a613b44688da30d1210dc6ab81b1035a01f407c889b056e0bdc6bd8603047a388a468c437026e32bc27683b7074a0b44467c2950d13168c0d585910362035c0688053097d10de09b8caf09da168c0d785910362014421b8cdf097e473221bc68909da168c2cc84e3026e32bc02881ab036210dc6d1828301a110de0388c71086e09046bd489981ba138a344c07718e210dc6bd8137195e13b434482830fd709046d1471b874a0ecc3c9833f044510de27685a30b32463c21b468980a2168c0d58591036203644b384be886f04dc6578051040e13b42d181af0b3206c4019841b09c604dc65781b100a213b42d181af040e00cc20d859902e6138209bc4ed016210dc66c81370fd61c6c6bd41378d1204dc63884ed0b46164405884c508a211841168de28fd704dc6388063044a1a2401b8113086e3364122865f1b920ce468387eb00fa01e46fe8d2d032602543f4919b10f21df471e47eb8d120ce46838635026e31c401b8113035e06c466f8de3093a06d40ce80950fd645043f980bd018638e4134910c8d1304dc6388d570d121ed612a8e228e3701ec00384ef856e01ec81c84ee8d1310dc66c80b10d1235ec3b5807b00291a266ab81370adf08ec6384475847635ea09bc43719b213b42d180b10b3201c42b78007057e0adc6bd84e1083604dc6ab823d174904de0d781b1026d10de21b84ed0b461a24638859901ba11ec271443789da168c2c880b1098a1a24638859901ba138c23a8de3093a01dc003841b09ce1c6c6bd81af074a0ecc2cf81b10f6a00cc024804b1a0e355c11e8e23086e18c471c83430a8e0c9c2958bd88f6b18244dc843708be388a23ac077009a11d4238860908691c6e3448c7101ba13b42d180b10b3201d4003920d09cd1a2606e84ed0b4602c42cc86890e36462400a471b8d12037427685a30b321c6c273473180fe0d848af471b81ba13b42d185990572141427146899af6091432f87931b91197e6bd82491c45) (ReplayFast.packedGroup 6 0x42723e0c7c10f5125ee18783bc829325ec1a1405f883a017a009c0130291272e0298438937300a40c5432b86560ef24dbc5d707da45823fdc5b90ff526261e880cf0531261e1f383bc92fb014479948d1879e23422cdc59b097d25ee1d8829a8ecf1d7c3b3861c92eb1ae435e861c89cb0c2c27246bf879e0702287c50f0e59085e1e682f7042e098c14a46bb8d761afc30e481587b22052072c4f901c9202e229880a92cf12343ab494983564422357c0190d5d1e961ec87a48fdb124c3f6493d8b7a449a383c6450e0d18be0f0862e8d130194344492583fe44122fbc5f7182d0d76097835c8f470f5c3d147f18b8e1fc23aec5d30eb91c6e2d9871a920318fc88640bd808602f2468c5b91f7109e602b8278918702047e2487980da21e245ec3e1040120f60d5883c913717543f7485580b2259a424c08311851fee0e081c3014e053a3d1c5c10f451fce2e483e90f611fc6249850909cd1fbe1f580f703ad1fb68fc84c08fd31d941b847e58bae0fb43d847a98d82036a3b4d11716ed1d8616582cd014e40923aec6c90ec21eb238dc4930a1213122a1c0570a8640da25cc6c70c3912b62858426872f0fb48f74359895a12e42d2435786b20e5c1ab46b58d0a1ad2383c62111791a7673182371cc103a60d781b101d118be0ec81e5144917de22e84631bad15be8a080948acb02045d5446f89661a92235c079031d110e2288680885b1a8c06942e78e2a1a92109c02723890736205878f080905c60b88a01027e28620b8c145028227e2093c715039903a6103805100650256312919c810b11ac259822c8077001c01d8213010a11bc074828f002a020c109808501d20a3c00a846f00f60252074c0e91b3a09546a040e984b62ae204ac0850b46166404a84ea810b084c04282e718b231b41478b96812b1a1c10983b30b3e11bc331842d154e03a412d824d1bf233546948d5308260194082863b051e00546558027002e00dc05291bd04460884199833504d2340c39d8193024e493c14f80e70ff6482c3f9875d109e1fb421585f70d12025424c8ddf08a208b2074c213085a03a468c8d951b3a24f412a86491a82470431d828f10aa00540b88c970fde005c01b80950fca064c677442d885a097412d8d8c885b2f3c6ce4213810a168c2cc862f08860a3c00a82e7042619642b2842d010601ec2b786870e020734352850709c515be221828f002a02141738565085a01ec04187f08acb1df410944ef871a0622109c21308860a3c04282e70cba1e4c216c4ef085a358a277c241048a3632109c443051e005400b8f610c5e088c0138793040e18bc1d283b30b3e1e1c39d833f0c3a1a740e6857b04250a3e028828e888702142218c5918a202141258da88887110c3b48d40888709441268848843f44dc6b189891a81016e02c805a807700ec0034089916a1d1201dc085074a0ecc044803b088618ec02d828500aa087c19f8787021613bc2b2410b821631b462a824718b915962d180890886016c00b85990add110e01d8089010a168c2cc80bf09de159462e88d1088631b22b2c089010a00ec05f84ef0b4616642b28443124915960448085007602fc27785a30b321fa4221c71708f2138a05fc0bf18a2315411c8c5c80770224042803b0f26159201dc5a30b2206c40d6805b050a014400b805909821aac383803b05f203e422145658b46166423a84ef0ade16642d1918908e9120e02b848288eb226c3d48c6c85631594530410b929211d205fc0bf04a2091469e40bf9ace08ec6a24089835a0224244810b056202fc00b807b00fe1c6c02d890112ea095465e894f1a2925d648081ad19aa34a44a7c197039227ea05fc2b1017e0222492cdc504aa35123f4c25d0fd12406081810f19090ac6085808908fe122438e889b00b60a1402a83071202005c15849018912226c31d821f074a0eb41d9833f0f06102244dc89b1aee08ec6a9489b8492095469e44759b8a09246b342b1850a0c1c31d821f00b6014402a85a3035e06b41c5818523161aac8a384748217022423f84890e3a02140d781ab0b22167c0d68c6d18c2042c62a8247047a3174628863b00b60a146c1910d00a2005c10f83071892151c63c8c41071606d42958185231a2a8a085c089010a06bc0d581ad017e005c03d807f0e3631146268c41039203f450981b50216312205fc4730b46166444d903909d5022604283ad07662404158808918da249405f8c5d048e3154334927f12fa230a492c085002e020c02d87a998aa08f462840bf835a2ddc158808518da19cc38e83b7075a134c26a8c45017e3154167823d06020a1462840bf835606b44498c4d03922c2c51c408992020ac438e80bf12ea022205fc3ad07660de412e82451aee19a493f8083153625dc2274089835a2ddc04980910e3a02243398a0c811306b45bb809301220224158871d076e0eb46e28ddf017e35dc11d8d53050a0c043d484d5059d02fe44985050cd249fc0418d29053e0adc227834719aa15240e480be920306b45bb871d010a24944a7897b12ea240460e82550f2626066fc84571bbd25ee0d68b77124a1c740428c5d0f2610944bac4b30c7210c42bc851a929f1c74042863b00b60a1402c821f060e253c6d48424929f0e4460e49258e3a02142d183a50b320eb41bc89250c76016c142805906020c1c204878d0d4e))) (q (q (ReplayFast.packedGroup 6 0x2c3e74d8249200d24964928b0f047209446084b0fa0e208ec7694925a062403c1228ea2876317644928163143a07c45024149879a014c02b814887470ec41d18342960b2c14833906904ba3aaa582cb051d8a091c75e4b05849209148464afb889e183429349b9960a432c0fb81eb142523664dc88d8948b44bc52283bc91b323645c882e5149d26e617689b895af1a8c2858b0e947f079448e435387aa0d4a2d4c5ab0b5230aa51ec5d9156228f40f281fd146128f64fd81eb140926e616b82e31479261601089b891b30b641698a3e90670e7c3d847e3870e2bea055c0ab05651d2e1398a8e863747dc7b181bc84e709cc18d44b98b72070a235c4930a0e12fa18bccaf10661872187c8d908d50b0e5c1898484e709cc1f6906115421e645a985d7062e0acc25c89e703a62eac0d58cdf168604bc09487e3079e0b0c1de81bd061e09fc3a583428fc72b5c1c98ebd1f16067457e4317862e1f8a66fc3ed15420d96830818a862f09cc5a983cb182e0e44055c7e50796305c1f685d703a60d945d588d301b606ac3cc8317077a02ac91381bd20c2458a66ecf431cae04547614c3d987a045c08e8e528fc709cc3f18304987b3d1c0878ed09687325c5a14c018096025a46cc029004603e2419c213005a03e239cc20d005e00940c38376862f04bc39c831684e709cc61e43c3878616bc46c4273a3b230ec1398f8719ba2f2c170831b1f0e2f2c359837907c20e3c600814719be20cc57e4cdf98020c241c88be490670f645b78c370ba2074c88b816501ba0d4441982aa99bb09cc1e4840907c20c6a66cd11b055509ce139831b95fa07845c4427399b22d4a0dbc1a7063609cc0db4a4387a2290a66cc2b322920c0266ac3e115d1333e11e8efa91370f5c44d4ccb8792400241bc13d106d20261ee8808998f014c84e41338a4604cc1da85a4998719948cf42b387960aca4c4c6a3131132fe2459274997b00640148160986330c45d7868f18751a5e2ea81ab225e16ec41e849322561a5a213c4d9084d32de31d86a4995f00ac01280f886ab0df41aa4cab86260dba653c47701311496292873a96df0f5c44d875502d62dba651c3eb01ee442a64fc0290036034a5a4c02901a5226e2e0889a88831104445483782822d22414c4d9039d20261c78406828705ac0a147e381b60afc46947c78cb6187218ec5d5073e445a139c321063a2024139431b87820c6a1cdc7c50f610b0e0d6879907da175c46980db20c2074c5d5818b025e0ef4055c2c301550c6e4088813106e20a41cd831b04e5050e1eb875516de1e8a09cc13902861f8a157c7c70f510aae157839905551cae362872a92cb01644b24c9b87be0bd42034c978036008c04b474780a23da23a1c051009e0cea2f7c7470bde1d0a58dcc8d16360352649c01702b931b68c08c6c99230cfc02a833c991b008400b80d497e700b400f80d08eaf011c3ab4ae198da012c19d4ad795ae2fcc1c18ae09913320c3738c72970705ac0b38b82990b082c10482ca98f3173c8b04c75a11e405c1388f3e98db0cec636822092f718ec353489b8eaa1e9a164c17f02f600ca0b6c0f7113605b403f82c88d971e6c4bd416d8d960b32055c0ab02d9290629185a48d2f175489486968d5f23441e781ab0b7620f43578a410d7d31c629384dc8b0717043aa87a30a3a05ac2c14c6d867618fc19f4c6987ce0dba34cc5d50d3131961e78153068201440de4c618102062a4c3c30b130d05460a8833e82970f8c0a54c598f8a2a8262ac05323d50ab61ec86b3055931461f091168b6f16dc25f4c4d84a641a2608cead1d2e094c75a414b8f8e052a252c4f705c20f6435984a489730bb41788c10861f0eac105830f0971307660e901f204e3b1260ecc1d049209548024c49912a2232365c6cb246a0b225dec2ed05b22ef2622cecb20da08ec8144c1d9d3208f47554c1787c210225f0c6630d9d2f5e12b825b048241c25eacab323751cae285872a979f1d540b58e929773163c35f4bb788aa3bba5dac30b06d92eb62ea8baa885b10b41494bab83a601e488b4ba9879a054c06481bc974f025c442804903792e9655981ce973b2e5c62f825918dd2e5e62d8d8f04ba367a5c9cd8f1aca091462d4447888e173427047b39baa38cc1298d608ebb3754719825d190512e62e9875d09721eca5abd0751d76094480a4b5586161d941b74b4380e6062a1abc83106ad2cee03f90389637006c0c540e58c5a01140724aa18eca1f92360c5c10f491a861f58aa0842f1a8410b450f8d82143a589c87f23f50cde03f8336961f033c2dd8426961705ac3aa8356861b0c340c54ad796160dfc56b430d861a04a419d4b0b8702300257bc30d0679051e0a38c008d330ea418686979566445a2f6c6990bda1a5a349c4e90d252a8e1d5829a82971b045514147844e2f2a002c14b000a051a571c20d14891b0e36180da8b2b16242ca4acd80e2026a521c0cf14852ae617e872a956703cc8f34aa38ba61eca077c0f501dd260e0d7830d154103c6078898295131ccc1584a8180fe45d2530d13d0d2929260a681530065261657b816f1565260e07580328e93074c895818a85630ac405e45939306261430e430f861e1d242c94a45861a00ca521c5bb038929060a68032942b070450a81c2945b01447b04a2180a247aa50ac04f01a9274e0e181c1009e) (ReplayFast.packedGroup 6 0x318c10386411396315c228835f0a52259418c806118de027c44b88b5048e1d1462f833518f5075e103800d18c619044e58c571b32198463b85970836163c3ce85a10776330c63f806118de0814228835f0a5236643218965063214f463d87330e8a22bc43f8685027331cc121805b18b5027e6cc866118ee08b424c885504d219040308c6f07720e9c042808b053231cc6de925e801b081c3cd879d0836027c30e86610c86165c2c785a10776330c4e5800d08be118c312841108a22d4c6358c5718fe31dc26a8c47054e04e41028dbd0e3a31cc34286b7113e49243998c7b048e1e2c62f41c598ae04e61218c5a813f003422f846308a201745a98c6a80cf370c1238d7480bb18fc31d862508220ebc1da84d500ce0174040808300ee313c62b8c7318f6311c32584d318ee1a14153809f18fe1dfc1b68664813f0814399834f0bfe150411440678c02135431f863b0c4a104421085a1074e163c2ce844f09a6027c025805500a2086c6398c7b188e31dc6258547038a310c2638d310abe1914342852b094202946278c7f167e2f644e280670e6604e42ff409f8c02134c26a863b084216842cb83af0b1e2d4c6398c4718ee34c43698c4f03ae027c62184c7094203f4118409f8c0213542278b53188e34c462783af0b2e075c26983a7013e142c28881c9059e035c37c82831ad61c9e3c88404859f1804227855f1a6218ec1d3858f038231fc6278061075e0ed41678c5f06e22aba167c333043a0a0c3c88726813f313c2b981c9170e28e2006c06108a200345a98c6e80c3081c31a87c6801b118420884511c1a37bc3c58e2b0c56018c0068d2b0efe38bc93f8d79069e0ee42cb83af09a6135471482cf19ae075c04f400d8efe0ebc1da834706ee212426a84d30a92335c0818e29040e272c31d8e250d0a1dfc717864d19ae141414f8d2b0f1638ac399800d0ffa21ca006ce2f1c52193466b8505053e34ac030800d01ce33cc3ff40638efe38bc3c58e2b0e6618ac208808115361584449915d0c8613546bc8e2919ae081403182a71be60d1c114881b103a492490586851c4a0a3c65680fb116137ce2cb83af222e06226f7c4511b8e37ac54d86691b6137ae6e383af076a25dc6d8c2451af119963cd87990cca36c24bbd27f12ee21226bbce2b1bc238bc68287331aed1bce01e86f293971e743cd841b1395379e02080948ac7158c6f3406d80da24d2694c35f0a7e34a26f3c79b0f32199c1b5876c9bc701547e34ddf88aa02f2237c79d0da21bdc3758c6b08de31ca6edc4631bb936e602c83b9074e36e26ebc6210c4638ec70c80851c0936e67b68b1705311f1e3ce879b08361f1a645c0510506427238ec71d1b7100e601b803919153726694835e918b00dc31088c49b8b12848ce4dc19aea35b46b880851af936e63ce8db89b7b1e7436886d318e636e6142897a9b6b134c63b4db18abe1db26d6c45d08c637626d4cdf508ae320a6d1cc7f1c0e115c6f84d9d98ae35c422b8d6c9373190413c46f993721be26ccc79d0f36081c20c86410c3936566fd8de108ae31ba6c8c6250c4637b2587c075161d36362f1855a9b132a4c3478a829b070f2c0de4d7b88a6126c31491c1000246726bbc325056135ce19991f69adf16cc9004d6b87920bec2054d6783a62dda1cdc3e30735358e2e583e103a52276249889c9abf122c9094d5780a20a0c110860115011d1e19a87469aa70ecc1d6836c96af2d5c12282391d51352e11c906c945b0a0c42a4891850628b243ec4a10082224443e4d4984723aca5cac4a104e22e52575caeb0126023453d4aeb941a024457544b9879612e25f1c40920020f8c3b647e38fc62f8a6a2cd451d4a3b5411c8eb69a8b3514128824520213516819823b20e534f656684ea9927008c6494c1787ba0e3c20241438612050a5aac38d16a914961e58c16862b0c542924bb9876e00ec34683a505310aa61ea82a88ec332143b047af88a61eba29ac0790a690cae0d5833317720caa571c3cf14922b8c1a14d318ac2347251fc33d0a8a0cea0f5c1eb147d34b61cf83708b6f14fc2db4d298a7a0cfa691c5970b42139a68ec081089d3466010801701a1272e334861c897b12f44e54d1584aa08ec83e4149829210ca687c601089d342e8a482fc9a0f0ea41cf833c9a0700a400d80d499ff04b40ae4b9d840e33fa5cbcc1d0656367c62d87438492359210acb9d172d05662cb85a109c105463a191ea81e70f34079833d068208340ac869881e70f3407980ed040e08545598ae302a118be2ec862e930f06b44c34bd786be0a0c2614b9d973a095c12d8dc6960b2f5c5824cff84160a5267dc05301a533de31d86ac99e721dc3ad4cef8d1a00ea675c22d08621f6431e834099cf339c2194c098c6649ba4fdcb39181202dc53b414980b20522317cb090c5e176458489fb03e2284a317c62f03be27e208cce531d7a04647684ce7879e054c02981bc99bb33747a18117024239425ebcbd719ce090c12c8eac99cf2f5c75a823f1da5184e3028612995f0f3c571833f067a081c5244c658b7612fa608c78318c9208e31d88229253180449440198032005c07c4b918ba626dc1f6844503a518e631c8430939718e44e54b83886e00525a9c077161f012c04d432f80962b32195c32f065524964928b43161e08f412a8c109687249412e82471821)) (q (ReplayFast.packedGroup 6 0x1ffe38e825d1b951fae00f8223063208840068de11c561ccc1588d050666083c63787eb1c4a1ff638e82148fd700c400f800d074e163c04387eb137a15ec10a815d0506070a3f5c6d91b3e0a0c656810f12111c863288751039a104c00682070c3e181c31d863f0e421fdc36986850daa38ac71987330f22371c6bb80551e6e31bc0d187eb0ffa21323f5c65119661faa3fec92d24911fde0e68e250dbe1b6c6d38e410f22372c12e8f371b791c860e6863f0c76181c30f8651001a0e9c2c782070e4238946f28e3b0cea222c44491412336377c43c8f311a1234bc66d8055025201e401980a719620104826852903864602390c00d0e4215d461247218d0a18fc303861f0ca21d440e68413001a081c3908e2b0e661d4c3d08e330f22371c6bb80550fd621344f492488fd71d441d783b510f23cc46958cd700f204a48f2818b01e245d41b747538f3230fa390c6850ca2104c3cc86751112466c3f088791e62002443f87331a6a338403c87210ea6309c35a848b053e31ec8ba872784923612390cc1f0852122c63d40098ca219d4444919b001224d22bfc17923390f96369868511b627c44ef875316250cbe3d086d513e1073624481cd0c6a10ec00685a10b2e0fe419783e50e4213ac3cc857f01ee2dda37cc7a100d115fe575857f0d6619c22bfca51011a2afa1f2c63507f200341dc83af07ca1dec46382cb0afe2f1a35bcb930f1e36da2bfc7990afe19c653f808d15dd15fe04386b314f60b645c98db30f1e1e842bf43e58cee0f922bfcd8b048236da1f2c635001a1e743cd820713821872197c1cd0c6a0fe46f4803d00ca00341038b77065e36ac38e8721128e38dc321862922924704180884d050645046e28cb4865f1e743cd811b11ea090430e865d1b0107360e68635087616842cb848d07f20cbc27541cd839a1dec63f41cd8c6a00343c687991906122461483f901871e8463b4039817a14ac423400d88a200341f280390c6a030c116877b1b46073431383f90f1a15fc6d486b718ee0b9c3388c7285cf1e7417346718f4219c235bc3e508a2030c11681cd00720034313878d1b5215fc31a83f90ef6368c3ce84571bd21e8435b86a51bca19c636a86708d6f1b44338c7990cee30fa313c62708b6115c6ee462798d6114c631457f87ca1144061822d039a00e431a878d1b521e4c103879b0f3a18741d383af128e101c3138c5b18be0fcc4da41cd87ca1144061822d001a00e431a877b1b461e743cd8799040e319c6ec84611bee0fe43c68e031c121e840e6865d13ee18720e6c3e508a2030c116800d0072319c6ce8793048a36fa061c039039a2594228835f2466030a0e6c0390c6a0f940068451074e0ebc079877b1b46180c1fc857f18ce380c6cb811b039a1e6433886838f1a3822338c7a107ee29da2bfc451007203cc30183e5001a19c428b88c70f263674313857e8ce300e43c683af074e180c20585fc8c4f115c6c982571b750fe632b83f88c0703cc2d0858f0e3a2244263457f98b608fc62f40f38b42163c260828f097d030e1d383b50e9a180a01cc0f307ca00342288d9518de37ec42a8965045a0d7c22d8269063212642948e0d1eda14fc6568d050072001608781b5033a030c00288050fed03ce00683e5059e1144116835f0af203ca167cdad18ce115463140f3801a0f9416785a1074e0ebc2c785fd0afe444431780f30812102c1428283098e0e444b240f38b2e0ebc88b84510c4e19c420c896506be0e443a680f28ce316841d383af0b1e131c3c8866f8e3a1012313c3a7075e0a0c393457f8bfa00341f282cf0b42165c1d7858f10aa15fc31384c71442445c317cb090c5e1a0c50546278f3a0e9c1d7871d12f61c64205457f87ca003442a85fd08a20e9c2cb83af0b1e167410381c1038620f4063831b0666055c110814d081215fc30380330eee15ac03f8d9d0bff09241238c5e8bfb0e9c2cb83af0b1e081c2a081c12222070c41e80c7063608840a6860700662eac2fdca3d1562282c53881e3146d15060b183b1141629c40f78a24859f46ac635845d1bed027e04f8de08463004c116409f9ada090c6c9400f87720e9c10e82230c760a62006c451001a2d4c04f400d801a018422882311bc208b41af808b00b6004c712800f0c4e14f4715408b80c2081c3208085939600de6bc82411b3d004e2d0858f00b628b4262400f846201840068de10c8211440458cad006e36643308e29010a38943428855040e272c6bc82050b2e106c2c7879d0b420eec6618e2f06be14a411684990c86259418c8269137214f46828e2b0e661d1445788b9001e21fc403808f0025003e45788b310fe1fd400780c08463003422884650ce219cc12d866f04ba09240448ddd1b2636ec6b6871d0efe1e2c282927f109237946f88ded053e0ae41a385490e6637a43ad8685119222fa044c41b08761e742d083bb0b2e163c103805910aa19044b28d99045a0d7c13489cb19860c6433084990a5237046b48d871b021fac92f8d85112e1ccc044421b8dce1e4472341d78d0a1b4c34a41399bca1c746c9409f801a01842288c6f18c625941af809f0c461d3463d409f801a318c6cc866118ee081c32089cb18ae11441af8529045a12644b2831910aa09a40308c6f03ae17ec2fe809f18d61b7429e8c7b0e8a22cc44a86950271027e0eb85fd001a) (q (ReplayFast.packedGroup 6 0x1b44328852b0cea22248cd868918951bbe2ff86250da215fc021878b0ca200342c7859d08821c842a387eb18f6312c0bc80bc888300343008aa708821c9c63d44418c4a1ccc22086748bff07342bf80430f1638ac637862b0e6617fc42288b50dde1cfa3f5cae7011a29e2377c5290a56378c68245ff8c56003405e923d1a0a14a46f1457f801a0cb62cb83af1acd041691188788187030c00481050da2073419687230e2215fc714432d801a165c1d7832d042915fe0e68e331b8e19443d085ff008631bc10a82450afe35e22ffcdc70ea210ec2cb83af0f320ed42ce8d2b0ad60dc42a5834d17fd15fe0e6871d1c4a18a401e800d0d12213442791411142467435a84a1053e355c65640c3820a00243688651039a003431280c30afe19d444588892282466c3f088791a3e010c62f8215007a092438e8711012a35a46e58dcf09421ad464e829f1aad15fe3688651039a00342d083a7075e163c3cc824704ba096433a888923361f8443c8331042a313c62b832f0e3a1c8c3888c8318ee1ad414f8d57098e070c621840907ea27ea061c57f04ba0cc410a87230e22030c641457f8c4a1b44328800d0afe37543d086751b9e2224388919b042a21e40218d1e8aff1c8c6c782150486122c5878d68866300342cb83af065b122c1984105839a37846dd825d048e318c6b6803589162c3a004c0350f2204142bf803500120e9c1d787990dde17fc2f387d3080a19bc1964139827235a2377c00d0b2e0ebc198c0431acd04162bf803500121d440e6843b001a165c1d783b50b3a38a43c88dc7020a010c695856b06e20cc22bfc0350012073424587910afe38a4082cc6f1b8e04146d8457f806a1e442458009039a15fc08285ff98ee17c612e8dce8aff00d43c8848b065b17fc62b825d1ad104e61248c5e820b19bc10a4035801207343cc8035027238a40828d9f0cde0cb42458c6f0afe17c461f857d0aea30ec61c87bd0eaa30541c78c028be335e41228dc68aff122c63787990afe2c040468a968aff1ee42be874a865b00341d38799065a30a43dd87b9180a308c2b9900118421d545fc432d801a3092082c1cd1bc20cb4712800d0dde15fc6bc817319ae30942458c6f020a2a4a2bfc1cd0dde00341208c6f09163092196c00d0f3a0a3c31d871d0d4a25ec6568d9f093209a4020857f233a210c19687f51af210ac0b98cd68aff00343158e2b0f16371c2f88d2b00860852196c71d1b3e003441f919b10f20904695804318dd04e601a80090ca200343ce81391bd218941968e37051e18ec38e86a5196a36ac24c80410dea15fa196c6250ca2003437386751112466c43c8d3300861a2463b41398ca2003426c87fd109a214c8a0888f0fee04e437a86750c420cb209cc4d90ffa214c4478651001a04e43f5867504921b9c79b832e8fef00343ce828f0c761c7435287f709321bd464c8de71b251ff60068879126a01940358c47008632ea196ccdb1bca01ac312832c8fef00343ce863b0d4a141c61247eb801a1e7409c87eb1b2633140358935109a214c8a0888f0cea1b9c6d3828f0c761a9464c84991bcd1fae006871d0cde33046be806b0dce0cb2337c79d0f320ae45f0432f98e61c7462d41398c4a188409c40438096122c8cb4035801219440e6800d1c66391c6fa86250086390401a8db70dd619d4444919b09b224d40358ce2806b010c720879d0f3200d430086cf0572362c1248f37190500d6006803512fa32e42508095107e466c43c8d39065e19bc59d8d8a8cdf09241f2cf2719050cbe3ce879b003e012c8de8c830492362a01ac035008208841418cb880871894006879d051e18ec38e86a512f632e46db849904d201048ce88430fea10ac26c8ce280130f9400480430dbe1b4c36d8db70e3a3902021c1cd065e18041f280090ca21d440068799008636443ca867511164504390866f1c9637d46ef8d128e4301545fb404388760734197860107ca00243a886b10cd61944006879d05fe1e2c3908df51a2618940218675111622248a0919b233a21e424c8d390d4a01fc72084a11972357c3ae47218f3219be3d08c3e80130f9400687990bce1e0c3e987910cde1c8461286511b2219d4444841309161d4c34287eb04ba00246e847eb8d0a19446c886751112104c63d80098e66002443f47539b96097463947218da61fda1f2c7510d62073421d832f0cd6180400683e50f061e446e38d7700aa0884390828f0e3a32b46cf80ff19ae01ec10782148e431e443cc85e70fa60e9c1d784051c4a1e446e38de10b42163c79b828318de32b426381a3021e1284504466f874e0ebc33743e5801a1e6471987a107ca3894147871d195a367c3718c27091631bc0888a9487cb1e8436a8752865f0734006879d0f361e6410387210c3a084c3f5878b07ca1e0c71987a1065e270c712848b0ff90f963288413001a1e643ff862107c91ffe3c581cd100a08543ff881a900b007c10747eb840e1e6c3ce861d003e088c1098651039a104c00687990fd636441f28805100e083c40dc7fd18e5201e3cc800d082619446c883e506320ccc40389bd13e2122c3d087911905201e006881a900b1e6400684130ca236441f28319100a0ccc403881b8fee1b7c38e8cf11b262a246d748078f3227c412487a10f220e3491a8d8a87cb1b4c1f28575137920160e68087042a) (ReplayFast.packedGroup 6 0x38640798635020200e470a879d0d4a1c4c71086891b361a3401a800d07720ebc2c787990b3a35d416582a3047e370c19c8d010a8e14ac5e48bc313261e8409c4101801210ec0ac8003001218d421d800d0f3a0ee43cd83a7075e081c32b861d003e3d84080870d0e12366c14c8e2104260b4e6e1840707e619fc4d54213800600d4004858f0b3a0ce43a38d010a8e386429589da82031e743cd8657042616842cb87990d9e138c0b982bf1aea366c120809718d5000e01a800901e610ec006879d0b421e6c2cb8799040e1bd400186350cae084c30e801f1ec200e408086cf09c605cc15f80f705a6369c6be8241012e31ca169c49b139a23e44b586ed0de213ec0f38db713921f3c4d6410187720e9c38682990202126c3ae41018e1a369c32881731afa09044428c7280731e743454003806a000c24d849d007238941478cac8073040437a80350006126c24e82d30da20024079800d0d123894658897d191618fc66d80390ac50b4e00480f3087616842cb86ef1c4a32c42f5881c80071bd401a800901e6000c37782d31c4a0cac6cf86f118650cae3778e250c5200343378d790ca2322c3fe8cac85a7000c00480f3087600341698c190922012c44186b485a71bd400181010cde002407986ef087616842cb86e91afa092463985ff09c50406004881b0de9000e37a800901e60404001828f0d1232b4403880b190d000e36886f5006a0034195870f108238946cf800319ae05cc6bc82410bfe31ba001c62900d6043428087af10c6218400184e92282466c3fc8d7b01ce17cc169869490831bd4195870f103b002440dc43b0b42165c271880b82e6202c6b2825b0bfe315a405c249048617fc62d47ff9932090c64a432b82021bd400480f3087616842cb872f08821ffc403832b1916325412485ff18850cae1dc83af1982321c1238283199247dc19580d6900f10ec2d0859711311ffe21d85a10b2e32b42f5c0510506427427141018da21bd401a8009087600342d08597020211042f58e251af218a43fed243008517ae01a800d0bd5040601a86d102021bd400480f3001a18ec34485eb1b3e1ff466b81731af11ff601a800901e6163c2ce8241047e31bc6e3840f0e4238ac2a38d050fef14ac61545eb8c9218942f5410180d6040440547eb8b42165c220475d8cfe26ea377c79d196d18ae18c8a88806b0024079843b0f3a18ac6f086350dde00d46f246ef8c5637840048ddd08761e742d085970f321bbc36886d70de237a46c987278cae1b3c15f84e28ddf1bbc37ac43b00120562377c6b50d1a18ac6f0863500123774079879d07721e6c1d382070cae187400f82210dde328414c849f0e1a2732377c62b1bc218d43cd879d0cae05cc6b6821312fa364c1208c0118c51ad60048651887616848ef462b80123774079800d0c9218ac666856310a6223c3288d930d1249e46f246898f3a18ec14286ac8ca3003412c825b0dee36ec631840f1b2219d2315c009087617fc63182491ada05cc0ac45ff8096220a2b1c06b126911060b984e2839b195c0ac418da37a056209cc79d0f36081c31a861d0cb219e4352806880db0a0c0c640438082371201ac6a50e020562004c0090086122c01a85ff0c46192439e8441039a00343ca875d042a1c743a986e70cea22248cd813918be091c62b856300da313a09cc5ff001a019449a40098bfe11040048138808717fc2208009008604e63bb8dd304ba0cc463f4043806a17fc39e84410012073409c8795001a165c1d7825d048e359c2b1804318ad04e61d7800d0b2e374c6b38563008604e22ffc441001207346e38e2f066231bc2ff85631b6117fe1988c6f0eee38cc6e3800d0f360e9c3cc8d2b03360cb42ba857d16022bf412287bd1af22b943338be28aff1c4433740358012073401a8e2b0ee638ba01ac441006a1104004857f0ee6374a2bfc25d06621dcc63f40359ba209741238c7b006a3612220c0090f1611043bf8e4888831e2c00481cd001a1dfc7178df10c9236441988c7f0f2239342bf8675111645046ef923d1a2214a46f184408aff1b9c37a80690e3a36ca220c33118fe165c1d78d370afe074c0cb857d15fa10a655b81e9141d0b0e37387911c99030e3738674807336443249222801310a406180090da219440e6800d0f16122c344803918de31ec3128675111622248a0919b1bbe21e46258c4f0e42378c29484408073002406184290d12146432881cd001a00e439083331ec6187c31d82c30fd6222c4449141233648f443c85291bc634bc4628c8f0506096c68d42c386663d8c3c586510ea210ec0068597075e167471587330bfe15ac69588790a96214443b87910eb6074c6b58a3d058500e600480c308521a243c581cd001a1ad47158d050c561ccc01c46b580ca1944006862510821faa344c48b0f161b4432881cd001a37846318d910cea22248cd87e110f234843c88df50492096c6b68d93154e0d8403f86630e3a457c6f48de5053e1e8435a45ff8af6378a214c0c300121b4432881cd001a1e2c2ff8de11bda364433a8733111622248e4919b10f234840218c6308524a540218c63001a0e9c2c787991bc633e40e0819d143e2bbc56e8755071e2b522ffc78b0ca200342bf80430bfe189437785291bc61c9c63d87eb1112466c34447eb8da21cfe00686748d13194434447278c4a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x31bc6318645017a316c0618c4300ba448a061c0090d6213b40798c8b1a4502f6004800f18c6126c36b86b10d1a13b407982d10e5230ca033c1170a0101768a0805c80c71c1c62481d680bb222c93c400f88f62d4a004c003001e01740048063020237ea031c63500c2319c24683f9020a380a004c05d001e0024001800d0f3a1e6c2c7859d040e018c6ec8dfb082218a431a806706721e2c67e85471c0a02f4295883f012a276c30e40958c86195c32c865d1c06381c6b886850e66081443f40678006019c33d80031b7e0024103879b0f3a18d430e80031bb2095c1228d971ae2180c3b5897d19a2329425080fb11f1019e6df8067128e095c6cb40679b7e19741228d7080c70174007806100c6371c12280671af1018e007806100ba3784030800d0b2e0ebc23980631acd019e3348473153637aa02ec05d001e019c00180950662319a04ac0ff1b69019e02e800f0006019c701825b0492365c2bf8d7080cf01740078009001a019c3c584d31c86086c31080950492360204ad27f068e0d8c72286470e6619d444488bb08e61d6c2a4884880cf017400784d30be10176007866d00ce08640618215001e0024033817901861b4c322821900ba038c8a0847304ba0024310800d0b2e0ebc6dd803d0086025464e849919161da2071c6450da61a1444f824904ba0b9c6b4405d8012188400680e318c60024310800d2282010c621805d12f9030e0bc82190c8a002436986850c42003412c888b111245043f080c30f160b9c1698c6318f6010c05e8c430562312a173d2670a090b4e3c591410012188400682491ada361402180bd192a33b4158c2831ae5030e62d80c30e85096600486210e7d05e610c864500121b4c3108003001a37646cb8c6704b205e40068043194a0a0c3a391f71c0a0ccc05e8cfc84b309746df421981fe122c082c04b0d6216842cb8d3c80cf003c03380ff020a096c6314105801e019c32280090da61884006887d020a096c621874718f605e400680bd18961c8402ec47300b90416168866d0429019e0018009001a18846ec887d194a090c12d8d7118ce01d46af4009800600340338dd91bfe18ec38e8d97020a37ec10c8c670096088c18c82b11c061b7c12c8dbf081e0ccc702800919f90ac610c8c67104609a41478ca5008204146fd871d1b2e003438286ef0932025442187f5085633440b9823f848635c210cc1051bf61c7409cc25b1b2d041638e8d970c760b9c38a810518ce09046b88507118d04166cb800d07720ebc025848d12ce0fe46b88e0305960a8c5e286e3047e38243c78dbe80cf081c03080671c4a18ec38e89cb1b3e35e4120810181fe31ba033c0670e3a03fc639800d0ea609246be84730cd22a9c196406787720ebc03381011aca092407f832e8203090c12d8c5701ff11dc5a940c387720ebc033d1510a09003e001820701e637dc0308e0d001e384431d8689139600d66cd82431ae9003e00782691bba000c6fb80611c1a18940068105006a370c0018df700c203fc7064035800637dc0308e0d006a386400782691bba189400680671aea49fc041834706c6387439986470186385481c8d9b0dd619d444488bb0eb615248ae847b04b631aa061c6250201019e0018df7006a38640078ddd00ce086406141059c2a040634286d30e0e1a4c44540c380c238341248f1f18d5019e0308e0d0c9608143128411083600343ce85a10f360eec2cb858f040e330c390861d1c3a34043308733017a444c70a4035800637dc0308e0d040e18fc4e5878b00cd003e0018df700c23834079800d001e32a40608e111bba128401a80c31b8503fe12c825d048e366c635920d1ae9030e60d825d08f631aa060c79d19ed00d66ee862500864504445877f0f22387471086470185003e0018df700c238346ee800d051e01448fb8e1104420c6431f8e19001e0ccc68082b100121ccc3738e1d0ef23882007c0031bee018470680f30271002631280bd056245042fa80e28007003421d800901e600d400180ff1c1a192431281011c32003c70880c1020a32a48fb8139066634046ef914111160b4c6cd86eb0ce90b4e21d85a10b2e17aa09ccdc304ba0964635806d1b35041600480f3006a000c07f8e0d0876040470c800f01823844312800d0b42165c0219141111604147b183331b86091c6ba870708823852082c4a11c32163c2ce8d010a8e1fda007c00d051e18ec3448d9b04b609641218c6b1b8635d4025855d0e42003c70e862b1a01030613480350012000c07f8e0d0c4a003470880c11c2a1a143698105195212845308042820b000c00480ff1c1a01441418d9b04b6090c63588211ae9030600180091c2200d407f8e0d0c4a192400680c119520a0c6cd825b04b2090c3758c6b1b8635d42ae86631c3a2a9c0828d268183000c0048e1104d200d407f8e0d0c4a10ec00685a10b2e01042508043108611043fa8d75049231ac2ff8cd3014a03f406041018c4a00342d085970c7e04e46cd868912fa384465484a10086210c44a82d304d2075c70a84411aea0924123810085a718fc11089010096370c109c25d18d504e612d8259020331ac2078dc281ff1e1c0048003001a03cc31a8101007238543448d9b051e32a407f8cd30f3a1a94389879b040e04e432e807b246a187400f8223071a38846cd83a7075e0b4a09cc0030012) (ReplayFast.packedGroup 6 0xc6cc864310aa09a4006832f1912188433a8c490bd900de0018965066a1dfc3c98005001e1e4423f805b06f200246cc8421006e19ac21d8dd7049235f46c08d8b0daa022201bc0030f26001402d805d00061e4c002800f0e221e4423f800d006e362c3738c24806f1e4c1248004801f000c0048d750462121c1248c6a800b000c4b28855145a19043908009063209a47068d05195a11fc198803f045a0d7c63784990a520012004c00324620024001800f007200dc02080610116016c7124041800636646ff8dfb00b619746cb82411ae100de01c8003001e002401b8dff00b604e201bc4ed000600dc10380030c82272c33680830073000c00780090c82081c6398c6700b60184042400f89da000c020843b09da1e7400184190f3619040c680031b321904025800f18b611bc3728c6f0cae31da007c04b00721bdc372800f0006010c6cc40398096000c6cc896500ca00e46cf40658cae36ac37086b68097000c6cc800d0096025403380651b3e35946a7884f10ca027c280406580063664025809500ca010e32b804280cb019c03280031b32190c00682411af236048e0884f10ca1f5404fc499090a08b204ac43b09da0734637408380722592033c009023e044c6d3828f1931012e336800312ca00e40e2400989da000c6cc86410b42165c103800900ce020c0258c6f18b60214270866301c5021662d8c6f1396038a025c4ed0096000c02c85a10b2e220c2714083800613b46cc806d80c20732033c00309da010600982670af608c201bc46d0461003e6d582411b01002627680030012003c009857b04cd003e0018d99001e198c004848512ca00e40018d99001e198c0048485006d00e604383b907760ebc10a825b172d003e001800908da13b40ac400980060d7c2bc8003074e0d7c29e8965076a168434684ed045a16dc19f83910bf9000e00484ed0006010428280830186081c00180411396187c01c8061001e002400680671bc2367c01e849b233a047c378840080cf081c00180411396187c93f803900c2003c0438009001a1ba403386f32282222c12d821506c636cc323867480cf003c12d8d928083003c0018061008200dc124825b1ac9010601c800300c2003c004800d008237846bc803d0c52126c8ce884310ca019c1228dc70f3213fc28085d90da21bb471984030fa5019e0018061001e002427680f3020e044c66b8c8b195901060078041049235b2020c0090072003c00686f32282222c124825d1ad249e4323877f1b0d00e60018061001e0104712803900bb09246be40398082000c02e8e37010640e401c405d80720104004800300ba35f428286b109da02f202ec041000601847128249001d0106020800300c2002427680f3040e0a3c31d86891396017424e87ff1959017610380030c76272c00484ed01e61a24030809e8083002427680f30082379434480388083000c030800f001213b407982070082389431d86890109010e1208d788083003c01e80090c4a461c8a0888b0006003c00484ed01e6003401c825d04921a246e58d7d0efe020c81c80691c6e191c36e8674807300e40018061001e081c6cf8da7049218ec4e58d648073000c030841b001e002427680f30f36081c12d82411c4a35e437780c10cd240ea001c00f001213b40798003007237ec0208dff0d1204e2020c0031bb200e46fd800909da003c00685a10b2e1bcc8a08249111635c422087071c0500e600780031bb200f400484ed01e600341038635007237fc314849b233a210c44a804104d2017470180430dda1a0a02ec6d724bd01060018dd9001200e46ff849b001e00f40068629233a20fc31a84110f3a1e6c1038f571ec2007c30e865d012a35c47028245066a36fa007c00909da03cc001800d040e003c31a80611bb2010401c8dff09360564021c79d0f36195c30e875d139900e600180611bb218d400484ed01e600343ce879b0f32081c14786ef007232943898e03093a38243ae861d0cb219e458a8e068083000c00780610082365c00484ed01e61b4437886ef1bfd0106007800300c2319c71f82691bb218d400484ed01e600343ce85a10b2e1e64103868912fa37fc65286290936010c421889500821b4436b87271c0501063ce879b24be380c32b870d139a1872007c009000600340078dd918ce37ec0208dff09361ba402e8ca52246210c432806680bb017400484ed01e601b202ec0031bf6365c11f800909da056400484ed0fd501060018dd90c4a002427680f3001a0a3c34486ef018232946cb86d104d2010424e9123108645043fa888b0856334411f81731c06191433a400f801213b40798207001e01740258c730c761a244e581c481c7090c62b404b809600342cb83af08f6465c6b3405d801e106c00484ed01e600343ce83b90f360ebc1038e251bc231bc147863b0d1232b44e5861d1b3e12746bc86611c520b2c151847b1781003e007805c818740e405ec2b71a45017602e841b001200343ce879b040e31bc63b8c630c421ba4330849b0c3a18fc63d80bd1886030c93c888b111a472443286910bf2038c62b824318b60a0c8fb83190e81038e041903902e6316c623810d0a01030e637864b0c8e315c63f80832072220410a40bd89361ba431091231086450444a888b0cea17cc325869518ae09bc041903918b50176004800d001e)) (q (ReplayFast.packedGroup 6 0xb402d86a4805b3c940d5841b004e007c20c802d01f20f7c7c3903f01aa00dc3c9820f0bbe144c894821b138103e61e581c10356002420d8027083a106401680350b8e13ac286912901f2270493a85250f26086a033c7cb0bd1002610989e70afa00243e585c71382084c4f380670b6a06ac89485e90012106c013801f08321c2c04c821a81b30f9c0e940678426279c03385b30012145c01b87032401019e0e2806701b22742033c0090426279c3e885e30bbe1c440339129075e0e9c20540d98012084c4f381c50fa2009c01680d91f0e35ac1f080f904b504361268237049e3ad206cc10d0012071430a8607004e007c20c802d01b21ab4133870d2072088448480b703ae056424d823083af007c30382210c2a1ab401680d90832075c7a942678012084c4f387d104ce1cba086c0090426279c0e28027003e14442be894304ce239404c84f30219099e386879320a9096e20d841d236d0966803901704823a6a12bd067047a4232118cf4b1e7208f479641d783ae08c411e903d093a3cd2118d0e1093a3d520ebd079093a3cf20acc01f0c0e0884008841902b209c44bf84a120ee08f486c41599e7608f47a841058afa279a072c8e503de237a061c7cd1ad50216814905f0486405202ec9f70f7a26d2004c05d018603940eb80090109039602e83ed0bae03940188027020903960ac80e500ba1eac11885e503ad08c63cc9129000e08c420e8419097e179c0eb415981ca185430386a68187095c06180e500ba185430386a717e61e6420e8419031a279c2e4825902b244a42638231000d05662f1815884b300c40138cdf1ac5095e3e2805c846327bc4c6868f13a1030e061805c842724240efc1fb1265039602e80e5018700240eb4085810a030c49d40e580ba03940e287c90ba60f8c3d883c90efe10220e6c5f7046107164aa817903e624220bcc8f303da247a072c9e7031a01764f781cd0c1e1854367805d083610740e281790b8e16cc01b84e30d1a0b1c15f803b2252077c0908003083610646cb8d431b2603946b241df800635d48a68d9a82f307140e6860f0c2a1b3c02e81df0d62279c4fb84fb0f7216fc0bc81e9083210742dd84c101623194346821304ae256445482eb104a229c1cc839504e9095e20e841918ca084c346895905d61bf20e2c6150c1e1b3c02e81cd03be23a412b81c513cd095e0ef88e9083600c4013801f0832171c2d980370afa15cc34688df11ea026447e818702d200ec89486271a49073602e81cd04ae009c00f857d013209644e0810d09e613e44e6425991ea240c47c84f10219095e3078607088615f44e0423f80060a5202ec60f0c2a1b3c26b81cd0a1a45242f1860f0c0e106c20c89c100ba44a402c8681043501760d5805c8463260421241cd93ce183c30a86cf2292073210dc2cf1b29086600183b9074e0bd414a4213883a10642dd80cf0981077e20d841d0baa03dc271404185ea01020bcc17911ca07a449d417983be05e2102c3cb0809075e4f3818d8062009c0e685d707da06343e28104839b071448981fb11d107160f481e511bd06364da81ff121105e60fa88e882b3174c20d8027083a00b48d384e0821b106c20c810d2152115409cc45d1dc1043620d8419219e003c874410599be074a081d065215608dc842410184223a5a07fc7931da903f63c3878b1da503ce1e380f281f70c2c1f487e881e70c2c1c5833e81c70c2c1c583dd06d9030e042896303de244a060c3e1104d02f68f98c82813f106c7048419004e007c04c8da8812b38cc12a8c8281170fa45aa4089a2f61772042c085123e07644a0408583c60774487405d80ba2422041c1e103f2258a036c91303ce247a033c027003e473400a406592aa07cc4da406380c6043c08d8f4480c73b1c08a8e5a80c303f40818e5a80bf399c0878f1c80bb25540ed8972801306ac2da800880b744443534059804e007c04e404b87c20d6a021d095203609c47a0404187be46a201fc5d3073500e625b828b01a900de2d990f6806b171c02f40138b8e1692007c463176d003617b8f6480131e642e49128800b0f2c8044003800625941d383b5000a002423f8d288013003c004800d1c19003e002800312ca0e9c1da848524663722006c009001e003470c400f800a00246e18003242e084a006c66d000a000c4b28641074e0ed439e833f0a7e099c8d280130429001600480031b32190c4b28641083200343ce879b066a003c8de8005006a386470a8623006e1c1c33a8e110dbe016c6cd4037806a00240018965066a38640028d99001e199c70e86230e66190418c888b23921d142948267234a004c635825b1b3500d600280031b32003c3ce84190f3619048de8965066a190c18c8059001a2c5c23f879106be14a401a8e371c8e390c31086e70cea472c2f74035800611fc116849900b22c5c0028d99001e199c321885504d2003401a8069058618840eb8c490ce900d6006800312ca0cd43ce84190f36190400791bd1b32199c02c8b1708fe1e441988035045a1264002885504d21e6401b8e4b1c82188c03140378f4219c201ac799190631fc63b87a1185100160018d99001e19740048855000a36e4706400f8012000c6cc8855001e36e401a806d1c1900d6004800310aa003c6dc8034801f000c168805b0f260014007847f0f2208b424c80370142) (ReplayFast.packedGroup 6 0x25a081c209040e040a0adc3ff07960f1c0ad89a112a204f4497415b803a00bc0ad898b0412081c4d082111efe3df41208e6a87ff102c104820b041a081c1ff821f07790ffe1ff8209040e1e3407c446f84863a8a042c209040e0212221d033211e09ac7a444419d7a08ec833443f8fa235ba216c20b041a0f245ce8cef07790d362d9834c880324bc00e80250afa02742bc801d005e05842b984010f261dec20d842b9ee600dc0cc8425833e39a2200c0250c22103c3048579003a00bc0b0857d24de15cc2278209040e10940c58d6316ee024c492877f067210ac200899b13462f3c4ce442b934e27745e789d6884b103c1048207071e249220ec3c9003a082c103802b05f610b45ce441b84120094017820d030e31a40c5440f881e241220cc3a70381103e49781f91361101e0fc81ed127d018630b860922220f443528b9c80bf018402f43558eaa0d52200c09302820e1c7398e711cde11543c98e7687e70fcc2008fa708c23e72200c45708b63e7a1f9ce731ce2114c73a41dd87e607740f388e087e724fc0ed88f087770074017820d040e0cf419d874d02b90d5618483548737362452342cd859a3a2c7ef81a11eed0b361668e7503363e4a166c19503263b42078c2cd190a03c2109c0030772016c149870304250e6625185850a5d0e561f5820086c70fac19a435b89da47fa1a6c5c70a1217a219fc3cb0b6a3c4c19f81c08697175410ad117175608521a4c02900460b1a19fcd63064a22f219cc5c90f920f8c3d843358b96080400481d286631b243638082865f0d341a4906a865b3f5c1a58fce8657116427e91af12690c96053804f00110c8688b839f03850bae3b287f285cf1a1c330808285a71e641f6912a808b14240d584930b8e16cc2be857300da01142d2820123ea46ec09883e718c10b3e1da83a700060cec3a742c990f2152c4524009801210fa163c009195d0b0e0048ae28573002452242b180122922151c00905910a2e0048bd484eb00243574269801225d2133c00917490996004869881df0024077424b80122aca078c00901e1085600487fa842700243b0420380121aea0c6c0090ecd0606004818082f3002434d414f8012053a0bbc0090a69041600482648107002430e4033801200ca036c083020a01b40bc41598a7e18da09dcb3d03da29f203aca1f15ba29ac0f68b2c80db020c09d807500da1e0c00183b5074e0cec0ac858f03822c7c56481ed14b504ee89a8083020a000c09d8d4704ba314a09dc25304aa317a03ac2030106041409d807502ee11740c641778006314c1298c5e80eb0ebc1da80750fb605da101c083027616842cb820305721ed2101c083020a19b40508214838b0134219418d800636fc1298d4c82ef05dc1b8915e82f3000c0c681791a8d06360018253048e34fa0bcc253047a35a2082c1050f1a01b20acc00302b2351c6ae832519d105666868323064e33d209dc3af076a21242b08976820b000c6aa80831b8e02841288c6e81d3015c29f816081cb000c12782431a7d027e04f846508be318a04fcddb18d5025612782371af1020e3c8806d810637540018d6100da0944641406d9baa000c6b0806d049636da036c06d1baa000c6b083b90b420e9c2c783b5012a1ecc11c8d130676362c190875700ea1c5c65c8ea11c820a6c2638b951be901b600187b3013e37540018d6101ca1d5c38b806c813f37540018d61013e039611c8d8a813f38841d783b5241a027c719845908be38246fa8adb12ed027e2d085970ed6139a04ac0031ac2020c6ea82510472320c89a8d8a8107000c6b0879301420252036ce411c42000c6b083b90b420e9c2c784c519720a6c24f82711745011600485b50b8e03b402283af074e074c41e843f038101160048509092616d40d585c70b4a01140658ab300cb04b4895805d873e0702022c5b503561314260854320a500de7b98e6f03223a1201ac00901d20052018c01b2409009e101862d008a1f7a00fc86b10bd00260048027003e279c0c6805c803f002420d8031003e106409d80350bc6177c0ac9129076a0e9c001857d0af2270410d87870f260cf40b081c1006e01940724037801204ec01a85e30bbe44a41d3801f006215e420d8159083215f44e0821b0f0e0ed40018793067a05840e081791281009e10989e7038a16d40d58009004e007c03688f311be078c47485cb225215f404c803711e901b610989e7038a16d40d5800900da247c04185cb225215f410989e70012009c00f8099006e26aa036c21313ce07142da81ab0012009c00f81f900da172c89481050132248401bc0370bce027a082c2130209071600481c484b717243d640378836106401b41df8b1e165c2f44009921200240ef89e684af0b841ec901283af0f740eb423f8716459a118c5bf0f4908861ef82f51155083e1f08d6a83af0e2c1464159804e201207cd04f01f2092c127823720e103e612b8239189900b634788148013002420d841d005a17842f384e080b70ee411f402d8012106c20e802d0bc62b2a02cc45908ca3b7a01bc6271bee319c2308dd8805b00c40138573006a177c01681ad1ac644a40c583a7200100b601a85df0afa01642b9802d0062009c0c389c1006e44a48c68932806f106c20c83af074e086c3c98408806b002401a402d805a00c400f857902b900b630a86072402))) (q (q (ReplayFast.packedGroup 6 0x12fc015c9b100560b8c1fb8060805702140158067090a0cf40338209040e03e4242802b0c2218242e282390d02143409b402b8056019c104801d004a081c042848501f2040c12c809d0cfe15f411c410383ba0ffc4d24085831e019c1048025040e07ac042857d24ea02563c98c1c810b063c0338209004a081c0db82391aa21df460e850f24e900ae015818f00ce0824012802f040e0d1c04a8187078a10040db906d010a12146228fd90f121df493a847d020642b422890990ca61ccc16443c580ce0824103838d083603e45da87711a0d00ae0338365090a0f140c7836500ce082410380f9003a00bc2bc802b02b90ffe1c1891c86cb019c10482070f260ffc60e433d8ae606da0f5c067093d063e012802f081e07ac2468239036e02540c7839f06c9063e04a8025005e0cf42e2818e891b07ac012802f080212341c6849b8ae6062a246c40100ce082410380f9065b1e1c1a041eb881e0cb4103820900ce30740338209040e03e400e80250efe02742be81b70fca07aa196c06704121e4c3bd8373065a26a2207c067010a1e4c24244078ec626da1fec3d922390f160db87a9047102561f480948417019c105820724ee056a156d063055a41fc11d8f06855b095411e8eb680570074012802b08021e1c3c982c6853b09841564095853a1d945508094826f17242f485b5026d026e04d89e2847308e44f1434f8f1a2492157cb5720ea40d411d8edc847326c43df89ea83bb0dfc1c48918836f0d3c4f1409b93e61ee44f540678136019c3e681dd120a06dc11c893703da244211cc90503c2076c48541dd80ce241404d81b712de07a43ee89e2836f24140db81fb125d06de04d806705f6185c30886090c3606dc2748592836f019c1f08905013617540e981ad003a06dc1e590430a4a44bc79383911256267c0468211091906de033809b055e27cc04d806705f6007401580d1120a0be40ee81b709d226520eec3e1035a44bc2c79201129a07b449541b785a20ff41e381b709d225320dbc0b503ba06dc274899e836f09841ec8797040e06dc1088f2a83bb169c90089e280cf0774033849b10ea026a033c90523d20f142da809b0b9608e403343c5920a101c48e42398a22026e4f5840f120a026c4f18239060207a48a4896e8473026c4f1853d13e61ee448283c905ea26642a1823903d20f144b7453d920a026c4f1853d035a10b41e581f512a1150e1f0853d83d225ba274c7cf0182100204dc6110c12082400e8025040e15f404d868107ca249226bc41f0b490f1620183c487cb0e4420043c5841200740d6912f0b2e362c1e281d304760f9211cc6170c220824103879f0d9e1acc26b912f1b9a35fc11c8d5889af13a46e782391b0111062e5851700cd0d3e1a789b084b30824103825909ae11021b4c7bd152d0d9e1b48367077914d600d80170315141e3de8ae489870a5c4b284c289af0b4426b4137826e1002167c79b059d0b4e2eb82d281830f1c060400f88be003a0a1c37d028508c63dc82308a03012479344ff8792326a1a4c01b069108fe1ee823e891f123c89a40fb871a03ea175c7c305d5016e1d3805a89d3000c6ad44e78006345a246c00318a50fee0018d42878b000c6b041b7878a06da189cbab0e910b2e4c28b1a829318e40a44265850a2f5a0b6c3eb02d9093e4688ce684430de45a1420d841a099210cc3130e7503961f187c520c102f61318988812b082439c4061812a093c104820b05a2018405e839f07920f448158220817b039405e421391de24540f081fb12b626543e882b281cb08644cc40bd817a264447781f9122902f616880e503ba16d420081dd05a22e74346803b04120074105802f041a02f447888dd03c6239c1f585cb0d420b2c10987050bd102f61688b9d0d1a00ec00e802f041a046c8f483eb0b961a8403682130179077624688f123aa26ba072cb9d0d46082c1038293003a00ac0694061812a093c168806103ba03944cb82f111dd07761108ca303b9088624d8990812b025412741dd83ba126c4b04095812a0b5c4d8409585a20f245ce868d0076088427387130412082c106820705a202541de83fb01f1139e16884bf881a127e3c9808484430b440308220885b082c106879907c60ef2110c41d120a0b844f54219885a08641048221083a1c0c002424f85a2056c25f88ea846f127c48a40858412021411b906d047a429211bc237049e420226bc209040e096411b824d1d5910b61ef82f5085913062df8256897f0bb41728978893f256c0b3898e877714c420f41eb83d6258447381ff12d907ae0f589af03ce23fa072c2f507be3e1c5ae80e5085904de3e185c9077620cc09b43bb803a00bc103857902ba127a09bc3bb003a00bc10682070af21e2c09b44b786861e2c19d449f8efe1dcc1a0449b92a207bc497441b84120e3420d8372891b123459a88fe891b07f4497433d835a0cf223bc77f0fc90d3e3de89f2867b1e641f6912e865f0824105902a82b711dc1c8840d02b60e7c23b820d040e0e4419e82090f0203e2196c48d065e0cb47ea432f869e0cbc833448da1220cbc7eb44858412081c8148d4b212511de0ad83e112de100449781e513c5056e0ad83a7081611dc0ad80e58f1e039223bc15b074e1012072c209040e02546cf8d43047a359204ac209040e039404a8d5482b7056c1ffc01d004a) (ReplayFast.packedGroup 6 0x2ae0d685d10306030c1e8911101560fac131911703a603ac04180c9175206f410580550b1e0a4c14d83bd05ee3dc409540ab818612cc1f083fd031a1edc6b582c9015613a654b81f78f722a4a0c6c18d01e62a5a0c6c5d1222206342d485bf14ae2a0c15181f715250ff625983e1018607ec1fe87b71ad60b2405584c1960212fe3dc8afe87fb07ec25983fd01ca2c021fec1fb09660ff406142c98592012a1fec5d107c2074c0be804b054616fc06e83d115fe2b0c27d84c10d660b8434683fd04be02740648d8300aa0a6a259d1d7094729d40fe8a0e85930a84164436986d229d224fc2d7149507de11884f50111030e8a480c323a228a406181f714e9030e0c1804b07c20374072917d0186128c0f88a11140627fc24f8a0c8947285c50d8a2b144e127e113848d85b61acc66c8230890b008c00b816088fb3154417442d8046113a20ec0c90055106e39b81310a4d0d5e1ab88d4882f18147c244158d660ff2209c2e722710f962c489d2878b2a2c57c83e515f20f1454581ed03c22d440c28b848823028449241b78b6a06da013c35b24dd007e00f8026881f212c0c3421784961cb2078c531113903be06680ee81370f7c1e4826324ae2d7202dc71b206e454a006c3eb035a1a8c1e6826305ee085c00686cb00b6033404d898301e1100614087d920a50ffe1e78362817b0bdc05e43e583f2303a1e2c3c5186d04de5d68136878b2a2c0fd8af8872f0f8c3e2882681e71f140794365a0ba457c03f921e864b3e0c2da81ab0f3217248bf83392092133419290570b490d8e2da8f130382013c11cc3e70472029c100435b8036149a1a5c7cf06990cfe1f5914a867b1f3c8004335936e137c1cb42198f2a19f410c802e86630e3c80e42e387c21744171804a865f1134173c0c7019600aa10ac0ed04290b8e10181d285932ea404e42c592920182151c7cd05f60aca150c52302fa053490a401f803e24c213ac3e715d101860308f66834f1f4c139418d87960f840c6401f803e069c4f2425b80ee343c8d142598f9a03020d4c3e1004a48820d3c1fb120d03ce06080aa803f069c07982e305920a8c17381a912ae16d47929221016204d41978411082e105400f41a985c60a8c19c83e303521dfc81f41a992a6069e2b989e101e6069c4fa85c305ce16bc1518529082e104c19c87510a9a21bc12d8930834f25c407989f5054622f417384131ac605942e585af0afa104420b917f06720b143a8855310de21a429784d905c60b2417385290afa104420985e9219e16cc0da82811e9903ce15182e70822105c3cb82a10b8206a40d385af0662219c19a827504b214bc29681650eaa04d40a2873d1ac6257c079895c866b06a415085c10f2e0b9c2d781a703b20cc443381b30822105c13a82590a5e05940b78751067906a6171834d066a0a8416482a3082210544e789531e4a06140588971094606a4198885a866b0b8c15182e70b5a0d344a288f7030a25a40f0892285930a8c3e782c90b4e0d6a164c2a30f9e15f44df84ed23fe0b2419a433d85460b9c486891b028a075c48b43358b66273c27889f50546052c4f642c98b6a16cc1648573066a17044e384f311f50cd63cb82a305ce15cc2088417082a161c435852f066a05946b1833d129624e40b4890c867b0b9c20b8411082a1e5c2c3886b0a5a1cf42978135054604fc0a2833d04b21d5448b80f312350cf62b98926866b0b9c2b98275129604fc49342c9834e251427982c88663105c20a87970b8220ea197c34d13a9096620b841304b10c962ef85b5244206ac3cc917f099a038218bc5b523fd0b9e2bc89d884eb1e5c2e08274803f16b4251801f0a5d0b8e3e782a3854626ca164c1a711c509d620b841304e90b1646984df17210b0e3db806c85630d343db8044836f0f4440680c5038203240db425984b20b12152c4330862005c68742a3920e07e449842a18ae62782145c5b507a2203410181c084eb0964437854e84d321bc434852e84cf172c2da85e884b7078c4348411082e27644d9852f03b204d47c1895284b3105420b8838849b1424806424b80fa2302120c04f1692057211cc5cb02b6074a11bc4b30c7108562ea84930b76027403283af074e074c00481c080cb06ac03285a4842726dc1f48c790061082e1e881c284131f0c12d42078b8e142491d401d803a0d2a101c01d064907ae00e82e683bb007419841b7803a0d8a0c7c01d0669063600e8214808b00740224185803a0cfa004c01d0011060600e87c682f300741614177803a0ac20adc01d0545053e00e828a826f007413a4103803a09a207cc01d04cd03be00e80ee813b0074125409b803a080a042c01d0319020e00e818080cf00740bc4061803a053a019c01d02ed00be00e8082805700cc00ec01d0f22019c104820701f21e3400e40258b12074a00ec01d004a025c033802b02b60f245ce868d007610b4030809d01361a8c10586170c22182400e861b005e473c159831707be0cba020c2271d2d00be042802b00ce056c1e48b9d0d1a00ec2168061013a026c404841d0566019c0ad841d040e0824081804107922e7401782a1042500be012802f030a082409b810d049a1c047418eb9054a08da09bc209040e3ef474b811b129d027601583e50139040e34e8241049a3d7204ec067081a00aa042c06700560d94206406180ce)) (q (ReplayFast.packedGroup 6 0xf841e3911703a60374076848d044e0894501830b0716459c01984090ede324216ec6b3152509660d98259076103ee5ed80fb15a10aae3df8afe85531d543d18871127907ae285809d0552439c8fa869f03d50aa62dd85d109260274256832f09c50a3676a819d1f2d094e14682a904a2094c78342a99daa0954863428da066416412e8ea484d302040c34257825246fa107c1f310e2226a0f9c5c10b5d079e2e083550eaa05ac2d541db83b6068c0cc8e9083b73b5c0cb8fe082df0c243cb82a9073a1e84418835282470fa48b3828d08e24582028cafd00a215cc09187d120822bc409187d102de283c57a8aa903b602dc10780d70afa0304576815f15a213cc0a285111e4105be3ee812395e215e457f81e702de22f406e87cf018206141e285c1141e2bd45548ad1016e0f0c408911522922b0c1ec86b302461e9c2208ccb06fd05be0ed81e70f9e0f2c80083c50b822adc57a8ad906fe05bc28e85ad1f0604d42be8b77084609a42a841e783ce06143e780c102be172c1f08bab1ac622f45078af516022aa456884f722fe337c05b8145193e136479041e783b60c94580412385c213dc40888131056200c3f382ab0246092437d41db941e2adc0ed8aa880a32b940288afd10ea07ca028caf115ca2bf40288aff03ce452456181e722920b7418182570b720c7c359857d067215cc2be8aed15b20f1444d88d70fce19cc37f431f86062c0212bc5cb07ce080412b81d28607234c9178257851607ce55481f3141d014657e81e715fe2bc45728abb0882283c0f980b91552014458085b904ae0ba68a48ac280a316d446989d3079e2b9417488d3245e2b448a48ae515760efc3558303158636846d28f4507a609843ac8203213a3e34028831f2041095e27b825683cf2b9455b81e7141d0e162e8855c86ff2b643aa8af8841f1f4410742f386fe0e14562425784ae160425242e985d20bcc4fe433989e213dc50342df953e2b7c0a28ac685bb0b7c55e82dd13fd0b7e16f82e114090c9619c85c922fe1e640d585b5064a412426685568b732c042dbcaff0f762b921c0c381180d161e2eb83ed245e2eac18644b382d605a45b341fd83fa2c840a08b3e83fb04f409f8bd8808303ec02040b594ca02d45cd40fb896607f407d81fb0a8512ce2c381fd01f612cc0fd80f309d112e61e3900083fb03ec3db81fd0f5228f40a581fc82570c24095423182d605a45b241fd81f608c42598587097207f22d7c16b0eaa449a25cc0fb0f6e00b41e580c120020f1425c81fb14d22a5c0b585bd0eaa297c54283550b5744ec89344b987960f842dc84b913a60b2c0e7423181f61edc2c3820f03fb07ec1b440fb83fa08c2045c76501f6022c23889b68b5305ac5b4423183f608c22d3c16b02d228ba118ca75046207942d380f3147504ae1ea812a846307f41184105820a261a2c9c663154d08c611884f583f629d2118c2310b5104ae1c1812a846312cc0fd85870462161c12c802d078a07ec2c9814314bd08c62df85ab09ea17748a4823089eb13d4549423190f644541188a568b2729a425fc3cb208908c61188a92896707c414ec1fb145100b601691490b3507de2c38ab68187286c05c8b1081572dcc3de8b8e805b12cc072802d15e201060fd8a82805b168402084b303ee00b402580dd160202ac57f823111ae20b414e8aba805b07dc58081f7008212fc2df81f7008202ac2c9802d0bb22e1c06141f7808207dc2d4c1fb152d07de0fd81f70b7e07ec055839b152613d440a8a46805b13d401645a783e228a2020c0410b432b0c0fd8a56846b2a740fa8a00808312cc3e680ab0b36060c06085a10b0a0f2c2ba823501420c6c5768abb15b22b440208a0e8b4312cc3e6859b0182060c05581f103f628a41e58575046a028418d8a6914fa297c5238227012604022cdc5870851164e4fe81e91559161e0f281fb1475161655481d783ea283a048c1d702bd01061088091008115fe1b883a1081111c63318a8088831a3c55d43db8d1e2d6a149c3d1052504ce0d78132866b1bc41ed42d58ac20cd214ec2d505390f5e2d9844086ab0f5c1aa425b88e2096a1cbc3c7072d0d560b5835487030e045fe456b827e2f422b1c1fd03fe283a2aec08303a5128e57281fb0945154e1e78153037902be88b83ab015e0c822a6c03b0a9a2ee2282c2350b9a141492783610ad50a4e52180cf0525153e34386570e021b3a2a6c68d086d15262e681d302fa027211dc0110a923b4411d906e8a9309446a440a38c02028a2a3c6050c1a1a02237d09b07b643ec36f910287b71b6437590fc866f06bc40c410d811a043214cc5ab15e108d611a905d205e457c1ed8336821b3074086846f1d2d090e7618eb304863bea149c2930e420a6431d8292888f1684223806c8a8729d43df8a928a7b2fc45f7842317d90f361e691248a5b162c2cd452385ae2962081c1030896130a0a4c4310c7a0522287c2f317150cd62af83348987124c28584e0819b0334261441d835e29020eec49309c21fb40ee43fd82e22a1214bc299052e0154082435187a2070216ec2dd05e62b021a1c3430eea0cea09cd0a9001e04e486740af8b1a02ba17bc5210e750b26062841c853701dc653418d8132465c03881d08257089c1a840eb971e1ee45c540c39472079450640ab8156030c50781e51475030e0f481fb156e) (ReplayFast.packedGroup 6 0x3b414f85d103a6100c0ba830106361c7c4924087879600240fa804b13a6162c14f80510ba20f845d58183030a14942828ba7063602340a381010155009606080250722048a012c00900960f842a48403182100260438cd5130a009407d83cb02f217541658009037904160c2810d1b0500961f08ae907960f840438025030a1f5c101810d011103ee04383e1079614d441e921f07ca074a012c1c3004a16245d5408787c22ba40bd817f119a05ec0bf841300a206140438d830592483c1c784bf06ca1aac04dc28d0346067c73c408787c20f2c1c784090f9a0f2c101808701f606140bd817f082649ec04d8051011230f41c380aa81f7070c2c7817f02f6154c08240878136080c0bf817b082601440c280fb010e068c61e808881f706140bd817f0826080c04d86ab06ca03ec0448117013a012472d40fb87962e9c77e409b8796026c25f80f70602305a04dc20302fe05ec1f083cb013635ac3918719052d026e1e2817f24f631640d583cb0406070c2c7809b01ba05ec2098051030a03b404e84d902ee015c02a802d0f6e305c1c782d10f1a24948ba83670146097c12980fb025e02341a9825902b60d5207dc369070e0b1407d815b8b821052097ce531d9a3b4c76b84a10da60982012c1bd0386458c012400987c2314400481d2821b033c06283e101920e1491081a90b12056c5d5818b025e09ec13f82a302f6098c091802300a209cc3c7915f192e0432097c3e1079606ac19b8c5103a604bc00483bd0b1e488219bc3e1079616242cb833724410dee8888540866b0cd423786e50dee441a002c005106d01460028050834f00140d3432b800a0caa1b4c0050fc509ce002827286cb00146184357800a2ef20a3c005028d0d560028a5486a700145464343800a29c219cc00515e50cbe0028b7a85d3001456742db800a2f72162c00517cd0ae60028aa4856b001457e42ab800a2d02154c00516450a6600284fc84c300146174259800a2a42112cb37016e301a109c5e7092108460f78b0c841b29d40f08ae4840b172c1008949031d07fe2198281009a395a0fdc75507063f8a0fbc79b0f3a00ba0f8c3890706298a0f4c2db05ae29ca0f2c077089d075e0028bca838f001461d41a585a2110c136826f1e5505be26d855a829716d435f4137800a2e22095c005175d03ce25a828081d73af484581131e7d036e0028b9f05ca29c2061c005184502ae0028be4811747f40e9839f13a502260028a8e80c31cd42934041800a304a016c0050e9500760028a97064a2a3a002c563000a07c40eb4005805a01040fd80610b0a128c0fd8429044a0f141f083cb000a175400e81d315ea059415484bf15b1018602081fb005a16140fd84a308522bfc17481fb085208940bc83c503f6001414c8088808328a453a8a0f008207940bc81f6805b01840fd802d1601019628585d5035a48fc22684c30a1616ec2498447083a112c2d282e70a420812030ca97005b00b40798a3c805b0ae407983b10ac603cc03085cf005a16ec51e83ed245e234c5d5840702fa0b9c90880650a3e0b12032c31922ca13648c2406181e6174c04583ed11a62eac076806500c204dc065821480cb03cc04587c111a648bc1f685d303561e6409b85bb2222124c119821500ca0c4c29390510196084c20b8426811703cc15a4033825a0582002c033041a030c0458033000a0ae405540c38116036c06181fe81b7030c045803316e5022e0e38a3d006700cc09587b70116036c06080ea81b704ac04581e909d1022e1cb8033829604ac00287b701162d8c06d86cd006504ae0958259078e1edc804412b825600140fd8ad0829707a4095c00514bd030e00287b70d8600ca002c005018613a40fd84c0800b030c002836903f60aaa002c14b07961edc061812b03d207ec800800506322b645618ab707aa0b64113837b05460d9418d8abb078209841088d3b02de2c02095c14b07961edc80080050bb60c645078a5714d201040f28387044e16ec41e8a3b038208941b28135078a05ac0958835101e06940498a7d0af6145484f8fd2818703cc061820d8a8607ec10640f38b3603cc0a5d17d145207c450740c382960cba05ac0b501850cbe3e08a3c837f47dc7b181be863f0e84696430d82d216a216fc2df0ad60c0e09e814116610b863aa82e0844b0f2c11241f5879607d214cc29900a103ee07d8bb084b30c6412c41dd8ba60772061c0c316510ad615a8b7285c72174434839885c30d5c3d142b9a29200ca15ac1e914e902d605b80b48557141c580429d8f2211da12cc0330b3502262de84fb01121b0211ac6050c021db2119c7990ba60ad2106c2ab15c9081603384ac83ff07fc51d40fb80662d7c0f48a56806700cc2d0408b97d21ee45f540338066158c5e980fb011605e62ea83cb107a0854628412387c20812045c23503e207ec50c403380660e5c01985d707da1e640d683b111a648bc5d583cf0d2e03b40168177037a048c0458ba9041a0ae413f858702f20d0c3c287e48247175c09182ca826f01045724123871a1d9409140338ac600cc09b8ae5026e13d20f5c5d103d504de1e38391026e2aa4112825907c208141e385d518a2074c5d580ed02ee360c6458233061904de1f08041026e0a7212cc3e1026d089601681f58b76488417181c2806706cc2ea825903ea07c41d88a11141a)))) (q (q (q (ReplayFast.packedGroup 6 0x1e640c241e985b207a201ac8ed006907ee2b3841a839706440cf8fde81cb16d48298049110d00be2b9802f01ca17ea0b3c5790bc6177c7e640f58a26022206fc0090ae603040c440879f060f14043816702ae03d435981cb041e037c54240f58f9e03d20b3c167010e0f140fd86b30fba2fa20fdc1cb041e037c2bc8a5c82cf021c1e2830906fa2dbc0f087dd05b9021e1e287cf1e4a02c47c181350796059c0fd83df010e3e1c205840905a20de40f08a9314be050c1848b6f148e1b5413b41fb83c2059c1e28a4b03ce15e45294167878a1f3c004834703120c947928391201640fc0b3823512fa1dcc683416782ce07ea047c08f008907362d682e281eb16d48ff81190fba03d428b80ee82330d2c028403b80762e2a088c72915260cd423781cd08de1b7437490a681d703ac0888118843f003c26f872c82df0bb40b7421b835606b40faca9903ea28c40ec8a1c82df0bc416c8bbe80cf019c022406189ba05bc2998060842b13c4022412b808a04ac46083f2828b1b44016c7b70059000614c832b10c600042b7411f9f32067476c40d1a22e074c18980d104061062068c9850a6a0342021c043023e3cbc1368f4e823f09ac13790468223047c0888f4680cf019c83d8ecd08b642ba09dc38d147d024e0498044801f124400780448187108c02240758a6214b2022c04501861f3c105813b008a00245bb4045808a3012012c6a3004901165bb80c307de05143db807514fa07e40228050828b030c0a2820b869a01420a2c1f914f904ae09581451f3e11947d0414588c611847d840b987062f32002c00505720ba40a28338800b001405c82a883ef2db40ec8b3283eb078c0f78a1283e748bc03c88d2829f053c15a40db85da036a0a7c14f035107ae0f9913b1615053e0f581370012053a0f5c1e1011102b605680e083bb065c0ce8f7483af15e42194105820a12cc5fd41cf832e39e20e6d0a10dae428a0dec7b70f2906960d28c7483770bdc18a8186802716cc2498012835301040fc8088834f07e415a418580da05fe549817b94ea1eec54b4177833a065c7bd41639d02064474a415394de07bc511413385be0c0c58e4103813e0ff2076cbe9027a03b207cc0f91e1e1b6c78a40f98da61b9c78b40f78ae600ba063c09f14ea07bc514409f83f207b459b409d8b6a0a2c50a40838a22476c9004067a16242ec22b8ed0805f4524017406580120102017c089005e01440a7800923a500be04f814f001217440d684930b76142c56b80650f6e019c2d2802f0a42040c55c4067829e16ec249809f013a17442ce879b22aa031c0658083026607aa017c09f0d7a1ae4285814f0b76124c2e881ad083a00bc2d24065813e142c0a785bb092615d42e881ad00da019420e85a50d721af4017c52100ce00bc0bb81ea813f053c00480890ba206b40d3879907da010420382d5013e124c2dd841d0ab208cc07c88290a42032c0ee409f83f2014204ec089013a15c404f839f029e174407b800903a205ec41e821481ef0e7c65e8009010620f40bd409f82a6013c02b80490ae2053c00480890aea03dc3cc858f0186069c0b1821b0896027c69881ce82c719dc33e81f681ef174488b814f001202240bf80f702a6013c024814f001202242e881ad03a6082c2ac84cf05fa33720a9c09d0ae232f41c2409f889613540fb87ed0cfa01443ec808f013e31ba081c69f0206019a0a7d1ed011102e609f82da815f02dc05c8b18813b022404e800923d902762e881ad0112058c150818502a6053c04e8083222e125c05783af037615620c2c1630d7e05fe2dd817ba3a601420bcc8d10a8105de217852c82eb0d5c1a182d706a9056e0088d15199e3aca0a8c53f04ad04e60d18e6a82030bcc5698ac680b30e7c551400f820204e40078058828f15948c6412f8abe11b4281412b9ce239d422f8e7682473abc771823d1d39045e1c4810d87062fd2085c1ef16050416259816716f1040609c810108c2114c77841019dc6116c86840fb8b1a493207ac05101df078454940ed97d205045a540c187960cf205ac4cf062502ae3e780c0812f075c04482b52292478203dd1e100a1015628485b308fa1c6a025c5b3105d011e01b8f73084900ee1ed8b7c804b145c3974015804a0e941ef8405004a06bc00a854d01de2ee200ac0250722005400b807b00e2087410f4015804a00ec34681ab035a005401a843709aa1364103862e804b00941c880f5056e0bd417c802507be011c0d783a5076606c402a802a808f025c2d183a5035616441d9916700761a340238017009602fc42a84c7073601440468c5d18820e0c05a40479106011a04bc3a503560ecc0a840558ee63242025d27b15c1009617c82f5057e0adc2c8803b0d1a00940508071012e013423580a10b461664025850d0ca900962cc8591035a009420180ab0bd21e4c26a857d00aa2dda055c1ab035a18ba043c7d12011015623a89650399012e1b2803a806b005401a83b7074a00ec34688ce808f02fc7b0810a804b02fc7ab810a801300240c2808880130094004804b030a03dc0eb40258012012c1f085d103a6061414f80ed0a92011c012810500aa021c17d827302ea100c1a7408782461e44159402587c200240258549008e0614012812a808f01240238d82804b009404380ab0f22048a055c009004a021c1e5804b07c2) (ReplayFast.packedGroup 6 0x45e1e883630012002c888805103e206dc08b83f7149e089c2b98579078a07ac14c411787a20d8c004800b222201440f881b70ae60f140b582e1044e045c52741e98ae62a2a08bc1430b06127c4688a52812b0f441b1822f001244441828117012a002c0f482ef1525025640685cb07a216d40e082a1222201441b180951d7a15f40494117822e014204ac00907260ccc04a42a1899214040e8429783da07e4597429384de09cc61942459e4a40fc1d78244852339bc7c882571f1d072e7ef8051032e072c7688f9300ee49d2146c4d11a39027604e90de85170e7c7e14263a17e095c85a425d800209741918ebd04ae422212ed09704ae3b22122c04f0a12171c05480d501c232f211fc23f21b5010e12b8a47021e3d02006c0010086095c006423fa1d6095c77e421f9d1e095c7f942179ff2065c77e41ff83fe08cc12f8ee483ff434c1368ef283ef07dc0f181ef160d07f673b82591ce5073e0fe81cf04da09ac76941fda1623b4413b90c2839f3b340bb90b282f33fdc1368fe882eb065c7fd416f8f260cb20b6c7bb171d058e12b8fee828b3fa47f882571d1904f609e823304be3bb209ecef904da435a08ec26b04ee3c0208dd0fb04da3c1a08ac26b04ee3bf2089cef704ee4352086d0c51daa09b485a4107820e06740c88e8e820f073c7bc40eb969a04f405bcbdf027e2c92008c19d1dc9001600284310c7a071432081fd07fa023c1398f0103fe004405b832716490016218863d038a0a043208aab01d6001472c8ea31e120c9c0da8b24800b0ff400285e70bc6177c07584310c0a0714140863902be1444076810701f232246408163099a135a083c7b70dce03e426c805e81d7023c1fe40e38f9e12e206dc0e3088a08fa067d0c32162094c85d40cda3061e5205ec2531d9d029e0578330813b3c1412b90ee807b046415a402596020ad43e1820a801b39441388ec680170b44005800d01b6098c0b68ab08017002c2be8356801b15f4005c0a1021a002c0128393007a02f4050800b02260034028808f05a2045409081f919ba07b40ff8ee1014e03341e78573013a033c1e282311d15033e3c88266819b2cc40618b2e817b15e405e8179072502f6005810d01420092005c00d00a20b4405e800b02de098c0b681e1020d02f6288800d05a205d406d851b0d8a0cfc558400d801a0dec06d402582360484768400d8a120034005816f04c6043405082d1004a05b454c40258526033c075400d81420b4428b8113001a137c3e58573042d00362bc82d10142145c08987cb001a043401280eb0582087c3808206804b02841688793001e12f466e400d85a2003446c87cb0e55003628b85b305a21a8c00680cd0f9600942bc8c09054100363e582d1004a05140fc811d017a003454c411d8ae60f1404780a10a2e044c086811d038e05ac16c8bb2838f1e4c742414585da0b6455e80bd001a197a086c3f1021904762b983d7061d02e60808ad30171041e2878106821b04345724113823604240908e64820f0bc45b840f59dd608cc77b406fa1ba43b412b8f02807b0bb4020402d86ea0aca005c2ed05e20b945d04001848a00042458e99001602340169029007a05142898050807b0914000848b1d32002c046811d203e11fc80c803d0c4a11cc80d8649052e222c8a0828d09320142016c2450002122c74c811d203e09743c890168017000412280f509163a6408e901f04ba405c60e80890bce146402890291526065c36d8fbf0b26408a000c2450afa0914000901b08f63a64008811d203e307412e9017020e00440b98291038e1e443964001805a4064008811d0876003c089800b000213247944001823a407c24e806f02e60a44000406f823a407c891883f23361924122900500de0a2a089c575048900b6122811d203e121c74c802d04ba405a016c245090e3a6408e80110af61e44814802d0e5e12f479481130111041e7af810701110ace4248372848b028408e8c1d023a407c0508e9902ee004413b901904c2406c1fd8d41118621247df8f810a7212c402887d90565047608e83451d310476122901b023a00442448257203248cc7bf819d056a047400882452036122412b901909023ca49198f7f20a606740da810f13f10476122901b04be15f408e80888567064c7bf424588f22d6474c814f0ae61e4c4249017048a4012155cefb1e1a1bb478342a98af215f481b40af815e02242be80af01121f441a680a1015e2a0c17d8a4701121f7451480bb01ae15e45428a0f018604fc0498e551ede393a151c0311a32103a147c85524c60a3c8a140af854610fc05742a3856a47b400491e0815f053c17d82a30552035c1598511055602bc72b857d04e50ace2be80a08557023402842a98fba053a151c2a300a20aa400481e1065d0aa60f682aa85470a8c0f6805085471f745a242a18d4620ba14fc6611a3909fe2e38088839b030c13f81cd10ad07a60b781e9149d0a665dd82d914dd0a5e2288674851b11448ce428b88a24702022c467008909fe234804484f719cc022427788c60112139c4f3008909be27c804484db1184022426b88be0112130c45d0089097e22d804484b31164022425788ae0112129c455008908ce2298044844b10f4022417788ca0112000c459000104ee185813a826f002409b416382ee058a102c1550409083e1128a74830b)) (q (ReplayFast.packedGroup 6 0x179c1d78827029e15f40368799010a0614051c09f0b7102160a785e70b1e4802001c14f0bce0ebc001857d00da02144139043029e163c0e0814d0ae603a42be80a281d3053c2cb83af06c6074c5d5818a814701b43cc813c810b053c3cc811902ad000e0a78579029e15f40a78597075e163c0e181c1009e427c0e98485197a000c3ce83b9076a01b42b983c5026e2124460844f0a22142430080a3142a0144042829501d200242d38a9302aa34aa074c79901d2061209bc14f0b1e070c079806d0b2e0ebc0e0804f0bce427c0e98485197e32f41e2813702324004204840b0f2600e400480af0b4e2a4c0a281558dce34ba09bc14f00da1e6409b815502af014458085170b6d05560aa819709ce09540a24137875e0ed43bd879306e201cc09b415598ce31bc1298c628067169407080328287053c03687b703bd04f60c281e101ad04de6df8c5f04ae36ea093d02d029d048e1e285a703f208c2080d1ff029d03de18b814e81df3f9c7f782531fed01ce039810081d307e40f08b6501ae2dd40a18b6081c7134489040d796e605b45c540978526025c54140d1901a053a05dc57d029d02363af8caa8117230400b925480f708cc744400980f604640f0808b00f602ec0578119078a0c9404680090142030406f80d701a216a45b48383038d035e2d48b6904f62e341c18bcf0efe3a12068c5a91d1902ee2b9807a814f3a540cc8edc813b0664768408b8afa01ee004808b222201ea046c08d0079025e10a82931525022e04b80af0579022609e809c805f02242bc802f14d2022c05381b302be0ff404487cf20020f2406b839b0d5602ec791408b811600bc53440a7805e029c534402f811215e4542805101120344055802f14be2a5c0f381e881b7068c74340d180a2076451d402f868e06cc1cb80d101b628ec294808907c645fc2e488bd1ac62eac0b8815f005e14d426c857d1146075c09540db811215e454240d183b20142065d0c100a2068c0cf81991df23ebc8a78ff4818b02bc20540bb950628a405d8a46817307d4028400d9d9e3b4c129800c8163432485c825321810106020850d0a12030c60340ad815e205a045c0e30111021e42480da803b007404480511f06055c00483c7011615cc3e7900114ce021c51a408b878e014400e80b1015a022a058c089001228cc2b987cf2002021c53240ad8afa0222045c009018628ec04487dd152608541278051011605a40f4408b8112037c00e808900a23f9c2f384b9011229a42b9808680cb01942be808b00ca014405681e314da09fc4688a6f017213b41e78f130162052c09a809504f6144407740b980ca01442da85e90afa1f2c3c680a1049e024c0618a9304f63b8a056c0011475025604981cc8117019402881f9000207840468b6b11a22e041e78f130162052c09a857d0142093c13980c31dc2179c139808d039a09ec8218ab480cb00040448ab1026e078415a400180020192042c08506ed0006158800100c9002e39880d922bd000600083ff079e3c4c005808b0ae60b2a039c3890171000600580090002452446c405d83fe08fa000c0010afa0192000c00b00ca022c0568079000216d44e981b900e6014402e879300ca002c004809505761e3413340ad8016019404585b50b9607541908363038228546468d03031615b465e405d815a002c032808b00e616d40df805100f2000466380c500ba024c09140c99d9a06747c740c5801601942da80ad00e606fc11040ad80160194045807300a2002403f80010196068c2b985790596212420083e702aa0324100408b8b6a172c045405d80020194039800b00121084062805d015a032e0658183072649fc1948111056e0e52065c2cb10920f9c1b082010222032615b82fc80bb16d42e580cb05ce12ac11c812902fa017406840c584ce1e440e740ad8016019403985b5037e00240568307183902b628880648003002c00480c501d2342c000404384a63a7c11e8eb0801b3b348578261216500060329053025216d42e580ad1e260e7c06483a1064201cc00581bf000215f407b84d50ae61e4c3bd87870a6a0dbc32e81270086094475f825d001a2e62021cebd210e069402140f780ca16d42e5800b037e414c09480ad1e260e9c190914901ed055675f8ec104a63b12088d0891d7a098484640ad9e260e9c1cf85cb0b6a0c8482981ad031e02b444340f78b6a172c0948073035a055426780f70b4a22b48288c1d0e621e52074c5e700c903268b2853704090316032905302523c4c1d385cb0b6a0c84039800b0012099c074849b22a603143c6800e818b060c0d6856909be342c66e81111252184c698857718e101ce06280730a02221482940c58b9647f40e98071073e2e9a04ac0950346067c73640959d7a06747c5406580ca069c044400b8016444400481a900a1002e43a81eb001606dc04a8601152606dc004830507a20d8c888805103e2203406280c90b6a07040c783ed0756172c150817b01460a5439082ff04463af484982c711a2024c22484390cf6084a0f5c00b101a031406483d10b6a07040c780090b960a848888051036e0d8c0fc808d10ea0c1404a86010afa07ac051828a83d710d475f872104463af446883830a79045e1298e8880170f441b180090016203406280c90b6a07040c783ed036e07ac08b8a6305ae29320f5c52314ed) (ReplayFast.packedGroup 6 0x18141fc405f81f23c1c0b88051029a06cc0088f0f00be13ac0358793000e31cc2d28ed50136066409680e11d1e156403c841f00c6458c0c3876b07ce0232035cf0f00be05c402880f91e0e043477281b318e6001c54180c30f26026c0708a8480bf00440b8805101f23c1c0868ee500be087c0cc80fe80bf05c402880f91e0e133c73380111de603c409487931daa034c72d805f014a01ac75b807f034e2332035c06b0c9e0a9c0738801103e0e0c11440d381f23c1c0aa8f15092e133c0b8805101e2034c3718ec70f2604a4448804f005601fc6a240d382e2014407c8f07021a3b940748a93186607e4031805f0186013c06980090146302a07cc17100a203a40aa8c730022001c33682711ede08b431881071cf23a9478883270212125c26684cf01f22a4c5f4805f029633ea084c14d0366169414583bb0c0a10c2031cec700c604241018e66821b48cc078c7930135037602b812d110e33fa008c01101ba1084078810d000e31cc08a8e8f1e0e05540d9804b01d2132c26984d501f246ec7338c330392030c5bf80e1054104560a68114821b053400382771c4a043408ac08102620a6a086c27702ea1084025805081e3037400881150235037608680f1000e037432d8c73051a3a3c26a8e670022108402581a723761e4c3bd8849078a072402883730b510436008842100960484086808f00a104860aa80dc821b004406e842100962a0c06180f10cb604840c080dd09a60434008842100962a0c06180a30ad21e4c3bd8a87007a1be40ed4181800e01b41469003032e00f2090c4d501d2001c0c2828d014646ec537805103c62e02086c77b041103c60a680dd80221084025808b027a062c0788efd01ba048413982931d8e02bc11e805081bb00442b48e8f01ba399c0d3824a81bb03740e491bb1702030c54140f180221084025826d0ad2085c028408b8f1a0402025c13702e220ba008c00704a2022c00881710096124c0d2813701e2156c13d401184a20044045ce251bca18cc0c04011800e0434265801103b208b40454011821a0044028410d835209fc12890e10ad23fac028819b0f2604320d4c22d0352022e424808b055906a613f8251089634c40d48f6f00a22aac7da81931ff509fe1288ee51e0e18cc13f8431086a005c143427f8c6631cc00380850026014c298926e84a30944772827f0ac20a647b782a1820e014214cc27f0aaa31cc003801284ff31cc336800704fe212411682ac84a30944049829885370694265824e853305dc003805102e2384414c855500250a66003805102e2384413fc27b0a62004a13dc0850026014c93786050c0210b4293425182ee436c0aa80110415038e0b88050802305346f2800704a200440718fa284e309c48708ee504c2434a138c27f04ee094c77942519fd6065c77241fd817601440d18199014239a20a4c093022603b413d82aa822707f473a406981420a6406280690226094c1308eea818b031477b817721d901a60518155046e01a40a48ef721f2023c0ce86e715263eb40bd8f6e829308dc034835f01e605541308c7f18fa3c6472e8ea70dce09c414d80571cfe07040c881b51d262c6412881490009094602b81b3029a129c0bd85a50ab203b412883a307990a6e0b88432853343cc0508f0b04ae097c87190ff029a065c0ce8ffd1f6e054429f8057025203cc44340f5875a0e94204821a80df01bc07a826d04be435214bc26104b239d214ad0f502ee3be2147c18b026e0a02145c18b036614c4127427fa1e2095c783426782be10aa12ec41f049d093612690f521ae09dc77c42518b3e1674128424d849a094c1308eec84ab028c0d3859f0b3a059c20f842a84a314cc456424f8b4a000e1d38002849b3c3412b90e4848b2d1c3aa8b2a828f051c028423f833e39d211cce8b1d0e09ac746411d9e12047477440e58536484c00d80e4826304c411c423d852e2a0a11cc4d509a22332071c08109aa038a0f7c9fb03de07e451541f5860e4444032414f83ea197a025c04b029d08be122814e815b02b40a742278552053a111c28f029d082e105814e81bf037c0a740e581ca053a0b3c167029d08868db814e8027004c0a740838106053a02ac055029d02ae055814e818303040a740fb81f6053a0a5c14b029d0856200814e84270c940a7405b80b6053a104c209029d081e133814e840b081c0a74201849a053a0ffc3d7029d07ae175814e831f063c0a741e9869a053a0f3c395029d077e7c1814e83b336340a741d78fe2053a0eacf13029d0736792814e838741540a741c1a0a6053a0dfd201029d06e68a9814e836f17840a741b38bbe053a0d4c56d029d069e2b9814e834b171c0a7418b8b62053a0c1c7cb029d05f62e5814e82f7145c0a741718a12053a0b6c7cf029d055e2f4814e82ab179c0a7414d8bc6053a09ec5b5029d04de2d9814e826716dc0124119823204cc781826b1e1504ce13b826d21fd04668718eeb02ee4372062c25904c23c0a051c579029d021638d814e800702ec050814f010a000c2bc815f0176179c1d78119018a028c204803d0f26023c6378c4b04f603b2051c06d0f32028a062c14f02320214001857902be02ec2f383af0a2e0314028808f189607e40994119829e179c2c79201029e0214001857902be02ec0c283fd007a024c62540e98a22053a042c14f0006))) (q (q (ReplayFast.packedGroup 6 0x69c01e80bb01461dec12588c1007e012c07b8c928097077c166804b012d013e0088cd5034e00f41e2830d002702ec0d3801f1092070c05780390022002401e80a307ba0304043837306da354c0af83b506220b348288013012d007e01c801119aa00240d3803d0176028c00f800f0ef601bc1e2804f00f60c34060809080f701ec7f381631d1501ee03d825f04da3f92027c067059a013c04981a100f5013e0cd804e803f070c057816d0072004466a8009034e00f405d80a306be023c3bd923302de077c16683c5003e024c18683dd0afd024e7ba825f1cd1023e05d80a306be05b401c80110012069c01e806300ae1514937808d8f2a02340608213046902360af91bf078e2bda025c0171812016c0eb804b1a3213fc2a7404f8a96065473940398176028200fc0ed04de0ff2008c0bb0142004200ec0ed07fa09bc11d401181be00240b680bb034e028c07d80ad003a057c02f813702ae05f40c4900107920a8c0dc808f098900260b680ad081a013c1e483012292069c00481890062013c1e4839f0742007405d821d00220dbc3bd84108023013c1e48009003a069c018821d015a05b4206830101be0a8c0c483c50146057c05d80a101c200f41b58fc9045640e40c3812500721e1c6048717000e02dc14881390126397c0088e7b1ce6393c73f8e710e6619343428225014a007a01cc009034e06241b580df014600740af80bb02da0284070803d0f2a023401c404f801205b40d3840920020f840c44039817603ac0cf819d017a03f200ec16d034e02ac25c8188801302ec050816d014602ec01e80f903d210340568003029a06cc215810f035607340608009009e2a4c00e8cbd090a00cc1178039099a0a0c00381db22be1b54157410f82da00f40f48cd5005f00bc0f0810d83da2c32017c02f145103e61ef903f081202841e3826681d710ac0708291034639dc73882531ce503860018565022902de05b8319028203aa067c78d01ed018e0318034811b00c40c4836b223e1e52042c0cf010a42ec0bb90bc810b098412f90c280c7018c16681930342097c7ee40819d1a09647454063806a033c16681951d1a09647444005834e001201ac113021e3ea412f8fb0800b028c086829f01022b6c01a879101c20234047800500a2021403140058146020407c8121011a070401a838d0f22043414f8adb01260524089808500090236040810d053e028c0a1808c806b050c051810d053e020401a808d85020a3c0d2820100f202ca01ac0a3021a0a7c04080f902422b6c0e0808d010a00d2046c05119d60014089810f03463e52042c18301f604dc0ff84c50062089a01ac08115b603e40518121021a050c14f805f025206dc100808500b601e401a817300620d641f3808d083d04a60f4805e8167014c257926f0166181426b410d8146020408680f902422b6c09487910306081402fc051012e017602e805e8253028c040810d01f604a2047c227116e023a094c1a509c104861af815102b20f3c09d411d8b4a046e45681fb0f29043e089829702ee3e9a086c619054a15940eb841f026e050c26e410783d603e2062c0c521fe3c2c12f90f281ff09145a740f9834e03e404080a30a6a10cc81b808481f302040518053050249bc302841f0286069c07c84bb02fa062207cc1ad031102063ed80a3001e18642b2841f0102050c0094081801e158414f80f9109215940408d1d01fe041c04b81830e5a1c94057892904fa0a14144892506ba0ef41f39163096e0e4a07fc0ff0126014207fc00f0ac203fc00788491d663bec12381ce81ff003c2b08849053e3bfc22280f9136e000468e86010232028c02887910f163c1408e87a101fe0e3c0f7815b048625f472b40ff9dc202042b0916318c204ac64f852b1cae06d45a740f9801e158407c81890f220e3c07f4107820e31bc1358c62820f05dc1368de081ff040409e814e81f3003c2b08269001e15840518619083e15940a18013039e0204094812b033e0142078c23902f209dc0bb8fe680f701ec74340bd817a3b32073c25f04c23fda070c0e7052a038412f8f0c81cf440487782611e09038612c8294819f3b4476782591da5023e018817d02ad01fe067807f046609ac85e407fa16609648574075826e055a02fc23f1da101760ce81a31f25004608f819f1cf9001e02f807f002201740038aab1812014c042400780be0384078825f00ea023c708801100ba14c400380e680eb03c40c5805f01c2097c008805d00fe04049198fb31c22001c0db8075038246e47a940f181c201fc008805f00ba001c6ff92330a623eac0ce80e78026014203ac05324aa302403a84ba81c301fc070878d1e290386070801100be31cc03f805d000e039c3db80e1026e017c2ca815681cf014c604807500250386008805f00ba01fc0518aaa80ff017c008807f1de63bf412c8f0680ff01fc0bb825f21e101fe87d826121d5017e008805f00fe09c407080e281bb05340d980dc81c305340d98007033a038406ecf6f0a7e12d425380dd049d03867da82611f5501fe03f801100be038c0d1879304c5034e0178a12813701440bd813280ff18cc240805f02aa48cc0518793038210c41af809b02f605bc01e81331eb23eec08783fc80d718cc0b8843080c700f4099405f98e6001c0d9814d02e2014407c8f0700be13343c985a504aa) (ReplayFast.packedGroup 6 0x6640e74009804e008c00e800d00a2002405d81a7014600cc016821b004a007a016c051078a05ac0b48077005a039426a91bb021608c200fc0330046003400f8050806700cc3bb8100806700cc04580370176008c0088051003a073c0cd8097013900de05d81a7001a21240118373004e007402880090146048c0f2860d034a06b40e884dd06b62b32019c183037d009e05d80030285008e05d800d01c215a4002401d801a014405d81a701460074011853b1182006401980270356324c02340338006349c1368c4e803302ec0d3800d10921dec1b988c10a76014400480a3027a0534649803700320b32013c0230f1a06940ab8025801a02ec0d3853b00a210ac26580e90065008e0068051002202ec01c80f1003f055421580f5000605340d98155034e028c265829b02ce04b482880cc803b02ec0d3800d109200447ed8fd1003a091c7f4401d834e014429d80da801b02ec008801d001a007c050807a803f014400481a70046009400f81f702d2084200fc041004a007c3bd801d00a200440518049004e0114272815e8093069c1e24041834e010405d80a3186a030c61640418082011600f80bb00120044028800d0ef600e4033806f0336152c00c8eee808301440b4801d04ea02ec051803f1701009600f878d001a014405d81a70146081c1e281691702009401fc0c316f9009600f878d001a081c02881a7078a05a400e8b7d00221dec0d383c50f1a081c0518169170205ac05d85ad004a2da2013c0270a9642bc0ca8f9c804f42dc0ca8fa4804b14743368373063e0094297886d10b2009c2478126804f019c037819b0a960112012c135024d008e0d383c5003a008c004805102d605f406c8bf480470144004802302d22dca011c009034e303a00fc011001a003c00e80bb00fe00940248051033203bc00f8183012d007e00780fb159a0882006c01d00a2004405d800d003e00e4011402580a2067c0fe4023828a008c0d181171d0d008e7ee82611d09007e0068051003a004405d8039003e3f747ed8257038d007e0aa80110012068c7438025014d00360748009034e0f140aa801d00a202ec0c88199032e00343bd801f0046152c06580271f21008e0aa8009219a009c7cd401f9d9e152c76d400d80a2065c0cc819101d2055400e8011001202ec00f8023001a009e0d383c502d232fc0138071237607ac06b402380463e42013c1a7078a05ac0b48cbf00e246ec5b440239f2a094c7c7401f80a202c406581991fda094c7ff401d804600740018051001202ec0d3821b01d2007c01380338a8e059a013c1a70146009a00fc00900a2086c0d380a3003e009e2679121192601942424023803a00e4004815500a20044011819f03463a04738802587ea028c0208c0c8047007401c8051017600440118787023e002414880a3019214ac60681f91509008e075819d033e003200fc003029a06cc0aa81a70146046c127401d8176028405d8011001e1e340448067003e0074041401f80a2002405d81a70146017c00f81eb02fe027c1fa820d040e2dca00fc5350312081c8c0401d8022003c32b80bb0012019c3c687870ef6014400e8019012e040435c858b0431007605d8011001e1e34044806700a2002402e813507ea19b402880bb0146301c60680cf041e025200cc38104e607c200ac0811d11004e0738ff102ee3fba008c0150176069c051801301ba004400c817100a207142154019800605340d9803124de10cc30284a709ad00460098003029a06cc0aa80150176069c051801107ce074c4658019003a129c08e401d8006133c08440198176028c0354011802602ec051806b0176004c0d98019002a037405180f3038208dc008835f0012069c00e801f0a6a074c215805900aa014200fc013029a055405d81a7014649bc88f84330f2a129c11a82d3245e07cc66f401da22e46ec18e81e70752016429a8c6d11b20bf40398110803301340c640138176004c0be801d0032041c91740198146069c05d80150026007c00c817d003a00441af80090046013429a808503a60ea41cf833b00e5008e05181a70176004c00c8143002249bc21981ff00b604dc0be84af06260fac8f18204803f05f40a1835f00ae15143ec926f206e181400f8fcb0975007e09b8495031e0e7c68381d502bd0066009817d003a02ec00c401d8176028c3c68075155500660be83e7000a074a009c0a30176004c00c926f0c0a08540a18015034e00743bb81b7003e008c04c805b002202ec05180191812031488f81a7002a050c10a926f0c0a007c1a48023027a12bc0598033024e018c18f837f0049007e00c813d110e149c25d401d81ee004a00cc05300ae070200ac1ab035a004e004814e8023004c00881a7014602ec1528015002e48b460490370f2a0b0c13d40158022069c05180bb054a04dc460844f22ba183430081d7004e09e426e806d059e06f2009c0bb01460d7c0d3825b109202fa008c1a7014602ec152877703d1002605d81a7014600f40b680090022335401c81c3015e007c424803f010e0d7c152804b03be00543ca8341002604bc00e8665002e40dc0278ce504f500561528137245a447c31e915d00360b3c0eb8061002a0062043c03f0072004400480bb009e03c2025c03f003e05b405d81a701460d7c13c8545011900fe00f81c3015e05b401c80110012)) (q (ReplayFast.packedGroup 5 0x82a002c00100121e4c05d80048017004c00a400780a2000e09b800100121e4408040018012001c005800101c213548dd817100a203a4051814d000606ac1a880d1053604b41648485072207d2003c0010176038426a91bb02e2014407480a10d56001c1cd81e10075002e05181a7017606cc0a68001001605c400880290142003414d812d002e038426a91bb00060142008c0bb029a000405181a7014205c40d9800b001a0a6c07084d52376014457d80210022000c00bc35101aa0702008c1a7014602ec0a68001001205c40d9800b02ba05841c88064801b06c40d581af028e324c015400b81d2132c0b8801b002e2bec227824f0c02182c5c1854d0d51000605d80a1001600040718011001a028c05d80f30382031a006c0090176069c051838f001a3352008c0bb014603cc0e0814f007a05c4001c02f029d00060058019029a06cc00487910f161dfc3c980bb034e028c1268003078a0d440e0812700220e840348001003a00c4054824f083e06ec03c82011919000e00487930f2202ec1268011001606cc004878b0efe1e4c05d81a7014601a4001814f053a00941c683e703a60d8408180231f123ea41248e72804b0f1400f8025004604fc01381f916721d54593402794561d5450d40238046095c1308fa0804b00947d48e7304ee3e72012c19d1dea14ac76f401f82a607b407f400380121dfc3c980bb00d2002c001814d0366069c1c783c5004a007600e81dd003e0644739402583121f5c1f080b4804739dc1298e70803300240d381ad0356053c01e838f03124632005c0090f221e4c05d80a300320934008800b0356086c1c8815e801700243bf87930176069c3c88019049a004403483c500460074005801e804700240d380a300460e3427791630002324a011c15f090a00048f2400b834e00243c98791017600641268011078a028c0cb81691de23b7c005838f03d60e340af800101ae2e040bd803e8017059400487930f2202ec00c824d034e0f140d980a302d600941c8800b0046031a005c33300ca02e464980430fde002a012c1a700120f140b5816902ca02ec051839302be33545c0802301860412011c0030176069c0bd911118061b9c00384a9082e059a00fcff11d1209dc7f2401d8a96051413082531d0d006624180dc802300f404d400d829a06cc29a818924de10cc0d68605094e0972004c00902e20024006878d03d1003605d81a70022003400788490012028c4928b0504ca124c111400d801a01dc00480710401003605d9213001204dc00891848013004405d8051001a008c00e8009029a006400f807724ea0664028819103963e541358f8e803f) (q (ReplayFast.packedGroup 2 0x28c01c8003054a1f6400280350322002a003c0bb014202ec004877f00021e4c08c800f0f22069c051800501e200340038191034a04040f4813d078a05a4008814f047a0a740e981d107ce01f426f801f0256030c1208eed1dce39543d081ee8023335408680d2801b00243c98001017600140788791032e) (ReplayFast.packedGroup 0 0x121e441058007000200243c980bb034e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok31258 : (runProg 6 (evenMask 217) (s31258,get4 s31258 0) p31258).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H4_R1_H3_R1.H1 := by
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
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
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
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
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
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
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
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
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
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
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
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z325 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z355 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z358 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z361 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z362 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z367 := (m.upC 7 0 [5, 15, 23] (by decide))
  have Z368 := (m.upC 7 0 [5, 15, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z370 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z371 := (m.upC 7 0 [3, 15, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z373 := (m.upC 7 0 [15, 23, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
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
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z537 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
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
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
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
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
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
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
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
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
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
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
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
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1171 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1179 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1207 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1211 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1213 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1217 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1220 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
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
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1310 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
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
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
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
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1427 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1443 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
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
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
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
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1624 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1625 := (m.upC 31 0 [27, 15, 63] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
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
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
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
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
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
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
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
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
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
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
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
  have Z2455 := (m.upC 47 0 [39, 63, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2498 := (m.upC 48 0 [50, 16] (by decide))
  have Z2499 := (m.upC 48 0 [52, 56] (by decide))
  have Z2500 := (m.upC 48 0 [52, 32] (by decide))
  have Z2502 := (m.upC 48 0 [56, 32] (by decide))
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
  have Z2527 := (m.upC 49 0 [48, 53, 57] (by decide))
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
  have Z2638 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2644 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2758 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2760 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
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
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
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
  have Z2857 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2858 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2859 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2860 := (m.upC 55 0 [63, 39, 23] (by decide))
  have Z2863 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2875 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2880 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2881 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2882 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2884 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2885 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2969 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3020 := (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))
  have Z3021 := (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3030 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3034 := (m.upC 58 1 [59, 50, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3079 := (m.upC 59 1 [58, 57, 63] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3081 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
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
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3216 := (m.upC 62 0 [63, 58, 54] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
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
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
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
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3958 := (m.poolC true [55] [16, 32] 0 1 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3979 := (m.poolC true [7, 13] [32] 0 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 14] [16] 1 0 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3991 := (m.poolC true [7, 21] [32] 0 0 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4015 := (m.poolC true [7, 37] [32] 0 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4027 := (m.poolC true [7, 42] [32] 0 0 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4043 := (m.poolC true [7, 61] [32] 0 0 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4051 := (m.poolC true [11, 13] [32] 0 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4066 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4071 := (m.poolC true [11, 25] [32] 0 0 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4075 := (m.poolC true [11, 26] [32] 0 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4087 := (m.poolC true [11, 37] [32] 0 0 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4099 := (m.poolC true [11, 42] [32] 0 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4102 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4113 := (m.poolC true [11, 61] [16] 0 0 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4115 := (m.poolC true [11, 61] [32] 0 0 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4117 := (m.poolC true [11, 62] [16] 0 0 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4167 := (m.poolC true [13, 42] [32] 0 0 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4183 := (m.poolC true [13, 61] [32] 0 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4187 := (m.poolC true [13, 62] [32] 0 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4203 := (m.poolC true [14, 25] [32] 0 0 (by decide))
  have Z4207 := (m.poolC true [14, 26] [32] 0 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4213 := (m.poolC true [14, 35] [16] 0 0 (by decide))
  have Z4215 := (m.poolC true [14, 35] [32] 0 0 (by decide))
  have Z4219 := (m.poolC true [14, 37] [32] 0 0 (by decide))
  have Z4220 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4333 := (m.poolC true [21, 37] [16] 0 0 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4396 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4446 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4486 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4547 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4553 := (m.poolC true [35, 37] [16] 0 0 (by decide))
  have Z4554 := (m.poolC true [35, 37] [16] 1 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4583 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4593 := (m.poolC true [37, 41] [16] 0 0 (by decide))
  have Z4599 := (m.poolC true [37, 42] [32] 0 0 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4605 := (m.poolC true [37, 55] [16] 0 0 (by decide))
  have Z4608 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4615 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4618 := (m.poolC true [37, 62] [16] 1 0 (by decide))
  have Z4619 := (m.poolC true [37, 62] [32] 0 0 (by decide))
  have Z4650 := (m.poolC true [41, 42] [16] 1 0 (by decide))
  have Z4667 := (m.poolC true [41, 61] [32] 0 0 (by decide))
  have Z4668 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4670 := (m.poolC true [41, 62] [16] 1 0 (by decide))
  have Z4680 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4687 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4703 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4713 := (m.poolC true [55, 61] [16] 0 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4715 := (m.poolC true [55, 61] [32] 0 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [32] 0 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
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
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [60] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 10] [12] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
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
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 6] [60] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 10] [12] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 10] [60] 0 1 (by decide))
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
  have Z6090 := (m.poolC false [5, 57] [12] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [60] 0 1 (by decide))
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
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6140 := (m.poolC false [6, 39] [60] 0 1 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6152 := (m.poolC false [6, 53] [60] 0 1 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 57] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6170 := (m.poolC false [9, 10] [12] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6180 := (m.poolC false [9, 17] [60] 0 1 (by decide))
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
  have Z6202 := (m.poolC false [9, 39] [12] 1 0 (by decide))
  have Z6204 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [9, 53] [12] 1 0 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6218 := (m.poolC false [9, 54] [12] 1 0 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6226 := (m.poolC false [9, 58] [12] 1 0 (by decide))
  have Z6228 := (m.poolC false [9, 58] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6240 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6246 := (m.poolC false [10, 23] [12] 1 0 (by decide))
  have Z6248 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6250 := (m.poolC false [10, 27] [12] 1 0 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6258 := (m.poolC false [10, 34] [12] 1 0 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6274 := (m.poolC false [10, 53] [12] 1 0 (by decide))
  have Z6276 := (m.poolC false [10, 53] [60] 0 1 (by decide))
  have Z6278 := (m.poolC false [10, 54] [12] 1 0 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6349 := (m.poolC false [17, 18] [12] 0 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 39] [12] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6388 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 58] [12] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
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
  have Z6446 := (m.poolC false [18, 63] [12] 1 0 (by decide))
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
  have Z6473 := (m.poolC false [23, 53] [12] 0 0 (by decide))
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
  have Z6558 := (m.poolC false [33, 57] [12] 1 0 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 58] [12] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 63] [12] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 53] [12] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 54] [12] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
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
  have Z6654 := (m.poolC false [51, 53] [12] 1 0 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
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
  have Z6688 := (m.poolC false [53, 63] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [54, 63] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 63] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 63] [60] 0 1 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 58] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 58] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 10, 53] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 10, 58] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 63] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 58] [] 0 0 (by decide))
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
  have Z6826 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 27, 58] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 58] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 58, 63] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 10, 53] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 27, 58] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 33, 58] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 34, 58] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 51, 58] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [10, 17, 53] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 63] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 23, 58] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 27, 58] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [10, 33, 53] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 63] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [10, 34, 53] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [10, 39, 53] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [10, 51, 53] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [10, 51, 58] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [10, 53, 63] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 58] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 58] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 57, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 58] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 34, 57] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 53, 58] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 58, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [27, 33, 58] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 58, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 58] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 51, 58] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 58] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 58, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 51, 58] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 53, 58] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  intro h16 h20 h62 h72 h76 h80 h84 h103 h108 h124 h126
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u62 := negOk (f:=f) (i:=62) (fun eq => h62 ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u29 := Z1466
  have u93 := Z1467
  have u39 := (R u103 Z1977 103)
  have u44 := (R u108 Z2242 108)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u60 := (R u124 Z3052 124)
  have good : Claims4 f s31258 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3388,Z7390,(R u1 Z3 1)⟩,⟨(R u16 Z803 16),(R (R Z4738 u72 72) u76 76),(R u16 Z803 16),(R u16 Z803 16)⟩,⟨Z1647,(R (R Z5700 u62 62) u126 126),Z1647,Z1647⟩,⟨(R u113 Z2506 113),Z6586,(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨(R u65 Z129 65),Z3767,Z7622,(R u65 Z129 65)⟩,⟨Z1132,(R Z4872 u72 72),Z1132,Z1132⟩,⟨Z1856,Z6026,Z1856,Z1856⟩,⟨(R Z2677 u84 84),Z6763,(R Z2677 u84 84),(R Z2677 u84 84)⟩⟩,⟨⟨Z357,(R Z4032 u72 72),Z7807,Z357⟩,⟨(R (R Z1250 u72 72) u84 84),(R (R (R Z5056 u62 62) u76 76) u126 126),(R (R Z1250 u72 72) u84 84),(R (R Z1250 u72 72) u84 84)⟩,⟨(R Z2053 u39 39),Z6204,(R Z2053 u39 39),(R Z2053 u39 39)⟩,⟨Z2867,Z6860,Z2867,Z2867⟩⟩,⟨⟨Z556,Z4348,Z556,Z556⟩,⟨Z1419,(R (R Z5296 u62 62) u126 126),Z1419,Z1419⟩,⟨(R u45 Z2297 45),Z6436,(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨(R u124 Z3089 124),Z7205,(R u124 Z3089 124),(R u124 Z3089 124)⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),Z3506,Z7507,(R u65 Z24 65)⟩,⟨(R Z932 u84 84),(R Z4759 u72 72),(R Z932 u84 84),(R Z932 u84 84)⟩,⟨Z1712,(R (R Z5777 u62 62) u126 126),Z1712,Z1712⟩,⟨(R u49 Z2523 49),Z6628,(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨(R (R (R Z193 u72 72) u76 76) u84 84),Z3821,Z7673,(R (R (R Z193 u72 72) u76 76) u84 84)⟩,⟨Z1154,(R Z4911 u76 76),Z1154,Z1154⟩,⟨Z1943,Z6064,Z1943,Z1943⟩,⟨Z2773,Z6798,Z2773,Z2773⟩⟩,⟨⟨(R u16 Z373 16),(R Z4084 u76 76),(R u16 Z373 16),(R u16 Z373 16)⟩,⟨Z1321,Z5118,Z1321,Z1321⟩,⟨(R u109 Z2121 109),Z6256,(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨Z2885,Z6909,Z2885,Z2885⟩⟩,⟨⟨Z579,(R (R Z4462 u62 62) u126 126),Z579,Z579⟩,⟨(R u93 Z1485 93),Z5460,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u109 Z2325 109),Z6473,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3216,Z7251,Z3216,Z3216⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3633,Z7530,(R u1 Z42 1)⟩,⟨(R u20 Z995 20),(R Z4803 u72 72),(R u20 Z995 20),(R u20 Z995 20)⟩,⟨(R Z1788 u39 39),Z5954,(R Z1788 u39 39),(R Z1788 u39 39)⟩,⟨(R u113 Z2558 113),Z6688,(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨Z270,Z3854,Z7704,Z270⟩,⟨Z1187,(R Z4975 u76 76),Z1187,Z1187⟩,⟨Z1972,Z6120,Z1972,Z1972⟩,⟨(R u103 Z2821 103),Z6820,(R u103 Z2821 103),(R u103 Z2821 103)⟩⟩,⟨⟨Z475,Z4148,Z475,Z475⟩,⟨Z1357,Z5160,Z1357,Z1357⟩,⟨(R u108 Z2178 108),Z6354,(R u108 Z2178 108),(R u108 Z2178 108)⟩,⟨(R (R Z2968 u60 60) u62 62),Z6973,(R (R Z2968 u60 60) u62 62),(R (R Z2968 u60 60) u62 62)⟩⟩,⟨⟨(R Z720 u80 80),(R (R Z4584 u62 62) u126 126),(R Z720 u80 80),(R Z720 u80 80)⟩,⟨(R u29 Z1505 29),Z5542,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u45 Z2394 45),Z6502,(R u45 Z2394 45),(R u45 Z2394 45)⟩,⟨(R u124 Z3295 124),Z7309,(R u124 Z3295 124),(R u124 Z3295 124)⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3689,Z7559,(R u1 Z90 1)⟩,⟨(R u29 Z1044 29),(R Z4837 u72 72),(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z1831,Z5990,Z1831,Z1831⟩,⟨(R u113 Z2613 113),Z6734,(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨Z314,(R Z3978 u72 72),Z7754,Z314⟩,⟨Z1211,(R Z5007 u76 76),Z1211,Z1211⟩,⟨(R u103 Z2024 103),Z6160,(R u103 Z2024 103),(R u103 Z2024 103)⟩,⟨Z2848,Z6840,Z2848,Z2848⟩⟩,⟨⟨(R Z509 u76 76),Z4210,(R Z509 u76 76),(R Z509 u76 76)⟩,⟨Z1394,Z5236,Z1394,Z1394⟩,⟨(R u108 Z2224 108),Z6400,(R u108 Z2224 108),(R u108 Z2224 108)⟩,⟨(R u124 Z3030 124),Z7084,(R u124 Z3030 124),(R u124 Z3030 124)⟩⟩,⟨⟨(R u16 Z782 16),(R (R Z4687 u62 62) u126 126),(R u16 Z782 16),(R u16 Z782 16)⟩,⟨(R u93 Z1582 93),Z5637,(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u108 Z2467 108),Z6548,(R u108 Z2467 108),(R u108 Z2467 108)⟩,⟨Z3326,Z7349,Z3326,Z3326⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3422,Z7491,(R u1 Z10 1)⟩,⟨(R u113 (R u65 Z872 65) 113),(R (R Z4742 u72 72) u76 76),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R Z1655 u80 80),Z5724,(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨(R u113 Z2510 113),Z6600,(R u113 Z2510 113),(R u113 Z2510 113)⟩⟩,⟨⟨(R u20 Z151 20),Z3793,Z7634,(R u20 Z151 20)⟩,⟨Z1136,(R Z4890 u72 72),Z1136,Z1136⟩,⟨(R u108 Z1861 108),Z6034,(R u108 Z1861 108),(R u108 Z1861 108)⟩,⟨(R u113 Z2720 113),Z6770,(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨(R u16 Z361 16),(R (R (R Z4044 u62 62) u72 72) u126 126),Z7835,(R u16 Z361 16)⟩,⟨(R u29 Z1255 29),Z5068,(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨(R u103 Z2058 103),Z6216,(R u103 Z2058 103),(R u103 Z2058 103)⟩,⟨Z2871,Z6871,Z2871,Z2871⟩⟩,⟨⟨(R Z561 u76 76),Z4356,(R Z561 u76 76),(R Z561 u76 76)⟩,⟨(R u20 Z1430 20),(R (R Z5305 u62 62) u126 126),(R u20 Z1430 20),(R u20 Z1430 20)⟩,⟨(R u109 Z2313 109),Z6446,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨(R u124 Z3093 124),Z7218,(R u124 Z3093 124),(R u124 Z3093 124)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3531,Z7511,(R u65 Z28 65)⟩,⟨Z962,(R (R (R Z4766 u62 62) u72 72) u126 126),Z962,Z962⟩,⟨Z1736,(R (R Z5788 u62 62) u126 126),Z1736,Z1736⟩,⟨(R u49 Z2528 49),Z6660,(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨(R u65 Z227 65),Z3827,Z7680,(R u65 Z227 65)⟩,⟨Z1170,(R (R (R Z4919 u62 62) u76 76) u126 126),Z1170,Z1170⟩,⟨Z1953,Z6072,Z1953,Z1953⟩,⟨Z2783,Z6805,Z2783,Z2783⟩⟩,⟨⟨(R u65 Z434 65),(R Z4100 u76 76),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1328,Z5129,Z1328,Z1328⟩,⟨Z2136,Z6270,Z2136,Z2136⟩,⟨Z2889,Z6947,Z2889,Z2889⟩⟩,⟨⟨(R u45 (R u29 Z634 29) 45),(R (R Z4506 u62 62) u126 126),(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨(R u93 Z1489 93),Z5476,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u45 Z2330 45),Z6478,(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨Z3242,Z7259,Z3242,Z3242⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3641,Z7537,(R u65 Z63 65)⟩,⟨(R u20 Z999 20),(R Z4812 u72 72),(R u20 Z999 20),(R u20 Z999 20)⟩,⟨Z1801,Z5962,Z1801,Z1801⟩,⟨(R u49 Z2578 49),Z6704,(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨Z290,Z3861,Z7722,Z290⟩,⟨Z1195,(R Z4981 u76 76),Z1195,Z1195⟩,⟨Z1976,Z6128,Z1976,Z1976⟩,⟨(R u103 Z2830 103),Z6826,(R u103 Z2830 103),(R u103 Z2830 103)⟩⟩,⟨⟨Z483,Z4164,Z483,Z483⟩,⟨Z1368,Z5173,Z1368,Z1368⟩,⟨Z2189,Z6362,Z2189,Z2189⟩,⟨(R u124 Z2976 124),Z6987,(R u124 Z2976 124),(R u124 Z2976 124)⟩⟩,⟨⟨(R u16 Z729 16),Z4604,(R u16 Z729 16),(R u16 Z729 16)⟩,⟨(R u93 Z1528 93),Z5571,(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u109 Z2411 109),Z6514,(R u109 Z2411 109),(R u109 Z2411 109)⟩,⟨Z3300,Z7314,Z3300,Z3300⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3708,Z7572,(R u1 Z100 1)⟩,⟨Z1095,(R (R (R Z4847 u62 62) u72 72) u126 126),Z1095,Z1095⟩,⟨(R Z1844 u44 44),Z5998,(R Z1844 u44 44),(R Z1844 u44 44)⟩,⟨(R u113 Z2617 113),Z6748,(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨(R Z325 u39 39),(R Z3984 u72 72),Z7770,(R Z325 u39 39)⟩,⟨Z1216,(R Z5015 u76 76),Z1216,Z1216⟩,⟨(R u103 Z2028 103),Z6180,(R u103 Z2028 103),(R u103 Z2028 103)⟩,⟨Z2852,Z6845,Z2852,Z2852⟩⟩,⟨⟨Z519,Z4219,Z519,Z519⟩,⟨Z1403,(R (R Z5256 u62 62) u126 126),Z1403,Z1403⟩,⟨Z2235,Z6408,Z2235,Z2235⟩,⟨(R u124 Z3035 124),Z7089,(R u124 Z3035 124),(R u124 Z3035 124)⟩⟩,⟨⟨(R u16 Z786 16),(R (R Z4713 u62 62) u126 126),(R u16 Z786 16),(R u16 Z786 16)⟩,⟨(R u93 Z1592 93),(R (R Z5648 u62 62) u126 126),(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R Z2485 u80 80),Z6556,(R Z2485 u80 80),(R Z2485 u80 80)⟩,⟨Z3351,Z7356,Z3351,Z3351⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3451,Z7496,(R u1 Z15 1)⟩,⟨(R u20 Z894 20),(R (R Z4750 u72 72) u76 76),(R u20 Z894 20),(R u20 Z894 20)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5743,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2514 113),Z6612,(R u113 Z2514 113),(R u113 Z2514 113)⟩⟩,⟨⟨(R u20 Z160 20),Z3810,Z7641,(R u20 Z160 20)⟩,⟨Z1141,(R Z4897 u72 72),Z1141,Z1141⟩,⟨Z1867,Z6046,Z1867,Z1867⟩,⟨(R Z2755 u62 62),Z6775,(R Z2755 u62 62),(R Z2755 u62 62)⟩⟩,⟨⟨Z365,(R Z4054 u76 76),Z365,Z365⟩,⟨(R u93 Z1292 93),Z5090,(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨(R u103 Z2064 103),Z6228,(R u103 Z2064 103),(R u103 Z2064 103)⟩,⟨Z2876,Z6875,Z2876,Z2876⟩⟩,⟨⟨(R u16 Z566 16),Z4378,(R u16 Z566 16),(R u16 Z566 16)⟩,⟨(R u124 Z1452 124),Z5420,(R u124 Z1452 124),(R u124 Z1452 124)⟩,⟨(R u109 Z2317 109),Z6454,(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨(R u124 (R u108 Z3097 108) 124),Z7239,(R u124 (R u108 Z3097 108) 124),(R u124 (R u108 Z3097 108) 124)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3575,Z7516,(R u65 Z32 65)⟩,⟨(R Z985 u84 84),(R Z4773 u72 72),(R Z985 u84 84),(R Z985 u84 84)⟩,⟨Z1759,(R (R Z5809 u62 62) u126 126),Z1759,Z1759⟩,⟨(R u113 Z2550 113),Z6670,(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨Z247,Z3843,Z7689,Z247⟩,⟨Z1175,(R Z4926 u76 76),Z1175,Z1175⟩,⟨Z1961,Z6084,Z1961,Z1961⟩,⟨Z2787,Z6809,Z2787,Z2787⟩⟩,⟨⟨(R u65 Z447 65),(R (R (R Z4115 u62 62) u76 76) u126 126),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1345,Z5141,Z1345,Z1345⟩,⟨(R u108 Z2164 108),Z6278,(R u108 Z2164 108),(R u108 Z2164 108)⟩,⟨Z2893,Z6951,Z2893,Z2893⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),(R (R Z4546 u62 62) u126 126),(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u93 Z1493 93),Z5516,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u109 Z2356 109),Z6486,(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨Z3260,Z7266,Z3260,Z3260⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3647,Z7542,(R u65 Z67 65)⟩,⟨(R u20 Z1003 20),(R Z4816 u72 72),(R u20 Z1003 20),(R u20 Z1003 20)⟩,⟨Z1818,Z5974,Z1818,Z1818⟩,⟨(R u49 Z2589 49),Z6719,(R u49 Z2589 49),(R u49 Z2589 49)⟩⟩,⟨⟨(R Z294 u72 72),Z3880,Z7735,(R Z294 u72 72)⟩,⟨Z1201,(R (R (R Z4989 u62 62) u76 76) u126 126),Z1201,Z1201⟩,⟨(R u103 Z2008 103),Z6136,(R u103 Z2008 103),(R u103 Z2008 103)⟩,⟨Z2840,Z6831,Z2840,Z2840⟩⟩,⟨⟨Z495,(R (R Z4182 u62 62) u126 126),Z495,Z495⟩,⟨Z1381,(R (R Z5181 u62 62) u126 126),Z1381,Z1381⟩,⟨(R Z2212 u44 44),Z6372,(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨Z2999,Z7010,Z2999,Z2999⟩⟩,⟨⟨(R Z772 u80 80),(R (R Z4616 u62 62) u126 126),(R Z772 u80 80),(R Z772 u80 80)⟩,⟨(R u93 Z1534 93),Z5601,(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R u109 Z2421 109),Z6524,(R u109 Z2421 109),(R u109 Z2421 109)⟩,⟨Z3310,Z7322,Z3310,Z3310⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3722,Z7582,(R u65 Z115 65)⟩,⟨Z1114,(R Z4854 u72 72),Z1114,Z1114⟩,⟨Z1848,Z6010,Z1848,Z1848⟩,⟨(R u20 Z2644 20),Z6754,(R u20 Z2644 20),(R u20 Z2644 20)⟩⟩,⟨⟨Z343,(R Z4006 u72 72),Z7782,Z343⟩,⟨(R u20 Z1220 20),(R (R (R Z5027 u62 62) u76 76) u126 126),(R u20 Z1220 20),(R u20 Z1220 20)⟩,⟨Z2042,Z6188,Z2042,Z2042⟩,⟨Z2856,Z6850,Z2856,Z2856⟩⟩,⟨⟨Z533,(R (R Z4247 u62 62) u126 126),Z533,Z533⟩,⟨Z1409,Z5264,Z1409,Z1409⟩,⟨(R u124 (R u108 Z2271 108) 124),Z6416,(R u124 (R u108 Z2271 108) 124),(R u124 (R u108 Z2271 108) 124)⟩,⟨(R u124 Z3080 124),Z7165,(R u124 Z3080 124),(R u124 Z3080 124)⟩⟩,⟨⟨(R u16 Z790 16),Z4720,(R u16 Z790 16),(R u16 Z790 16)⟩,⟨(R u16 Z1623 16),Z5656,(R u16 Z1623 16),(R u16 Z1623 16)⟩,⟨(R u49 Z2493 49),Z6564,(R u49 Z2493 49),(R u49 Z2493 49)⟩,⟨Z3372,Z7364,Z3372,Z3372⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3496,Z7502,(R u65 Z20 65)⟩,⟨Z928,(R Z4755 u72 72),Z928,Z928⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5757,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2518 113),Z6620,(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨(R (R Z189 u72 72) u76 76),Z3816,Z7659,(R (R Z189 u72 72) u76 76)⟩,⟨Z1145,(R Z4904 u76 76),Z1145,Z1145⟩,⟨Z1924,Z6056,Z1924,Z1924⟩,⟨(R Z2760 u62 62),Z6794,(R Z2760 u62 62),(R Z2760 u62 62)⟩⟩,⟨⟨Z369,(R Z4074 u76 76),Z369,Z369⟩,⟨Z1307,(R (R Z5100 u62 62) u126 126),Z1307,Z1307⟩,⟨Z2073,Z6246,Z2073,Z2073⟩,⟨Z2880,Z6883,Z2880,Z2880⟩⟩,⟨⟨(R u16 Z571 16),(R (R Z4414 u62 62) u126 126),(R u16 Z571 16),(R u16 Z571 16)⟩,⟨(R u29 Z1474 29),(R (R Z5441 u62 62) u126 126),(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R u109 Z2321 109),Z6462,(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨(R u109 (R u93 Z3147 93) 109),Z7245,(R u109 (R u93 Z3147 93) 109),(R u109 (R u93 Z3147 93) 109)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3593,Z7523,(R u1 Z37 1)⟩,⟨(R u20 Z991 20),(R Z4780 u72 72),(R u20 Z991 20),(R u20 Z991 20)⟩,⟨Z1763,(R (R Z5858 u62 62) u126 126),Z1763,Z1763⟩,⟨(R u113 Z2554 113),Z6678,(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨Z263,Z3849,Z7696,Z263⟩,⟨Z1181,(R Z4957 u76 76),Z1181,Z1181⟩,⟨Z1967,Z6100,Z1967,Z1967⟩,⟨(R u103 Z2816 103),Z6814,(R u103 Z2816 103),(R u103 Z2816 103)⟩⟩,⟨⟨Z465,Z4123,Z465,Z465⟩,⟨Z1353,Z5147,Z1353,Z1353⟩,⟨(R u108 Z2173 108),Z6292,(R u108 Z2173 108),(R u108 Z2173 108)⟩,⟨(R u113 Z2934 113),Z6961,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨Z714,Z4554,Z714,Z714⟩,⟨(R u93 Z1497 93),Z5533,(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u109 Z2362 109),Z6494,(R u109 Z2362 109),(R u109 Z2362 109)⟩,⟨Z3272,Z7285,Z3272,Z3272⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3656,Z7552,(R u65 Z71 65)⟩,⟨(R u20 Z1007 20),(R Z4825 u72 72),(R u20 Z1007 20),(R u20 Z1007 20)⟩,⟨Z1824,Z5982,Z1824,Z1824⟩,⟨(R u113 Z2603 113),Z6725,(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨Z298,Z3885,Z7742,Z298⟩,⟨(R u20 Z1207 20),(R (R (R Z5000 u62 62) u76 76) u126 126),(R u20 Z1207 20),(R u20 Z1207 20)⟩,⟨(R u103 Z2013 103),Z6150,(R u103 Z2013 103),(R u103 Z2013 103)⟩,⟨Z2844,Z6836,Z2844,Z2844⟩⟩,⟨⟨Z505,Z4196,Z505,Z505⟩,⟨Z1385,Z5213,Z1385,Z1385⟩,⟨(R u108 Z2219 108),Z6386,(R u108 Z2219 108),(R u108 Z2219 108)⟩,⟨(R Z3021 u60 60),Z7030,(R Z3021 u60 60),(R Z3021 u60 60)⟩⟩,⟨⟨(R u16 Z778 16),(R (R Z4667 u62 62) u126 126),(R u16 Z778 16),(R u16 Z778 16)⟩,⟨(R u29 Z1568 29),Z5618,(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨Z2435,Z6536,Z2435,Z2435⟩,⟨Z3319,Z7342,Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3756,Z7592,(R u65 Z125 65)⟩,⟨Z1122,(R Z4861 u72 72),Z1122,Z1122⟩,⟨(R u108 Z1852 108),Z6018,(R u108 Z1852 108),(R u108 Z1852 108)⟩,⟨Z2660,Z6759,Z2660,Z2660⟩⟩,⟨⟨(R Z347 u72 72),(R Z4016 u72 72),Z7796,(R Z347 u72 72)⟩,⟨Z1236,(R (R (R Z5045 u62 62) u76 76) u126 126),Z1236,Z1236⟩,⟨Z2049,Z6196,Z2049,Z2049⟩,⟨Z2860,Z6855,Z2860,Z2860⟩⟩,⟨⟨Z538,Z4326,Z538,Z538⟩,⟨Z1413,Z5279,Z1413,Z1413⟩,⟨(R u124 (R u108 Z2280 108) 124),Z6428,(R u124 (R u108 Z2280 108) 124),(R u124 (R u108 Z2280 108) 124)⟩,⟨(R u124 Z3085 124),Z7183,(R u124 Z3085 124),(R u124 Z3085 124)⟩⟩,⟨⟨(R u16 Z794 16),(R (R Z4733 u72 72) u76 76),(R u16 Z794 16),(R u16 Z794 16)⟩,⟨Z1637,(R (R Z5670 u62 62) u126 126),Z1637,Z1637⟩,⟨(R u49 Z2499 49),Z6578,(R u49 Z2499 49),(R u49 Z2499 49)⟩,⟨Z3382,Z7372,Z3382,Z3382⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3395,Z7391,(R u1 Z4 1)⟩,⟨(R u49 (R u1 Z840 1) 49),(R (R Z4739 u72 72) u76 76),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1650,(R (R Z5703 u62 62) u126 126),Z1650,Z1650⟩,⟨(R u113 Z2507 113),Z6588,(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨(R u65 Z130 65),Z3769,Z7625,(R u65 Z130 65)⟩,⟨Z1133,(R (R (R Z4874 u62 62) u72 72) u126 126),Z1133,Z1133⟩,⟨Z1857,Z6028,Z1857,Z1857⟩,⟨Z2681,Z6766,Z2681,Z2681⟩⟩,⟨⟨(R u16 Z358 16),(R Z4036 u72 72),Z7808,(R u16 Z358 16)⟩,⟨(R Z1251 u72 72),Z5061,(R Z1251 u72 72),(R Z1251 u72 72)⟩,⟨(R Z2055 u39 39),Z6210,(R Z2055 u39 39),(R Z2055 u39 39)⟩,⟨Z2868,Z6861,Z2868,Z2868⟩⟩,⟨⟨Z557,Z4350,Z557,Z557⟩,⟨(R u20 Z1421 20),Z5298,(R u20 Z1421 20),(R u20 Z1421 20)⟩,⟨(R u45 Z2303 45),Z6438,(R u45 Z2303 45),(R u45 Z2303 45)⟩,⟨(R u124 (R u108 Z3090 108) 124),Z7206,(R u124 (R u108 Z3090 108) 124),(R u124 (R u108 Z3090 108) 124)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3527,Z7508,(R u65 Z25 65)⟩,⟨(R Z933 u84 84),(R Z4761 u72 72),(R Z933 u84 84),(R Z933 u84 84)⟩,⟨Z1723,(R (R Z5781 u62 62) u126 126),Z1723,Z1723⟩,⟨(R u49 Z2524 49),Z6654,(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨Z194,Z3823,Z7674,Z194⟩,⟨Z1155,(R Z4914 u76 76),Z1155,Z1155⟩,⟨Z1946,Z6066,Z1946,Z1946⟩,⟨Z2776,Z6800,Z2776,Z2776⟩⟩,⟨⟨Z376,(R Z4087 u76 76),Z376,Z376⟩,⟨Z1322,Z5122,Z1322,Z1322⟩,⟨(R u109 Z2122 109),Z6258,(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨Z2886,Z6912,Z2886,Z2886⟩⟩,⟨⟨(R u16 Z582 16),Z4466,(R u16 Z582 16),(R u16 Z582 16)⟩,⟨(R u93 Z1486 93),Z5464,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u109 Z2326 109),Z6474,(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3234,Z7252,Z3234,Z3234⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3635,Z7531,(R u1 Z44 1)⟩,⟨(R u20 Z996 20),(R Z4804 u72 72),(R u20 Z996 20),(R u20 Z996 20)⟩,⟨Z1789,Z5956,Z1789,Z1789⟩,⟨Z2575,Z6692,Z2575,Z2575⟩⟩,⟨⟨Z273,Z3855,Z7706,Z273⟩,⟨Z1190,(R (R (R Z4977 u62 62) u76 76) u126 126),Z1190,Z1190⟩,⟨Z1973,Z6122,Z1973,Z1973⟩,⟨Z2822,Z6821,Z2822,Z2822⟩⟩,⟨⟨Z476,Z4152,Z476,Z476⟩,⟨Z1358,Z5161,Z1358,Z1358⟩,⟨Z2180,Z6356,Z2180,Z2180⟩,⟨(R (R Z2969 u60 60) u62 62),Z6974,(R (R Z2969 u60 60) u62 62),(R (R Z2969 u60 60) u62 62)⟩⟩,⟨⟨(R Z721 u80 80),Z4588,(R Z721 u80 80),(R Z721 u80 80)⟩,⟨(R u29 Z1506 29),Z5544,(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u45 Z2395 45),Z6504,(R u45 Z2395 45),(R u45 Z2395 45)⟩,⟨(R u124 Z3296 124),Z7310,(R u124 Z3296 124),(R u124 Z3296 124)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3690,Z7560,(R u1 Z91 1)⟩,⟨(R u93 Z1070 93),(R Z4838 u72 72),(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1834,Z5992,Z1834,Z1834⟩,⟨(R u113 Z2614 113),Z6735,(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨Z321,(R Z3979 u72 72),Z7757,Z321⟩,⟨(R u20 Z1212 20),(R Z5008 u76 76),(R u20 Z1212 20),(R u20 Z1212 20)⟩,⟨(R u103 Z2025 103),Z6168,(R u103 Z2025 103),(R u103 Z2025 103)⟩,⟨Z2849,Z6842,Z2849,Z2849⟩⟩,⟨⟨(R Z511 u76 76),Z4212,(R Z511 u76 76),(R Z511 u76 76)⟩,⟨Z1395,(R (R Z5245 u62 62) u126 126),Z1395,Z1395⟩,⟨(R u108 Z2225 108),Z6402,(R u108 Z2225 108),(R u108 Z2225 108)⟩,⟨(R u124 Z3031 124),Z7085,(R u124 Z3031 124),(R u124 Z3031 124)⟩⟩,⟨⟨(R u16 Z783 16),(R (R Z4702 u62 62) u126 126),(R u16 Z783 16),(R u16 Z783 16)⟩,⟨(R u93 Z1583 93),Z5643,(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨(R u108 Z2472 108),Z6550,(R u108 Z2472 108),(R u108 Z2472 108)⟩,⟨Z3327,Z7351,Z3327,Z3327⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3427,Z7492,(R u1 Z12 1)⟩,⟨(R u113 (R u65 Z875 65) 113),(R (R Z4746 u72 72) u76 76),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R Z1656 u80 80),Z5734,(R Z1656 u80 80),(R Z1656 u80 80)⟩,⟨(R u113 Z2511 113),Z6606,(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨(R u20 Z153 20),Z3794,Z7635,(R u20 Z153 20)⟩,⟨Z1137,(R (R (R Z4892 u62 62) u72 72) u126 126),Z1137,Z1137⟩,⟨(R u108 Z1862 108),Z6036,(R u108 Z1862 108),(R u108 Z1862 108)⟩,⟨Z2731,Z6771,Z2731,Z2731⟩⟩,⟨⟨(R u16 Z362 16),(R Z4050 u76 76),Z7844,(R u16 Z362 16)⟩,⟨(R u93 Z1281 93),Z5069,(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨(R u103 Z2059 103),Z6218,(R u103 Z2059 103),(R u103 Z2059 103)⟩,⟨Z2872,Z6872,Z2872,Z2872⟩⟩,⟨⟨(R Z562 u76 76),(R (R Z4362 u62 62) u126 126),(R Z562 u76 76),(R Z562 u76 76)⟩,⟨Z1440,(R (R Z5308 u62 62) u126 126),Z1440,Z1440⟩,⟨(R u109 Z2314 109),Z6448,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨(R u124 (R u108 Z3094 108) 124),Z7227,(R u124 (R u108 Z3094 108) 124),(R u124 (R u108 Z3094 108) 124)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3536,Z7512,(R u65 Z29 65)⟩,⟨Z979,(R Z4767 u72 72),Z979,Z979⟩,⟨Z1737,(R (R Z5800 u62 62) u126 126),Z1737,Z1737⟩,⟨(R u49 Z2530 49),Z6664,(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨(R u65 Z232 65),Z3829,Z7686,(R u65 Z232 65)⟩,⟨Z1171,(R Z4920 u76 76),Z1171,Z1171⟩,⟨Z1954,Z6078,Z1954,Z1954⟩,⟨(R Z2784 u126 126),Z6806,(R Z2784 u126 126),(R Z2784 u126 126)⟩⟩,⟨⟨(R u65 Z440 65),(R Z4102 u76 76),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1335,Z5131,Z1335,Z1335⟩,⟨Z2156,Z6272,Z2156,Z2156⟩,⟨Z2890,Z6948,Z2890,Z2890⟩⟩,⟨⟨(R u109 (R u93 Z654 93) 109),Z4516,(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨(R u93 Z1490 93),Z5477,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u45 Z2331 45),Z6480,(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨Z3245,Z7260,Z3245,Z3245⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3642,Z7538,(R u65 Z64 65)⟩,⟨(R u20 Z1000 20),(R Z4813 u72 72),(R u20 Z1000 20),(R u20 Z1000 20)⟩,⟨(R u103 Z1808 103),Z5964,(R u103 Z1808 103),(R u103 Z1808 103)⟩,⟨(R u49 Z2579 49),Z6708,(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨Z291,Z3866,Z7725,Z291⟩,⟨Z1196,(R Z4984 u76 76),Z1196,Z1196⟩,⟨(R u103 Z2004 103),Z6130,(R u103 Z2004 103),(R u103 Z2004 103)⟩,⟨(R u103 Z2832 103),Z6828,(R u103 Z2832 103),(R u103 Z2832 103)⟩⟩,⟨⟨Z485,Z4167,Z485,Z485⟩,⟨Z1369,Z5174,Z1369,Z1369⟩,⟨Z2209,Z6366,Z2209,Z2209⟩,⟨(R u124 Z2987 124),Z6995,(R u124 Z2987 124),(R u124 Z2987 124)⟩⟩,⟨⟨Z750,Z4605,Z750,Z750⟩,⟨(R u93 Z1529 93),(R (R Z5579 u62 62) u126 126),(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨(R u109 Z2412 109),Z6516,(R u109 Z2412 109),(R u109 Z2412 109)⟩,⟨(R u124 Z3307 124),Z7315,(R u124 Z3307 124),(R u124 Z3307 124)⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3710,Z7576,(R u1 Z101 1)⟩,⟨Z1107,(R Z4849 u72 72),Z1107,Z1107⟩,⟨Z1845,Z6000,Z1845,Z1845⟩,⟨Z2626,Z6750,Z2626,Z2626⟩⟩,⟨⟨Z340,(R Z3990 u72 72),Z7771,Z340⟩,⟨Z1217,(R Z5017 u76 76),Z1217,Z1217⟩,⟨(R u103 Z2029 103),Z6182,(R u103 Z2029 103),(R u103 Z2029 103)⟩,⟨Z2853,Z6846,Z2853,Z2853⟩⟩,⟨⟨Z522,Z4220,Z522,Z522⟩,⟨Z1406,Z5259,Z1406,Z1406⟩,⟨Z2241,Z6410,Z2241,Z2241⟩,⟨Z3044,Z7090,Z3044,Z3044⟩⟩,⟨⟨(R u16 Z787 16),(R (R Z4714 u62 62) u126 126),(R u16 Z787 16),(R u16 Z787 16)⟩,⟨(R u93 Z1593 93),(R (R Z5652 u62 62) u126 126),(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u49 Z2490 49),Z6558,(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨Z3352,Z7357,Z3352,Z3352⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3455,Z7497,(R u1 Z16 1)⟩,⟨Z908,(R Z4751 u72 72),Z908,Z908⟩,⟨(R u49 (R u1 Z1675 1) 49),(R (R Z5745 u62 62) u126 126),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2515 113),Z6614,(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨(R u20 Z161 20),Z3811,Z7642,(R u20 Z161 20)⟩,⟨Z1142,(R (R (R Z4899 u62 62) u72 72) u126 126),Z1142,Z1142⟩,⟨(R u109 (R u103 Z1899 103) 109),Z6050,(R u109 (R u103 Z1899 103) 109),(R u109 (R u103 Z1899 103) 109)⟩,⟨(R Z2756 u62 62),Z6777,(R Z2756 u62 62),(R Z2756 u62 62)⟩⟩,⟨⟨Z366,(R Z4056 u76 76),Z366,Z366⟩,⟨(R u93 Z1293 93),Z5091,(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨Z2067,Z6232,Z2067,Z2067⟩,⟨Z2877,Z6876,Z2877,Z2877⟩⟩,⟨⟨Z567,Z4396,Z567,Z567⟩,⟨(R (R Z1460 u76 76) u84 84),Z5422,(R (R Z1460 u76 76) u84 84),(R (R Z1460 u76 76) u84 84)⟩,⟨(R u109 Z2318 109),Z6456,(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨(R u124 (R u108 Z3098 108) 124),Z7240,(R u124 (R u108 Z3098 108) 124),(R u124 (R u108 Z3098 108) 124)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3577,Z7517,(R u65 Z34 65)⟩,⟨(R Z986 u84 84),(R Z4775 u72 72),(R Z986 u84 84),(R Z986 u84 84)⟩,⟨Z1760,(R (R Z5812 u62 62) u126 126),Z1760,Z1760⟩,⟨(R u113 Z2551 113),Z6672,(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨Z255,Z3845,Z7691,Z255⟩,⟨Z1178,(R Z4932 u76 76),Z1178,Z1178⟩,⟨Z1962,Z6086,Z1962,Z1962⟩,⟨Z2796,Z6810,Z2796,Z2796⟩⟩,⟨⟨Z455,(R (R (R Z4116 u62 62) u76 76) u126 126),Z455,Z455⟩,⟨Z1347,Z5142,Z1347,Z1347⟩,⟨(R u108 Z2165 108),Z6280,(R u108 Z2165 108),(R u108 Z2165 108)⟩,⟨(R u49 Z2895 49),Z6953,(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨Z671,(R (R Z4547 u62 62) u126 126),Z671,Z671⟩,⟨(R u93 Z1494 93),Z5521,(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u109 Z2357 109),Z6488,(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨Z3261,Z7267,Z3261,Z3261⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3649,Z7543,(R u65 Z68 65)⟩,⟨(R u20 Z1004 20),(R Z4819 u72 72),(R u20 Z1004 20),(R u20 Z1004 20)⟩,⟨Z1819,Z5976,Z1819,Z1819⟩,⟨(R u49 Z2590 49),Z6720,(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨(R Z295 u72 72),Z3881,Z7736,(R Z295 u72 72)⟩,⟨(R u20 Z1202 20),(R Z4991 u76 76),(R u20 Z1202 20),(R u20 Z1202 20)⟩,⟨(R u103 Z2009 103),Z6140,(R u103 Z2009 103),(R u103 Z2009 103)⟩,⟨Z2841,Z6833,Z2841,Z2841⟩⟩,⟨⟨Z502,(R (R Z4183 u62 62) u126 126),Z502,Z502⟩,⟨Z1382,(R (R Z5185 u62 62) u126 126),Z1382,Z1382⟩,⟨(R Z2213 u44 44),Z6378,(R Z2213 u44 44),(R Z2213 u44 44)⟩,⟨Z3011,Z7011,Z3011,Z3011⟩⟩,⟨⟨(R Z773 u80 80),Z4618,(R Z773 u80 80),(R Z773 u80 80)⟩,⟨(R u29 Z1555 29),(R (R Z5606 u62 62) u126 126),(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u109 (R u103 Z2422 103) 109),Z6528,(R u109 (R u103 Z2422 103) 109),(R u109 (R u103 Z2422 103) 109)⟩,⟨(R Z3314 u126 126),Z7324,(R Z3314 u126 126),(R Z3314 u126 126)⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3733,Z7583,(R u65 Z116 65)⟩,⟨Z1116,(R Z4855 u72 72),Z1116,Z1116⟩,⟨(R u108 Z1849 108),Z6012,(R u108 Z1849 108),(R u108 Z1849 108)⟩,⟨(R u20 Z2647 20),Z6755,(R u20 Z2647 20),(R u20 Z2647 20)⟩⟩,⟨⟨(R u103 Z344 103),(R Z4008 u72 72),Z7785,(R u103 Z344 103)⟩,⟨Z1221,(R Z5037 u76 76),Z1221,Z1221⟩,⟨Z2043,Z6190,Z2043,Z2043⟩,⟨Z2857,Z6851,Z2857,Z2857⟩⟩,⟨⟨Z534,(R (R Z4248 u62 62) u126 126),Z534,Z534⟩,⟨Z1410,(R (R Z5266 u62 62) u126 126),Z1410,Z1410⟩,⟨(R u124 (R u108 Z2274 108) 124),Z6418,(R u124 (R u108 Z2274 108) 124),(R u124 (R u108 Z2274 108) 124)⟩,⟨(R u124 (R u108 Z3081 108) 124),Z7177,(R u124 (R u108 Z3081 108) 124),(R u124 (R u108 Z3081 108) 124)⟩⟩,⟨⟨(R u16 Z791 16),(R (R Z4730 u62 62) u126 126),(R u16 Z791 16),(R u16 Z791 16)⟩,⟨Z1624,Z5658,Z1624,Z1624⟩,⟨(R u49 Z2495 49),Z6566,(R u49 Z2495 49),(R u49 Z2495 49)⟩,⟨Z3373,Z7365,Z3373,Z3373⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3500,Z7503,(R u65 Z21 65)⟩,⟨Z929,(R Z4756 u72 72),Z929,Z929⟩,⟨(R u113 (R u65 Z1701 65) 113),(R (R Z5759 u62 62) u126 126),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2519 113),Z6622,(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨(R (R Z190 u72 72) u84 84),Z3817,Z7661,(R (R Z190 u72 72) u84 84)⟩,⟨Z1146,(R Z4907 u76 76),Z1146,Z1146⟩,⟨Z1936,Z6058,Z1936,Z1936⟩,⟨Z2763,Z6795,Z2763,Z2763⟩⟩,⟨⟨(R u16 Z370 16),(R Z4075 u76 76),(R u16 Z370 16),(R u16 Z370 16)⟩,⟨Z1309,Z5106,Z1309,Z1309⟩,⟨(R Z2082 u72 72),Z6248,(R Z2082 u72 72),(R Z2082 u72 72)⟩,⟨Z2881,Z6887,Z2881,Z2881⟩⟩,⟨⟨Z573,Z4422,Z573,Z573⟩,⟨(R u29 Z1477 29),Z5445,(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u109 Z2322 109),Z6464,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨(R u109 (R u93 Z3150 93) 109),Z7246,(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3594,Z7525,(R u1 Z38 1)⟩,⟨(R u20 Z992 20),(R (R (R Z4782 u62 62) u72 72) u126 126),(R u20 Z992 20),(R u20 Z992 20)⟩,⟨Z1765,(R (R Z5864 u62 62) u126 126),Z1765,Z1765⟩,⟨(R u113 Z2555 113),Z6680,(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨Z267,Z3850,Z7697,Z267⟩,⟨Z1182,(R (R (R Z4964 u62 62) u76 76) u126 126),Z1182,Z1182⟩,⟨Z1968,Z6108,Z1968,Z1968⟩,⟨Z2817,Z6817,Z2817,Z2817⟩⟩,⟨⟨Z466,Z4124,Z466,Z466⟩,⟨Z1354,Z5148,Z1354,Z1354⟩,⟨(R u108 Z2175 108),Z6349,(R u108 Z2175 108),(R u108 Z2175 108)⟩,⟨Z2942,Z6963,Z2942,Z2942⟩⟩,⟨⟨Z715,Z4556,Z715,Z715⟩,⟨(R u93 Z1498 93),Z5535,(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u109 Z2364 109),Z6496,(R u109 Z2364 109),(R u109 Z2364 109)⟩,⟨Z3273,Z7286,Z3273,Z3273⟩⟩⟩,⟨⟨⟨Z87,Z3671,Z7553,Z87⟩,⟨(R u20 Z1008 20),(R Z4828 u72 72),(R u20 Z1008 20),(R u20 Z1008 20)⟩,⟨Z1825,Z5984,Z1825,Z1825⟩,⟨(R u113 Z2604 113),Z6726,(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨(R Z299 u72 72),Z3958,Z7743,(R Z299 u72 72)⟩,⟨(R u20 Z1208 20),(R Z5001 u76 76),(R u20 Z1208 20),(R u20 Z1208 20)⟩,⟨(R u103 Z2016 103),Z6152,(R u103 Z2016 103),(R u103 Z2016 103)⟩,⟨Z2845,Z6837,Z2845,Z2845⟩⟩,⟨⟨(R Z506 u76 76),Z4198,(R Z506 u76 76),(R Z506 u76 76)⟩,⟨Z1388,(R (R Z5220 u62 62) u126 126),Z1388,Z1388⟩,⟨(R u108 Z2220 108),Z6388,(R u108 Z2220 108),(R u108 Z2220 108)⟩,⟨(R Z3023 u60 60),Z7054,(R Z3023 u60 60),(R Z3023 u60 60)⟩⟩,⟨⟨(R u16 Z779 16),(R (R Z4668 u62 62) u126 126),(R u16 Z779 16),(R u16 Z779 16)⟩,⟨(R u29 Z1569 29),(R (R Z5623 u62 62) u126 126),(R u29 Z1569 29),(R u29 Z1569 29)⟩,⟨(R u16 Z2455 16),Z6538,(R u16 Z2455 16),(R u16 Z2455 16)⟩,⟨Z3320,Z7343,Z3320,Z3320⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3758,Z7597,(R u65 Z126 65)⟩,⟨Z1124,(R Z4864 u72 72),Z1124,Z1124⟩,⟨(R u108 Z1853 108),Z6020,(R u108 Z1853 108),(R u108 Z1853 108)⟩,⟨(R u124 Z2662 124),Z6760,(R u124 Z2662 124),(R u124 Z2662 124)⟩⟩,⟨⟨Z354,(R Z4027 u72 72),Z7803,Z354⟩,⟨Z1242,(R Z5047 u76 76),Z1242,Z1242⟩,⟨Z2050,Z6198,Z2050,Z2050⟩,⟨Z2863,Z6857,Z2863,Z2863⟩⟩,⟨⟨Z550,Z4333,Z550,Z550⟩,⟨(R u20 Z1415 20),Z5280,(R u20 Z1415 20),(R u20 Z1415 20)⟩,⟨(R u124 (R u108 Z2282 108) 124),Z6430,(R u124 (R u108 Z2282 108) 124),(R u124 (R u108 Z2282 108) 124)⟩,⟨(R u124 (R u108 Z3086 108) 124),Z7187,(R u124 (R u108 Z3086 108) 124),(R u124 (R u108 Z3086 108) 124)⟩⟩,⟨⟨(R u16 Z795 16),(R (R Z4734 u72 72) u76 76),(R u16 Z795 16),(R u16 Z795 16)⟩,⟨Z1639,Z5674,Z1639,Z1639⟩,⟨(R u49 Z2500 49),Z6580,(R u49 Z2500 49),(R u49 Z2500 49)⟩,⟨Z3384,Z7383,Z3384,Z3384⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3417,Z7489,(R u1 Z5 1)⟩,⟨(R u49 (R u1 Z846 1) 49),(R (R Z4740 u72 72) u76 76),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R Z1653 u80 80),(R (R Z5715 u62 62) u126 126),(R Z1653 u80 80),(R Z1653 u80 80)⟩,⟨(R u113 Z2508 113),Z6592,(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨Z139,Z3773,Z7631,Z139⟩,⟨Z1134,(R (R (R Z4887 u62 62) u72 72) u126 126),Z1134,Z1134⟩,⟨(R u108 Z1858 108),Z6030,(R u108 Z1858 108),(R u108 Z1858 108)⟩,⟨(R u49 Z2682 49),Z6768,(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨Z359,(R (R (R Z4042 u62 62) u72 72) u126 126),Z7810,Z359⟩,⟨(R (R Z1252 u72 72) u84 84),Z5062,(R (R Z1252 u72 72) u84 84),(R (R Z1252 u72 72) u84 84)⟩,⟨Z2056,Z6212,Z2056,Z2056⟩,⟨Z2869,Z6862,Z2869,Z2869⟩⟩,⟨⟨(R Z559 u76 76),Z4352,(R Z559 u76 76),(R Z559 u76 76)⟩,⟨(R u20 Z1424 20),(R (R Z5301 u62 62) u126 126),(R u20 Z1424 20),(R u20 Z1424 20)⟩,⟨(R u45 Z2306 45),Z6440,(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨(R u124 Z3091 124),Z7207,(R u124 Z3091 124),(R u124 Z3091 124)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3528,Z7509,(R u65 Z26 65)⟩,⟨Z936,(R Z4763 u72 72),Z936,Z936⟩,⟨Z1734,(R (R Z5784 u62 62) u126 126),Z1734,Z1734⟩,⟨(R u49 Z2525 49),Z6656,(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨(R u1 Z195 1),Z3824,Z7677,(R u1 Z195 1)⟩,⟨Z1158,(R Z4916 u76 76),Z1158,Z1158⟩,⟨Z1948,Z6068,Z1948,Z1948⟩,⟨(R Z2781 u126 126),Z6801,(R Z2781 u126 126),(R Z2781 u126 126)⟩⟩,⟨⟨Z406,(R Z4088 u76 76),Z406,Z406⟩,⟨Z1323,(R (R Z5125 u62 62) u126 126),Z1323,Z1323⟩,⟨(R u109 Z2128 109),Z6260,(R u109 Z2128 109),(R u109 Z2128 109)⟩,⟨Z2887,Z6918,Z2887,Z2887⟩⟩,⟨⟨(R Z589 u44 44),Z4470,(R Z589 u44 44),(R Z589 u44 44)⟩,⟨(R u93 Z1487 93),Z5474,(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u109 Z2328 109),Z6475,(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨Z3235,Z7255,Z3235,Z3235⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3637,Z7533,(R u1 Z45 1)⟩,⟨(R u20 Z997 20),(R Z4806 u72 72),(R u20 Z997 20),(R u20 Z997 20)⟩,⟨(R Z1791 u39 39),Z5958,(R Z1791 u39 39),(R Z1791 u39 39)⟩,⟨(R u49 Z2576 49),Z6696,(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨Z281,Z3856,Z7707,Z281⟩,⟨Z1192,(R Z4979 u76 76),Z1192,Z1192⟩,⟨Z1974,Z6124,Z1974,Z1974⟩,⟨(R u103 Z2823 103),Z6823,(R u103 Z2823 103),(R u103 Z2823 103)⟩⟩,⟨⟨Z478,Z4155,Z478,Z478⟩,⟨Z1359,(R (R Z5163 u62 62) u126 126),Z1359,Z1359⟩,⟨Z2182,Z6358,Z2182,Z2182⟩,⟨(R Z2970 u60 60),Z6977,(R Z2970 u60 60),(R Z2970 u60 60)⟩⟩,⟨⟨Z722,Z4593,Z722,Z722⟩,⟨(R u29 Z1508 29),Z5547,(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u45 Z2398 45),Z6510,(R u45 Z2398 45),(R u45 Z2398 45)⟩,⟨(R u124 Z3297 124),Z7311,(R u124 Z3297 124),(R u124 Z3297 124)⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3691,Z7565,(R u1 Z92 1)⟩,⟨(R u93 Z1076 93),(R Z4840 u72 72),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1837,Z5994,Z1837,Z1837⟩,⟨(R u113 Z2615 113),Z6740,(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨(R Z322 u39 39),(R Z3980 u72 72),Z7758,(R Z322 u39 39)⟩,⟨(R u20 Z1213 20),(R (R (R Z5010 u62 62) u76 76) u126 126),(R u20 Z1213 20),(R u20 Z1213 20)⟩,⟨(R u103 Z2026 103),Z6170,(R u103 Z2026 103),(R u103 Z2026 103)⟩,⟨Z2850,Z6843,Z2850,Z2850⟩⟩,⟨⟨Z512,Z4213,Z512,Z512⟩,⟨Z1396,Z5247,Z1396,Z1396⟩,⟨Z2230,Z6404,Z2230,Z2230⟩,⟨(R u124 Z3032 124),Z7086,(R u124 Z3032 124),(R u124 Z3032 124)⟩⟩,⟨⟨(R u16 Z784 16),(R (R Z4703 u62 62) u126 126),(R u16 Z784 16),(R u16 Z784 16)⟩,⟨(R u93 Z1590 93),(R (R Z5645 u62 62) u126 126),(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u108 Z2473 108),Z6552,(R u108 Z2473 108),(R u108 Z2473 108)⟩,⟨Z3328,Z7353,Z3328,Z3328⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3430,Z7493,(R u1 Z13 1)⟩,⟨(R u113 (R u65 Z876 65) 113),(R (R Z4747 u72 72) u76 76),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R Z1657 u80 80),(R (R Z5736 u62 62) u126 126),(R Z1657 u80 80),(R Z1657 u80 80)⟩,⟨(R u113 Z2512 113),Z6608,(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨(R u20 Z158 20),Z3795,Z7637,(R u20 Z158 20)⟩,⟨Z1138,(R Z4894 u72 72),Z1138,Z1138⟩,⟨Z1863,Z6038,Z1863,Z1863⟩,⟨Z2734,Z6773,Z2734,Z2734⟩⟩,⟨⟨Z363,(R Z4051 u76 76),Z7846,Z363⟩,⟨(R u93 Z1286 93),(R (R Z5071 u62 62) u126 126),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R u103 Z2061 103),Z6224,(R u103 Z2061 103),(R u103 Z2061 103)⟩,⟨Z2873,Z6873,Z2873,Z2873⟩⟩,⟨⟨(R Z563 u76 76),(R (R Z4364 u62 62) u126 126),(R Z563 u76 76),(R Z563 u76 76)⟩,⟨(R u124 Z1443 124),Z5309,(R u124 Z1443 124),(R u124 Z1443 124)⟩,⟨(R u109 Z2315 109),Z6450,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨(R u124 (R u108 Z3095 108) 124),Z7233,(R u124 (R u108 Z3095 108) 124),(R u124 (R u108 Z3095 108) 124)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3540,Z7513,(R u65 Z30 65)⟩,⟨(R Z983 u84 84),(R Z4770 u72 72),(R Z983 u84 84),(R Z983 u84 84)⟩,⟨Z1756,(R (R Z5805 u62 62) u126 126),Z1756,Z1756⟩,⟨(R u49 Z2532 49),Z6666,(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨(R u65 Z233 65),Z3830,Z7687,(R u65 Z233 65)⟩,⟨Z1172,(R Z4922 u76 76),Z1172,Z1172⟩,⟨Z1956,Z6080,Z1956,Z1956⟩,⟨(R Z2785 u126 126),Z6807,(R Z2785 u126 126),(R Z2785 u126 126)⟩⟩,⟨⟨(R u65 Z441 65),(R (R (R Z4113 u62 62) u76 76) u126 126),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1336,Z5138,Z1336,Z1336⟩,⟨(R Z2157 u44 44),Z6274,(R Z2157 u44 44),(R Z2157 u44 44)⟩,⟨Z2891,Z6949,Z2891,Z2891⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),Z4520,(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u93 Z1491 93),(R (R Z5479 u62 62) u126 126),(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u45 Z2334 45),Z6482,(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨Z3258,Z7263,Z3258,Z3258⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3644,Z7540,(R u65 Z65 65)⟩,⟨(R u20 Z1001 20),(R Z4814 u72 72),(R u20 Z1001 20),(R u20 Z1001 20)⟩,⟨(R u103 Z1809 103),Z5966,(R u103 Z1809 103),(R u103 Z1809 103)⟩,⟨(R u49 Z2586 49),Z6712,(R u49 Z2586 49),(R u49 Z2586 49)⟩⟩,⟨⟨Z292,Z3868,Z7732,Z292⟩,⟨Z1198,(R Z4985 u76 76),Z1198,Z1198⟩,⟨(R u103 Z2006 103),Z6132,(R u103 Z2006 103),(R u103 Z2006 103)⟩,⟨(R u103 Z2833 103),Z6829,(R u103 Z2833 103),(R u103 Z2833 103)⟩⟩,⟨⟨Z491,Z4170,Z491,Z491⟩,⟨Z1370,(R (R Z5176 u62 62) u126 126),Z1370,Z1370⟩,⟨(R Z2210 u44 44),Z6368,(R Z2210 u44 44),(R Z2210 u44 44)⟩,⟨(R u124 Z2988 124),Z7001,(R u124 Z2988 124),(R u124 Z2988 124)⟩⟩,⟨⟨Z768,Z4608,Z768,Z768⟩,⟨(R u93 Z1531 93),Z5587,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u109 (R u103 Z2419 103) 109),Z6518,(R u109 (R u103 Z2419 103) 109),(R u109 (R u103 Z2419 103) 109)⟩,⟨(R u124 Z3308 124),Z7319,(R u124 Z3308 124),(R u124 Z3308 124)⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3712,Z7577,(R u1 Z103 1)⟩,⟨Z1108,(R Z4850 u72 72),Z1108,Z1108⟩,⟨(R u108 Z1846 108),Z6006,(R u108 Z1846 108),(R u108 Z1846 108)⟩,⟨Z2628,Z6752,Z2628,Z2628⟩⟩,⟨⟨(R u103 Z341 103),(R Z3991 u72 72),Z7774,(R u103 Z341 103)⟩,⟨(R u20 Z1218 20),(R (R (R Z5019 u62 62) u76 76) u126 126),(R u20 Z1218 20),(R u20 Z1218 20)⟩,⟨Z2030,Z6184,Z2030,Z2030⟩,⟨Z2854,Z6847,Z2854,Z2854⟩⟩,⟨⟨Z525,Z4234,Z525,Z525⟩,⟨Z1407,Z5262,Z1407,Z1407⟩,⟨(R u108 Z2269 108),Z6412,(R u108 Z2269 108),(R u108 Z2269 108)⟩,⟨Z3051,Z7093,Z3051,Z3051⟩⟩,⟨⟨(R u16 Z788 16),(R (R Z4715 u62 62) u126 126),(R u16 Z788 16),(R u16 Z788 16)⟩,⟨(R u93 Z1595 93),Z5653,(R u93 Z1595 93),(R u93 Z1595 93)⟩,⟨(R u49 Z2491 49),Z6560,(R u49 Z2491 49),(R u49 Z2491 49)⟩,⟨Z3353,Z7361,Z3353,Z3353⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3465,Z7500,(R u1 Z18 1)⟩,⟨Z926,(R Z4753 u72 72),Z926,Z926⟩,⟨(R u49 (R u1 Z1678 1) 49),(R (R Z5748 u62 62) u126 126),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2516 113),Z6616,(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨Z163,Z3813,Z7655,Z163⟩,⟨Z1143,(R Z4900 u72 72),Z1143,Z1143⟩,⟨(R u109 Z1906 109),Z6052,(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨Z2757,Z6778,Z2757,Z2757⟩⟩,⟨⟨(R u16 Z367 16),(R Z4066 u76 76),(R u16 Z367 16),(R u16 Z367 16)⟩,⟨(R u93 Z1299 93),Z5092,(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨Z2068,Z6238,Z2068,Z2068⟩,⟨Z2878,Z6877,Z2878,Z2878⟩⟩,⟨⟨Z568,Z4402,Z568,Z568⟩,⟨(R u29 Z1468 29),Z5434,(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u109 Z2319 109),Z6458,(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨(R u124 Z3100 124),Z7242,(R u124 Z3100 124),(R u124 Z3100 124)⟩⟩⟩,⟨⟨⟨Z35,Z3578,Z7521,Z35⟩,⟨Z988,(R Z4777 u72 72),Z988,Z988⟩,⟨Z1761,(R (R Z5841 u62 62) u126 126),Z1761,Z1761⟩,⟨(R u113 Z2552 113),Z6674,(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨Z261,Z3847,Z7692,Z261⟩,⟨Z1179,(R Z4933 u76 76),Z1179,Z1179⟩,⟨Z1963,Z6088,Z1963,Z1963⟩,⟨Z2809,Z6812,Z2809,Z2809⟩⟩,⟨⟨Z459,(R Z4117 u76 76),Z459,Z459⟩,⟨Z1348,Z5143,Z1348,Z1348⟩,⟨(R u108 Z2166 108),Z6284,(R u108 Z2166 108),(R u108 Z2166 108)⟩,⟨(R u113 Z2927 113),Z6954,(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨(R u16 Z682 16),(R (R Z4548 u62 62) u126 126),(R u16 Z682 16),(R u16 Z682 16)⟩,⟨(R u93 Z1495 93),Z5526,(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u109 Z2359 109),Z6490,(R u109 Z2359 109),(R u109 Z2359 109)⟩,⟨Z3263,Z7278,Z3263,Z3263⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3651,Z7544,(R u65 Z69 65)⟩,⟨(R u20 Z1005 20),(R Z4821 u72 72),(R u20 Z1005 20),(R u20 Z1005 20)⟩,⟨Z1821,Z5978,Z1821,Z1821⟩,⟨(R u49 Z2591 49),Z6721,(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨(R Z296 u72 72),Z3883,Z7739,(R Z296 u72 72)⟩,⟨Z1205,(R Z4992 u76 76),Z1205,Z1205⟩,⟨(R u103 Z2010 103),Z6146,(R u103 Z2010 103),(R u103 Z2010 103)⟩,⟨Z2842,Z6834,Z2842,Z2842⟩⟩,⟨⟨Z503,(R (R Z4184 u62 62) u126 126),Z503,Z503⟩,⟨Z1383,Z5208,Z1383,Z1383⟩,⟨(R u108 Z2217 108),Z6380,(R u108 Z2217 108),(R u108 Z2217 108)⟩,⟨Z3018,Z7022,Z3018,Z3018⟩⟩,⟨⟨(R Z774 u80 80),Z4619,(R Z774 u80 80),(R Z774 u80 80)⟩,⟨(R u29 Z1564 29),Z5608,(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u109 (R u103 Z2423 103) 109),Z6532,(R u109 (R u103 Z2423 103) 109),(R u109 (R u103 Z2423 103) 109)⟩,⟨Z3317,Z7332,Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3735,Z7587,(R u65 Z117 65)⟩,⟨Z1119,(R (R (R Z4857 u62 62) u72 72) u126 126),Z1119,Z1119⟩,⟨Z1850,Z6014,Z1850,Z1850⟩,⟨(R Z2649 u60 60),Z6756,(R Z2649 u60 60),(R Z2649 u60 60)⟩⟩,⟨⟨(R u103 Z345 103),(R Z4012 u72 72),Z7786,(R u103 Z345 103)⟩,⟨Z1229,(R (R (R Z5040 u62 62) u76 76) u126 126),Z1229,Z1229⟩,⟨Z2044,Z6192,Z2044,Z2044⟩,⟨Z2858,Z6853,Z2858,Z2858⟩⟩,⟨⟨Z536,Z4314,Z536,Z536⟩,⟨Z1411,Z5267,Z1411,Z1411⟩,⟨(R u124 (R u108 Z2276 108) 124),Z6420,(R u124 (R u108 Z2276 108) 124),(R u124 (R u108 Z2276 108) 124)⟩,⟨(R u124 Z3082 124),Z7179,(R u124 Z3082 124),(R u124 Z3082 124)⟩⟩,⟨⟨(R u16 Z792 16),(R (R Z4731 u62 62) u126 126),(R u16 Z792 16),(R u16 Z792 16)⟩,⟨(R u16 Z1625 16),(R (R Z5661 u62 62) u126 126),(R u16 Z1625 16),(R u16 Z1625 16)⟩,⟨(R u49 Z2496 49),Z6568,(R u49 Z2496 49),(R u49 Z2496 49)⟩,⟨Z3375,Z7369,Z3375,Z3375⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3501,Z7504,(R u65 Z22 65)⟩,⟨(R Z930 u84 84),(R Z4757 u72 72),(R Z930 u84 84),(R Z930 u84 84)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5760,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2521 113),Z6624,(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨(R (R Z191 u76 76) u84 84),Z3818,Z7662,(R (R Z191 u76 76) u84 84)⟩,⟨Z1147,(R Z4908 u76 76),Z1147,Z1147⟩,⟨Z1937,Z6060,Z1937,Z1937⟩,⟨Z2764,Z6796,Z2764,Z2764⟩⟩,⟨⟨(R u16 Z371 16),(R Z4078 u76 76),(R u16 Z371 16),(R u16 Z371 16)⟩,⟨Z1310,Z5116,Z1310,Z1310⟩,⟨(R u45 Z2084 45),Z6250,(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨Z2882,Z6896,Z2882,Z2882⟩⟩,⟨⟨(R u16 Z576 16),Z4446,(R u16 Z576 16),(R u16 Z576 16)⟩,⟨(R u29 Z1483 29),Z5455,(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨(R u109 Z2323 109),Z6470,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨(R u109 (R u93 Z3151 93) 109),Z7248,(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3613,Z7526,(R u1 Z39 1)⟩,⟨(R u20 Z993 20),(R Z4799 u72 72),(R u20 Z993 20),(R u20 Z993 20)⟩,⟨Z1774,(R (R Z5868 u62 62) u126 126),Z1774,Z1774⟩,⟨(R u113 Z2556 113),Z6682,(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨Z268,Z3852,Z7699,Z268⟩,⟨Z1183,(R Z4968 u76 76),Z1183,Z1183⟩,⟨Z1969,Z6114,Z1969,Z1969⟩,⟨(R u103 Z2819 103),Z6818,(R u103 Z2819 103),(R u103 Z2819 103)⟩⟩,⟨⟨Z471,Z4138,Z471,Z471⟩,⟨Z1355,(R (R Z5155 u62 62) u126 126),Z1355,Z1355⟩,⟨(R u108 Z2176 108),Z6350,(R u108 Z2176 108),(R u108 Z2176 108)⟩,⟨Z2946,Z6966,Z2946,Z2946⟩⟩,⟨⟨(R Z718 u80 80),Z4576,(R Z718 u80 80),(R Z718 u80 80)⟩,⟨(R u93 Z1499 93),Z5537,(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u45 Z2383 45),Z6498,(R u45 Z2383 45),(R u45 Z2383 45)⟩,⟨Z3274,Z7307,Z3274,Z3274⟩⟩⟩,⟨⟨⟨Z88,Z3672,Z7555,Z88⟩,⟨(R u20 Z1009 20),(R Z4831 u72 72),(R u20 Z1009 20),(R u20 Z1009 20)⟩,⟨Z1828,Z5986,Z1828,Z1828⟩,⟨(R u113 Z2605 113),Z6729,(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨Z300,(R (R Z3974 u72 72) u76 76),Z7746,Z300⟩,⟨Z1209,(R Z5002 u76 76),Z1209,Z1209⟩,⟨(R u103 Z2021 103),Z6154,(R u103 Z2021 103),(R u103 Z2021 103)⟩,⟨Z2846,Z6838,Z2846,Z2846⟩⟩,⟨⟨(R Z507 u76 76),Z4203,(R Z507 u76 76),(R Z507 u76 76)⟩,⟨Z1389,Z5223,Z1389,Z1389⟩,⟨(R u108 Z2222 108),Z6392,(R u108 Z2222 108),(R u108 Z2222 108)⟩,⟨(R u124 Z3026 124),Z7082,(R u124 Z3026 124),(R u124 Z3026 124)⟩⟩,⟨⟨(R u16 Z780 16),Z4670,(R u16 Z780 16),(R u16 Z780 16)⟩,⟨(R u93 Z1580 93),Z5633,(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R Z2456 u44 44),Z6540,(R Z2456 u44 44),(R Z2456 u44 44)⟩,⟨Z3321,Z7344,Z3321,Z3321⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3763,Z7606,(R u65 Z127 65)⟩,⟨Z1125,(R (R (R Z4866 u62 62) u72 72) u126 126),Z1125,Z1125⟩,⟨Z1854,Z6022,Z1854,Z1854⟩,⟨(R u124 Z2665 124),Z6761,(R u124 Z2665 124),(R u124 Z2665 124)⟩⟩,⟨⟨(R u16 Z355 16),(R Z4028 u72 72),Z7804,(R u16 Z355 16)⟩,⟨(R (R Z1248 u72 72) u84 84),(R (R (R Z5049 u62 62) u76 76) u126 126),(R (R Z1248 u72 72) u84 84),(R (R Z1248 u72 72) u84 84)⟩,⟨(R Z2051 u39 39),Z6200,(R Z2051 u39 39),(R Z2051 u39 39)⟩,⟨Z2864,Z6858,Z2864,Z2864⟩⟩,⟨⟨Z551,Z4334,Z551,Z551⟩,⟨Z1416,(R (R Z5283 u62 62) u126 126),Z1416,Z1416⟩,⟨(R u124 (R u108 Z2285 108) 124),Z6432,(R u124 (R u108 Z2285 108) 124),(R u124 (R u108 Z2285 108) 124)⟩,⟨(R u124 Z3087 124),Z7202,(R u124 Z3087 124),(R u124 Z3087 124)⟩⟩,⟨⟨(R u16 Z796 16),(R (R Z4736 u72 72) u76 76),(R u16 Z796 16),(R u16 Z796 16)⟩,⟨Z1643,(R (R Z5678 u62 62) u126 126),Z1643,Z1643⟩,⟨(R u49 Z2502 49),Z6582,(R u49 Z2502 49),(R u49 Z2502 49)⟩,⟨Z3385,Z7386,Z3385,Z3385⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3420,Z7490,(R u1 Z8 1)⟩,⟨(R u113 (R u65 Z866 65) 113),(R (R Z4741 u72 72) u76 76),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1654,(R (R Z5723 u62 62) u126 126),Z1654,Z1654⟩,⟨(R u113 Z2509 113),Z6596,(R u113 Z2509 113),(R u113 Z2509 113)⟩⟩,⟨⟨Z141,Z3774,Z7633,Z141⟩,⟨Z1135,(R Z4888 u72 72),Z1135,Z1135⟩,⟨(R u108 Z1859 108),Z6032,(R u108 Z1859 108),(R u108 Z1859 108)⟩,⟨(R u113 Z2708 113),Z6769,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨Z360,(R (R (R Z4043 u62 62) u72 72) u126 126),Z7833,Z360⟩,⟨(R (R Z1253 u72 72) u84 84),Z5067,(R (R Z1253 u72 72) u84 84),(R (R Z1253 u72 72) u84 84)⟩,⟨(R u103 Z2057 103),Z6214,(R u103 Z2057 103),(R u103 Z2057 103)⟩,⟨Z2870,Z6869,Z2870,Z2870⟩⟩,⟨⟨(R Z560 u76 76),Z4354,(R Z560 u76 76),(R Z560 u76 76)⟩,⟨(R u20 Z1427 20),Z5303,(R u20 Z1427 20),(R u20 Z1427 20)⟩,⟨(R u45 Z2312 45),Z6444,(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨(R u124 (R u108 Z3092 108) 124),Z7209,(R u124 (R u108 Z3092 108) 124),(R u124 (R u108 Z3092 108) 124)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3530,Z7510,(R u65 Z27 65)⟩,⟨(R u20 Z941 20),(R Z4764 u72 72),(R u20 Z941 20),(R u20 Z941 20)⟩,⟨Z1735,Z5785,Z1735,Z1735⟩,⟨(R u49 Z2527 49),Z6658,(R u49 Z2527 49),(R u49 Z2527 49)⟩⟩,⟨⟨(R u65 Z221 65),Z3826,Z7678,(R u65 Z221 65)⟩,⟨Z1167,(R Z4917 u76 76),Z1167,Z1167⟩,⟨Z1951,Z6070,Z1951,Z1951⟩,⟨(R Z2782 u126 126),Z6804,(R Z2782 u126 126),(R Z2782 u126 126)⟩⟩,⟨⟨(R u1 Z408 1),(R Z4099 u76 76),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1327,Z5127,Z1327,Z1327⟩,⟨Z2133,Z6264,Z2133,Z2133⟩,⟨Z2888,Z6946,Z2888,Z2888⟩⟩,⟨⟨(R u45 (R u29 Z628 29) 45),Z4486,(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨(R u93 Z1488 93),Z5475,(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨Z2329,Z6476,Z2329,Z2329⟩,⟨Z3237,Z7257,Z3237,Z3237⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3639,Z7534,(R u65 Z62 65)⟩,⟨(R u20 Z998 20),(R (R (R Z4811 u62 62) u72 72) u126 126),(R u20 Z998 20),(R u20 Z998 20)⟩,⟨(R u103 Z1796 103),Z5960,(R u103 Z1796 103),(R u103 Z1796 103)⟩,⟨(R u49 Z2577 49),Z6700,(R u49 Z2577 49),(R u49 Z2577 49)⟩⟩,⟨⟨Z282,Z3857,Z7718,Z282⟩,⟨Z1193,(R Z4980 u76 76),Z1193,Z1193⟩,⟨Z1975,Z6126,Z1975,Z1975⟩,⟨(R u103 Z2827 103),Z6824,(R u103 Z2827 103),(R u103 Z2827 103)⟩⟩,⟨⟨Z482,Z4156,Z482,Z482⟩,⟨Z1360,Z5172,Z1360,Z1360⟩,⟨Z2187,Z6360,Z2187,Z2187⟩,⟨(R (R Z2972 u60 60) u62 62),Z6984,(R (R Z2972 u60 60) u62 62),(R (R Z2972 u60 60) u62 62)⟩⟩,⟨⟨Z724,Z4599,Z724,Z724⟩,⟨(R u93 Z1527 93),(R (R Z5549 u62 62) u126 126),(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u109 (R u103 Z2410 103) 109),Z6512,(R u109 (R u103 Z2410 103) 109),(R u109 (R u103 Z2410 103) 109)⟩,⟨Z3299,Z7312,Z3299,Z3299⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3707,Z7567,(R u1 Z99 1)⟩,⟨Z1091,(R Z4842 u72 72),Z1091,Z1091⟩,⟨(R Z1842 u44 44),Z5996,(R Z1842 u44 44),(R Z1842 u44 44)⟩,⟨(R u113 Z2616 113),Z6743,(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨(R Z323 u39 39),(R Z3982 u72 72),Z7761,(R Z323 u39 39)⟩,⟨(R u20 Z1214 20),(R Z5014 u76 76),(R u20 Z1214 20),(R u20 Z1214 20)⟩,⟨(R u103 Z2027 103),Z6178,(R u103 Z2027 103),(R u103 Z2027 103)⟩,⟨Z2851,Z6844,Z2851,Z2851⟩⟩,⟨⟨Z518,Z4215,Z518,Z518⟩,⟨Z1400,Z5249,Z1400,Z1400⟩,⟨Z2231,Z6406,Z2231,Z2231⟩,⟨(R u124 Z3034 124),Z7087,(R u124 Z3034 124),(R u124 Z3034 124)⟩⟩,⟨⟨(R u16 Z785 16),(R (R Z4704 u62 62) u126 126),(R u16 Z785 16),(R u16 Z785 16)⟩,⟨(R u93 Z1591 93),Z5646,(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u108 Z2478 108),Z6554,(R u108 Z2478 108),(R u108 Z2478 108)⟩,⟨Z3335,Z7354,Z3335,Z3335⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3437,Z7495,(R u1 Z14 1)⟩,⟨Z883,(R (R (R (R Z4749 u62 62) u72 72) u76 76) u126 126),Z883,Z883⟩,⟨(R Z1658 u80 80),(R (R Z5741 u62 62) u126 126),(R Z1658 u80 80),(R Z1658 u80 80)⟩,⟨(R u113 Z2513 113),Z6610,(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨Z159,Z3799,Z7638,Z159⟩,⟨Z1140,(R (R (R Z4896 u62 62) u72 72) u126 126),Z1140,Z1140⟩,⟨(R u108 Z1864 108),Z6040,(R u108 Z1864 108),(R u108 Z1864 108)⟩,⟨Z2750,Z6774,Z2750,Z2750⟩⟩,⟨⟨(R u16 Z364 16),(R Z4052 u76 76),(R u16 Z364 16),(R u16 Z364 16)⟩,⟨(R u93 Z1287 93),Z5088,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R u103 Z2062 103),Z6226,(R u103 Z2062 103),(R u103 Z2062 103)⟩,⟨Z2875,Z6874,Z2875,Z2875⟩⟩,⟨⟨Z564,Z4374,Z564,Z564⟩,⟨(R u124 Z1446 124),(R (R Z5312 u62 62) u126 126),(R u124 Z1446 124),(R u124 Z1446 124)⟩,⟨(R u109 Z2316 109),Z6452,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨(R u124 Z3096 124),Z7238,(R u124 Z3096 124),(R u124 Z3096 124)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3566,Z7514,(R u65 Z31 65)⟩,⟨(R Z984 u84 84),(R Z4772 u72 72),(R Z984 u84 84),(R Z984 u84 84)⟩,⟨Z1757,Z5807,Z1757,Z1757⟩,⟨(R u113 Z2549 113),Z6668,(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨Z244,Z3842,Z7688,Z244⟩,⟨Z1173,(R Z4925 u76 76),Z1173,Z1173⟩,⟨Z1957,Z6082,Z1957,Z1957⟩,⟨(R Z2786 u126 126),Z6808,(R Z2786 u126 126),(R Z2786 u126 126)⟩⟩,⟨⟨(R u65 Z446 65),(R (R (R Z4114 u62 62) u76 76) u126 126),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1344,Z5139,Z1344,Z1344⟩,⟨(R Z2158 u44 44),Z6276,(R Z2158 u44 44),(R Z2158 u44 44)⟩,⟨Z2892,Z6950,Z2892,Z2892⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z4534,(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u93 Z1492 93),(R (R Z5501 u62 62) u126 126),(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u45 Z2336 45),Z6484,(R u45 Z2336 45),(R u45 Z2336 45)⟩,⟨Z3259,Z7264,Z3259,Z3259⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3645,Z7541,(R u65 Z66 65)⟩,⟨(R u20 Z1002 20),(R Z4815 u72 72),(R u20 Z1002 20),(R u20 Z1002 20)⟩,⟨Z1815,Z5968,Z1815,Z1815⟩,⟨(R u49 Z2587 49),Z6714,(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨Z293,Z3875,Z7733,Z293⟩,⟨Z1200,(R Z4986 u76 76),Z1200,Z1200⟩,⟨(R u103 Z2007 103),Z6134,(R u103 Z2007 103),(R u103 Z2007 103)⟩,⟨Z2835,Z6830,Z2835,Z2835⟩⟩,⟨⟨Z492,Z4176,Z492,Z492⟩,⟨Z1380,Z5177,Z1380,Z1380⟩,⟨(R Z2211 u44 44),Z6370,(R Z2211 u44 44),(R Z2211 u44 44)⟩,⟨(R Z2997 u126 126),Z7004,(R Z2997 u126 126),(R Z2997 u126 126)⟩⟩,⟨⟨(R Z771 u80 80),(R (R Z4615 u62 62) u126 126),(R Z771 u80 80),(R Z771 u80 80)⟩,⟨(R u93 Z1532 93),Z5589,(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u109 Z2420 109),Z6520,(R u109 Z2420 109),(R u109 Z2420 109)⟩,⟨(R u124 Z3309 124),Z7320,(R u124 Z3309 124),(R u124 Z3309 124)⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3718,Z7580,(R u1 Z104 1)⟩,⟨Z1111,(R Z4852 u72 72),Z1111,Z1111⟩,⟨Z1847,Z6008,Z1847,Z1847⟩,⟨(R u20 Z2638 20),Z6753,(R u20 Z2638 20),(R u20 Z2638 20)⟩⟩,⟨⟨(R u103 Z342 103),(R Z3994 u72 72),Z7775,(R u103 Z342 103)⟩,⟨(R u20 Z1219 20),(R Z5020 u76 76),(R u20 Z1219 20),(R u20 Z1219 20)⟩,⟨Z2041,Z6186,Z2041,Z2041⟩,⟨Z2855,Z6848,Z2855,Z2855⟩⟩,⟨⟨Z531,(R (R Z4246 u62 62) u126 126),Z531,Z531⟩,⟨Z1408,Z5263,Z1408,Z1408⟩,⟨(R u108 Z2270 108),Z6414,(R u108 Z2270 108),(R u108 Z2270 108)⟩,⟨(R u124 Z3079 124),Z7094,(R u124 Z3079 124),(R u124 Z3079 124)⟩⟩,⟨⟨(R u16 Z789 16),(R (R Z4716 u62 62) u126 126),(R u16 Z789 16),(R u16 Z789 16)⟩,⟨Z1606,Z5654,Z1606,Z1606⟩,⟨(R u49 Z2492 49),Z6562,(R u49 Z2492 49),(R u49 Z2492 49)⟩,⟨Z3359,Z7362,Z3359,Z3359⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3472,Z7501,(R u65 Z19 65)⟩,⟨Z927,(R Z4754 u72 72),Z927,Z927⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5754,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2517 113),Z6618,(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨(R (R (R Z188 u72 72) u76 76) u84 84),Z3814,Z7657,(R (R (R Z188 u72 72) u76 76) u84 84)⟩,⟨Z1144,(R (R (R Z4903 u62 62) u72 72) u126 126),Z1144,Z1144⟩,⟨(R u109 (R u103 Z1912 103) 109),Z6054,(R u109 (R u103 Z1912 103) 109),(R u109 (R u103 Z1912 103) 109)⟩,⟨(R Z2758 u62 62),Z6793,(R Z2758 u62 62),(R Z2758 u62 62)⟩⟩,⟨⟨(R u16 Z368 16),(R Z4071 u76 76),(R u16 Z368 16),(R u16 Z368 16)⟩,⟨Z1304,Z5093,Z1304,Z1304⟩,⟨Z2070,Z6240,Z2070,Z2070⟩,⟨Z2879,Z6880,Z2879,Z2879⟩⟩,⟨⟨(R u16 Z570 16),Z4406,(R u16 Z570 16),(R u16 Z570 16)⟩,⟨(R u29 Z1473 29),Z5436,(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u109 Z2320 109),Z6460,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨(R u45 (R u29 Z3121 29) 45),Z7243,(R u45 (R u29 Z3121 29) 45),(R u45 (R u29 Z3121 29) 45)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3589,Z7522,(R u1 Z36 1)⟩,⟨(R u20 Z990 20),(R Z4779 u72 72),(R u20 Z990 20),(R u20 Z990 20)⟩,⟨Z1762,(R (R Z5855 u62 62) u126 126),Z1762,Z1762⟩,⟨(R u113 Z2553 113),Z6676,(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨Z262,Z3848,Z7695,Z262⟩,⟨Z1180,(R (R (R Z4935 u62 62) u76 76) u126 126),Z1180,Z1180⟩,⟨Z1966,Z6090,Z1966,Z1966⟩,⟨(R Z2810 u39 39),Z6813,(R Z2810 u39 39),(R Z2810 u39 39)⟩⟩,⟨⟨Z460,Z4122,Z460,Z460⟩,⟨Z1349,(R (R Z5146 u62 62) u126 126),Z1349,Z1349⟩,⟨Z2171,Z6288,Z2171,Z2171⟩,⟨(R u113 Z2933 113),Z6958,(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨Z696,Z4553,Z696,Z696⟩,⟨(R u93 Z1496 93),Z5532,(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u109 Z2360 109),Z6492,(R u109 Z2360 109),(R u109 Z2360 109)⟩,⟨Z3264,Z7281,Z3264,Z3264⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3653,Z7545,(R u65 Z70 65)⟩,⟨(R u20 Z1006 20),(R (R (R Z4824 u62 62) u72 72) u126 126),(R u20 Z1006 20),(R u20 Z1006 20)⟩,⟨Z1822,Z5980,Z1822,Z1822⟩,⟨(R u113 Z2602 113),Z6723,(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨(R Z297 u72 72),Z3884,Z7740,(R Z297 u72 72)⟩,⟨(R u20 Z1206 20),(R Z4997 u76 76),(R u20 Z1206 20),(R u20 Z1206 20)⟩,⟨(R u103 Z2011 103),Z6148,(R u103 Z2011 103),(R u103 Z2011 103)⟩,⟨Z2843,Z6835,Z2843,Z2843⟩⟩,⟨⟨Z504,Z4187,Z504,Z504⟩,⟨Z1384,Z5211,Z1384,Z1384⟩,⟨(R u108 Z2218 108),Z6382,(R u108 Z2218 108),(R u108 Z2218 108)⟩,⟨(R Z3020 u60 60),Z7029,(R Z3020 u60 60),(R Z3020 u60 60)⟩⟩,⟨⟨Z776,Z4650,Z776,Z776⟩,⟨(R u29 Z1566 29),Z5610,(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R u109 Z2424 109),Z6534,(R u109 Z2424 109),(R u109 Z2424 109)⟩,⟨Z3318,Z7341,Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3737,Z7589,(R u65 Z118 65)⟩,⟨Z1121,(R Z4858 u72 72),Z1121,Z1121⟩,⟨Z1851,Z6016,Z1851,Z1851⟩,⟨(R u124 Z2659 124),Z6758,(R u124 Z2659 124),(R u124 Z2659 124)⟩⟩,⟨⟨(R u103 Z346 103),(R Z4015 u72 72),Z7789,(R u103 Z346 103)⟩,⟨Z1231,(R Z5042 u76 76),Z1231,Z1231⟩,⟨Z2046,Z6194,Z2046,Z2046⟩,⟨Z2859,Z6854,Z2859,Z2859⟩⟩,⟨⟨Z537,Z4316,Z537,Z537⟩,⟨Z1412,(R (R Z5275 u62 62) u126 126),Z1412,Z1412⟩,⟨(R u108 Z2279 108),Z6426,(R u108 Z2279 108),(R u108 Z2279 108)⟩,⟨(R u124 (R u108 Z3084 108) 124),Z7180,(R u124 (R u108 Z3084 108) 124),(R u124 (R u108 Z3084 108) 124)⟩⟩,⟨⟨(R u16 Z793 16),(R (R Z4732 u62 62) u126 126),(R u16 Z793 16),(R u16 Z793 16)⟩,⟨(R u16 Z1626 16),Z5666,(R u16 Z1626 16),(R u16 Z1626 16)⟩,⟨(R u49 Z2498 49),Z6572,(R u49 Z2498 49),(R u49 Z2498 49)⟩,⟨Z3376,Z7371,Z3376,Z3376⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3505,Z7506,(R u65 Z23 65)⟩,⟨(R Z931 u84 84),(R Z4758 u72 72),(R Z931 u84 84),(R Z931 u84 84)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5775,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨Z2522,Z6626,Z2522,Z2522⟩⟩,⟨⟨(R (R (R Z192 u72 72) u76 76) u84 84),Z3820,Z7663,(R (R (R Z192 u72 72) u76 76) u84 84)⟩,⟨Z1148,(R Z4910 u76 76),Z1148,Z1148⟩,⟨Z1940,Z6062,Z1940,Z1940⟩,⟨Z2772,Z6797,Z2772,Z2772⟩⟩,⟨⟨Z372,(R Z4080 u76 76),Z372,Z372⟩,⟨Z1315,Z5117,Z1315,Z1315⟩,⟨(R u109 Z2110 109),Z6252,(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨Z2884,Z6903,Z2884,Z2884⟩⟩,⟨⟨(R u16 Z577 16),Z4450,(R u16 Z577 16),(R u16 Z577 16)⟩,⟨(R u93 Z1484 93),Z5459,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u109 Z2324 109),Z6472,(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z3211,Z7249,Z3211,Z3211⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3632,Z7527,(R u1 Z40 1)⟩,⟨(R u20 Z994 20),(R Z4802 u72 72),(R u20 Z994 20),(R u20 Z994 20)⟩,⟨(R Z1787 u39 39),(R (R Z5871 u62 62) u126 126),(R Z1787 u39 39),(R Z1787 u39 39)⟩,⟨(R u113 Z2557 113),Z6684,(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨Z269,Z3853,Z7700,Z269⟩,⟨Z1184,(R Z4969 u76 76),Z1184,Z1184⟩,⟨Z1971,Z6118,Z1971,Z1971⟩,⟨Z2820,Z6819,Z2820,Z2820⟩⟩,⟨⟨Z472,Z4146,Z472,Z472⟩,⟨Z1356,Z5158,Z1356,Z1356⟩,⟨(R u108 Z2177 108),Z6352,(R u108 Z2177 108),(R u108 Z2177 108)⟩,⟨(R (R Z2967 u60 60) u62 62),Z6971,(R (R Z2967 u60 60) u62 62),(R (R Z2967 u60 60) u62 62)⟩⟩,⟨⟨(R Z719 u80 80),(R (R Z4583 u62 62) u126 126),(R Z719 u80 80),(R Z719 u80 80)⟩,⟨(R u29 Z1502 29),Z5538,(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u45 Z2385 45),Z6500,(R u45 Z2385 45),(R u45 Z2385 45)⟩,⟨Z3284,Z7308,Z3284,Z3284⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3674,Z7556,(R u1 Z89 1)⟩,⟨Z1042,(R (R (R Z4836 u62 62) u72 72) u126 126),Z1042,Z1042⟩,⟨Z1830,Z5988,Z1830,Z1830⟩,⟨(R u113 Z2612 113),Z6731,(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨Z308,(R (R Z3976 u72 72) u76 76),Z7747,Z308⟩,⟨Z1210,(R Z5005 u76 76),Z1210,Z1210⟩,⟨(R u103 Z2022 103),Z6156,(R u103 Z2022 103),(R u103 Z2022 103)⟩,⟨Z2847,Z6839,Z2847,Z2847⟩⟩,⟨⟨(R Z508 u76 76),Z4207,(R Z508 u76 76),(R Z508 u76 76)⟩,⟨Z1391,(R (R Z5233 u62 62) u126 126),Z1391,Z1391⟩,⟨(R u108 Z2223 108),Z6394,(R u108 Z2223 108),(R u108 Z2223 108)⟩,⟨(R u124 Z3029 124),Z7083,(R u124 Z3029 124),(R u124 Z3029 124)⟩⟩,⟨⟨(R u16 Z781 16),Z4680,(R u16 Z781 16),(R u16 Z781 16)⟩,⟨(R u93 Z1581 93),(R (R Z5636 u62 62) u126 126),(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u108 Z2466 108),Z6546,(R u108 Z2466 108),(R u108 Z2466 108)⟩,⟨Z3325,Z7345,Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3765,Z7618,(R u65 Z128 65)⟩,⟨Z1127,(R Z4867 u72 72),Z1127,Z1127⟩,⟨(R u108 Z1855 108),Z6024,(R u108 Z1855 108),(R u108 Z1855 108)⟩,⟨(R u124 Z2671 124),Z6762,(R u124 Z2671 124),(R u124 Z2671 124)⟩⟩,⟨⟨Z356,(R Z4030 u72 72),Z7806,Z356⟩,⟨(R Z1249 u84 84),(R (R (R Z5052 u62 62) u76 76) u126 126),(R Z1249 u84 84),(R Z1249 u84 84)⟩,⟨(R Z2052 u39 39),Z6202,(R Z2052 u39 39),(R Z2052 u39 39)⟩,⟨Z2865,Z6859,Z2865,Z2865⟩⟩,⟨⟨Z555,Z4336,Z555,Z555⟩,⟨(R u20 Z1418 20),Z5294,(R u20 Z1418 20),(R u20 Z1418 20)⟩,⟨(R u108 (R Z2290 u76 76) 108),Z6434,(R u108 (R Z2290 u76 76) 108),(R u108 (R Z2290 u76 76) 108)⟩,⟨(R u124 (R u108 Z3088 108) 124),Z7203,(R u124 (R u108 Z3088 108) 124),(R u124 (R u108 Z3088 108) 124)⟩⟩,⟨⟨(R u16 Z797 16),(R (R Z4737 u72 72) u76 76),(R u16 Z797 16),(R u16 Z797 16)⟩,⟨Z1645,Z5697,Z1645,Z1645⟩,⟨(R u49 Z2505 49),Z6584,(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3386,Z7387,Z3386,Z3386⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p31258 ok31258)
