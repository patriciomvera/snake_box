import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H2_R1_H3_R1_H1_R1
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
private def s37579 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 1007731) (lf 698140415009931276) (lf 57349)) (node (lf 1581213) (lf 783715955829489692) (lf 9076689904751377694788) (lf 1581213)) (node (lf 8389140541) (lf 1144030863786229844) (lf 8389140541) (lf 8389140541)) (node (lf 1827027) (lf 9298077842039919706156) (lf 1827027) (lf 1827027))) (node (node (lf 145136138895364) (lf 3359007) (lf 1071941933398343700) (lf 145136138895364)) (node (lf 1400875) (lf 94568939372588) (lf 1400875) (lf 1400875)) (node (lf 15369674949) (lf 8265006121918684200988) (lf 15369674949) (lf 15369674949)) (node (lf 942147) (lf 9371954891426951331886) (lf 942147) (lf 942147))) (node (node (lf 96217938911367) (lf 3375437) (lf 130852286480432) (lf 96217938911367)) (node (lf 167129056133164) (lf 16106766403) (lf 167129056133164) (lf 167129056133164)) (node (lf 52232238784583) (lf 9297978755151535980574) (lf 52232238784583) (lf 52232238784583)) (node (lf 16040943787) (lf 9372080996614564446262) (lf 16040943787) (lf 16040943787))) (node (node (lf 7896026205551489900690) (lf 3416479) (lf 1108004265991782488) (lf 7896026205551489900690)) (node (lf 93696104730988573316399126) (lf 864785696656195628) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 9002984002601856041108) (lf 1144014372185554998) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 16443662547) (lf 1080987070099095636) (lf 16443662547) (lf 16443662547)))) (node (node (node (lf 1597579) (lf 9335178535360133824700) (lf 1130522263121756172) (lf 1597579)) (node (lf 29140078338053) (lf 774708756708950046) (lf 29140078338053) (lf 29140078338053)) (node (lf 16980091037) (lf 711654508266242076) (lf 16980091037) (lf 16980091037)) (node (lf 8389369941) (lf 9371954890327439704108) (lf 8389369941) (lf 8389369941))) (node (node (lf 11342651529) (lf 3326247) (lf 1062934734277804054) (lf 11342651529)) (node (lf 26941055082509) (lf 954858784151855150) (lf 26941055082509) (lf 26941055082509)) (node (lf 14027382921) (lf 8265105201110486532124) (lf 14027382921) (lf 14027382921)) (node (lf 8929278100447367282850) (lf 7896125296833490157620) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 10134659219) (lf 3408215) (lf 1071957876786708536) (lf 10134659219)) (node (lf 8929043885775664726162) (lf 139654083887171) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 16174948557) (lf 1008893184392675358) (lf 16174948557) (lf 16174948557)) (node (lf 139104127639725) (lf 1080980471687053376) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 14563877013) (lf 89620667891740) (lf 1130537662861443182) (lf 14563877013)) (node (lf 9076653869361651826838) (lf 1008901984243941422) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 103366625961301253300994070) (lf 138549740404814) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 139104664576181) (lf 137997836312584) (lf 139104664576181) (lf 139104664576181)))) (node (node (node (lf 10000343173) (lf 3162371) (lf 85221681004558) (lf 10000343173)) (node (lf 8412490009117514285188) (lf 107214062026798) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 17114341567) (lf 7895981168451274506268) (lf 17114341567) (lf 17114341567)) (node (lf 6510338135) (lf 819750794927980590) (lf 6510338135) (lf 6510338135))) (node (node (lf 9887652997285959254020) (lf 3506485) (lf 137999849750566) (lf 9887652997285959254020)) (node (lf 1062952877763674276) (lf 864791188510081078) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 1053954476615417994) (lf 1134999475678314526) (lf 1053954476615417994) (lf 1053954476615417994)) (node (lf 15369543845) (lf 9298167918430513791028) (lf 15369543845) (lf 15369543845))) (node (node (lf 117108257235077) (lf 3408225) (lf 1107993270875504708) (lf 117108257235077)) (node (lf 134702322573461) (lf 1134992878205894684) (lf 134702322573461) (lf 134702322573461)) (node (lf 16309215443) (lf 783720904437121068) (lf 16309215443) (lf 16309215443)) (node (lf 9298226494919463764140) (lf 1135019264605536332) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 33537050976269) (lf 105563317338147) (lf 6789077440436839301140) (lf 33537050976269)) (node (lf 12953526453) (lf 100065759313974) (lf 12953526453) (lf 12953526453)) (node (lf 9076798001593970114710) (lf 6715398563727063498796) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 13798732086116386390102) (lf 675614719150833672) (lf 13798732086116386390102) (lf 13798732086116386390102)))) (node (node (node (lf 4764852231) (lf 3326217) (lf 1107970730014720014) (lf 4764852231)) (node (lf 127005875364007) (lf 16107503779) (lf 127005875364007) (lf 127005875364007)) (node (lf 581699) (lf 810733700068573212) (lf 581699) (lf 581699)) (node (lf 1843297) (lf 7896125293534955274286) (lf 1843297) (lf 1843297))) (node (node (lf 112711552966797) (lf 3440961) (lf 1107976778201088038) (lf 112711552966797)) (node (lf 91277957943850287122169894) (lf 131954280783936) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 130305886871693) (lf 1080959578684112926) (lf 130305886871693) (lf 130305886871693)) (node (lf 16577781927) (lf 1080976072969388086) (lf 16577781927) (lf 16577781927))) (node (node (lf 47832447049751) (lf 3244397) (lf 138002668781648) (lf 47832447049751)) (node (lf 31339772796951) (lf 94569275523116) (lf 31339772796951) (lf 31339772796951)) (node (lf 102762974726248130400632900) (lf 1008901985317683246) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 140203773452463) (lf 963886874261880910) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 10551960965571011592206) (lf 123158389784672) (lf 936838889426518052) (lf 10551960965571011592206)) (node (lf 2056381) (lf 954875281389813836) (lf 2056381) (lf 2056381)) (node (lf 14564368537) (lf 819749695416352812) (lf 14564368537) (lf 14564368537)) (node (lf 140204310323383) (lf 1130522262853320712) (lf 140204310323383) (lf 140204310323383))))) (node (node (node (node (lf 77978150488493595035746308) (lf 2056435) (lf 1130494775330652172) (lf 77978150488493595035746308)) (node (lf 1843393) (lf 864776894858919964) (lf 9076861048134287851600) (lf 1843393)) (node (lf 4094009373) (lf 1144031963297857622) (lf 4094009373) (lf 4094009373)) (node (lf 1728715) (lf 131952938696748) (lf 1728715) (lf 1728715))) (node (node (lf 17716813828) (lf 3490079) (lf 738675561106538518) (lf 17716813828)) (node (lf 11745468587) (lf 1008900880973979692) (lf 11745468587) (lf 11745468587)) (node (lf 8412670172895966150788) (lf 7822338307344378200092) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 1925349) (lf 819754093462863924) (lf 1925349) (lf 1925349))) (node (node (lf 14026924173) (lf 3408207) (lf 135250333057072) (lf 14026924173)) (node (lf 1466419) (lf 1008922871206674499) (lf 1466419) (lf 1466419)) (node (lf 61028331806735) (lf 7896071241543333707806) (lf 61028331806735) (lf 61028331806735)) (node (lf 68726792478765) (lf 8265060184905422045248) (lf 68726792478765) (lf 68726792478765))) (node (node (lf 10268893333) (lf 3359103) (lf 130852286480488) (lf 10268893333)) (node (lf 135802102669479) (lf 963864888458526764) (lf 135802102669479) (lf 135802102669479)) (node (lf 48934106587207) (lf 963875884648546368) (lf 48934106587207) (lf 48934106587207)) (node (lf 9224480056519836713138) (lf 1144046260975550548) (lf 9224480056519836713138) (lf 9224480056519836713138)))) (node (node (node (lf 1089541) (lf 69826975227967) (lf 1130533258238197772) (lf 1089541)) (node (lf 10773348927598900822020) (lf 810734798842003486) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 4362592303) (lf 1080950782456741916) (lf 4362592303) (lf 4362592303)) (node (lf 8389369885) (lf 6715425586424339398702) (lf 8389369885) (lf 8389369885))) (node (node (lf 9597722763) (lf 3506477) (lf 90170355744804) (lf 9597722763)) (node (lf 33538124849165) (lf 1135002771931029550) (lf 33538124849165) (lf 33538124849165)) (node (lf 14564237449) (lf 1080987066340999196) (lf 14564237449) (lf 14564237449)) (node (lf 7047258181) (lf 954862082686828596) (lf 7047258181) (lf 7047258181))) (node (node (lf 7748434236364146507923) (lf 3211609) (lf 1130512371275055172) (lf 7748434236364146507923)) (node (lf 64324987412517) (lf 92369446961180) (lf 64324987412517) (lf 64324987412517)) (node (lf 16174948557) (lf 1080980469405351966) (lf 16174948557) (lf 16174948557)) (node (lf 132507057823917) (lf 1080981571198697536) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 12416393353) (lf 86871619690526) (lf 7674584199774221926408) (lf 12416393353)) (node (lf 171527639580724) (lf 819754098428919860) (lf 171527639580724) (lf 171527639580724)) (node (lf 119311441649815) (lf 1144030864859971668) (lf 119311441649815) (lf 119311441649815)) (node (lf 16443547861) (lf 138002668584987) (lf 16443547861) (lf 16443547861)))) (node (node (node (lf 11074117765) (lf 3260675) (lf 1130511268139532302) (lf 11074117765)) (node (lf 30239724199943) (lf 105564391891008) (lf 30239724199943) (lf 30239724199943)) (node (lf 12819226783) (lf 6641611578635998052380) (lf 12819226783) (lf 12819226783)) (node (lf 6376054863) (lf 1080963977804431406) (lf 6376054863) (lf 6376054863))) (node (node (lf 10537246859) (lf 3424567) (lf 1130512369261789222) (lf 10537246859)) (node (lf 1433647) (lf 131953609588771) (lf 1433647) (lf 1433647)) (node (lf 42336231399437) (lf 774706002561171486) (lf 42336231399437) (lf 42336231399437)) (node (lf 7047274567) (lf 9372080995515052818484) (lf 7047274567) (lf 7047274567))) (node (node (lf 117110136348821) (lf 3162467) (lf 1130522267014070342) (lf 117110136348821)) (node (lf 134702591025301) (lf 783713206781984798) (lf 134702591025301) (lf 134702591025301)) (node (lf 1744981) (lf 954857690277511212) (lf 1744981) (lf 1744981)) (node (lf 69826438324271) (lf 9298113888429124780108) (lf 69826438324271) (lf 69826438324271))) (node (node (lf 10478164998020038606860) (lf 112160387203139) (lf 7969930269934786052116) (lf 10478164998020038606860)) (node (lf 12953526441) (lf 131953610391606) (lf 12953526441) (lf 12953526441)) (node (lf 123709622509781) (lf 7895990184446622285868) (lf 123709622509781) (lf 123709622509781)) (node (lf 16577880279) (lf 1130494775062216712) (lf 16577880279) (lf 16577880279)))) (node (node (node (lf 9597689991) (lf 3162383) (lf 1130504671472320532) (lf 9597689991)) (node (lf 8486285992611741450374) (lf 138549740404803) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 1630403) (lf 1080962877084827676) (lf 1630403) (lf 1630403)) (node (lf 12986944728738600517712) (lf 954858784151945262) (lf 12986944728738600517712) (lf 12986944728738600517712))) (node (node (lf 43432789794827) (lf 3178821) (lf 138001863180336) (lf 43432789794827)) (node (lf 131403384971431) (lf 1144019866924638272) (lf 131403384971431) (lf 131403384971431)) (node (lf 130306960629957) (lf 7527082316872943042590) (lf 130306960629957) (lf 130306960629957)) (node (lf 197919140266084) (lf 131953609785398) (lf 197919140266084) (lf 197919140266084))) (node (node (lf 118207768879251) (lf 3482023) (lf 1130534362313244752) (lf 118207768879251)) (node (lf 31339772698647) (lf 105564391800896) (lf 31339772698647) (lf 31339772698647)) (node (lf 134704470319301) (lf 864790095776448564) (lf 134704470319301) (lf 134704470319301)) (node (lf 1144046262788341934) (lf 1008923970718318670) (lf 1144046262788341934) (lf 1144046262788341934))) (node (node (lf 10671546511) (lf 138548666662947) (lf 9076734923155465437220) (lf 10671546511)) (node (lf 2056383) (lf 1135019266484961356) (lf 2056383) (lf 2056383)) (node (lf 1777817) (lf 7527136367765052981292) (lf 1777817) (lf 1777817)) (node (lf 16577896633) (lf 1130533257969762312) (lf 16577896633) (lf 16577896633))))) (node (node (node (node (lf 1335429) (lf 8389566525) (lf 1130504670935449612) (lf 1335429)) (node (lf 319523) (lf 107212853329948) (lf 319523) (lf 319523)) (node (lf 12953559221) (lf 138554572472444) (lf 12953559221) (lf 12953559221)) (node (lf 1663131) (lf 1080980470344876076) (lf 1663131) (lf 1663131))) (node (node (lf 10268778631) (lf 3227941) (lf 1130511268676403222) (lf 10268778631)) (node (lf 15772016811) (lf 810743594935025710) (lf 15772016811) (lf 15772016811)) (node (lf 12027736550504384708614) (lf 963856087936253980) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 1925351) (lf 864790089736650804) (lf 1925351) (lf 1925351))) (node (node (lf 1155209) (lf 3211601) (lf 936849887965347896) (lf 1155209)) (node (lf 3691405331) (lf 1008923970718318659) (lf 3691405331) (lf 3691405331)) (node (lf 100949364644900102929465414) (lf 9371810767442782191646) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 13429788191944845590572) (lf 954868679756595264) (lf 13429788191944845590572) (lf 13429788191944845590572))) (node (node (lf 10268893321) (lf 3473791) (lf 135250333057128) (lf 10268893321)) (node (lf 135801968418967) (lf 1144008873553674284) (lf 135801968418967) (lf 135801968418967)) (node (lf 48934106488855) (lf 1144019869743693888) (lf 48934106488855) (lf 48934106488855)) (node (lf 68727329169461) (lf 9371954913417183887446) (lf 68727329169461) (lf 68727329169461)))) (node (node (node (lf 4630585349) (lf 1148555360443547838) (lf 1130537656284774412) (lf 4630585349)) (node (lf 125905692598437) (lf 954849988058832926) (lf 125905692598437) (lf 125905692598437)) (node (lf 4228309023) (lf 1008898685977493532) (lf 4228309023) (lf 4228309023)) (node (lf 14832804045) (lf 7822230230848925761582) (lf 14832804045) (lf 14832804045))) (node (node (lf 13624270987) (lf 3178801) (lf 936838887815544859) (lf 13624270987)) (node (lf 90673421238059478307651596) (lf 918833285130903604) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 114362498449544) (lf 1144046257217454108) (lf 114362498449544) (lf 114362498449544)) (node (lf 7852564549) (lf 1135006070466002996) (lf 7852564549) (lf 7852564549))) (node (node (lf 29139004465157) (lf 3359067) (lf 1130522266879852612) (lf 29139004465157)) (node (lf 64325255864341) (lf 819740904289386524) (lf 64325255864341) (lf 64325255864341)) (node (lf 16175079633) (lf 9298122870339612098590) (lf 16175079633) (lf 16175079633)) (node (lf 139104127590605) (lf 9298167925027583557696) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 1269787) (lf 94568201084972) (lf 828739301008605196) (lf 1269787)) (node (lf 101717107974313) (lf 954862087250280500) (lf 101717107974313) (lf 101717107974313)) (node (lf 135804653068487) (lf 1144031964371599446) (lf 135804653068487) (lf 135804653068487)) (node (lf 139104664461493) (lf 138005084799003) (lf 139104664461493) (lf 139104664461493)))) (node (node (node (lf 13221798021) (lf 3449251) (lf 1130517865209397262) (lf 13221798021)) (node (lf 10847144912192639614982) (lf 11274928163) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 1581121) (lf 783712102304301084) (lf 1581121) (lf 1581121)) (node (lf 6375989279) (lf 7822284274044454305838) (lf 6375989279) (lf 6375989279))) (node (node (lf 10537246853) (lf 3391803) (lf 1130522264866586662) (lf 10537246853)) (node (lf 34637904994343) (lf 918839882200670272) (lf 34637904994343) (lf 34637904994343)) (node (lf 59929625468997) (lf 1080958479172468766) (lf 59929625468997) (lf 59929625468997)) (node (lf 7449927719) (lf 7896071254737473241142) (lf 7449927719) (lf 7449927719))) (node (node (lf 7822230218758660702340) (lf 3211625) (lf 1062958374113345606) (lf 7822230218758660702340)) (node (lf 6936804533563976614036) (lf 918821195603345438) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 64327135158341) (lf 1135001675372658732) (lf 64327135158341) (lf 64327135158341)) (node (lf 13503584176538450182222) (lf 9298122895628379537484) (lf 13503584176538450182222) (lf 13503584176538450182222))) (node (node (lf 12684861581) (lf 116559172534356) (lf 7674593222366639472676) (lf 12684861581)) (node (lf 516147) (lf 105563317452864) (lf 516147) (lf 516147)) (node (lf 15101272279) (lf 7527082324569524437036) (lf 15101272279) (lf 15101272279)) (node (lf 17114783927) (lf 1130504670667014152) (lf 17114783927) (lf 17114783927)))) (node (node (node (lf 10134610055) (lf 3277079) (lf 936830094608564244) (lf 10134610055)) (node (lf 92919941079177) (lf 139651064332414) (lf 92919941079177) (lf 92919941079177)) (node (lf 55531042086981) (lf 7822239228152575868956) (lf 55531042086981) (lf 55531042086981)) (node (lf 1013431976714764496) (lf 1080980470479093806) (lf 1013431976714764496) (lf 1013431976714764496))) (node (node (lf 9961593105863866925062) (lf 3293509) (lf 114357464334384) (lf 9961593105863866925062)) (node (lf 855780147877691534) (lf 954875276826345539) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 8117504253868195217548) (lf 1080962877219045406) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 24160051300) (lf 8265105215404137693238) (lf 24160051300) (lf 24160051300))) (node (node (lf 100615985488019) (lf 3277175) (lf 1130538760359821392) (lf 100615985488019)) (node (lf 65424633258023) (lf 117659019706454) (lf 65424633258023) (lf 65424633258023)) (node (lf 119311307415701) (lf 1008905283852566580) (lf 119311307415701) (lf 119311307415701)) (node (lf 16175186156) (lf 131956428505166) (lf 16175186156) (lf 16175186156))) (node (node (lf 12953313437) (lf 139648916717694) (lf 8781623047872106397734) (lf 12953313437)) (node (lf 1400987) (lf 123155503644750) (lf 1400987) (lf 1400987)) (node (lf 680011) (lf 8265006130714777223212) (lf 680011) (lf 680011)) (node (lf 16510779576) (lf 1130537656016338952) (lf 16510779576) (lf 16510779576))))) (node (node (node (node (lf 1335431) (lf 1139548161054703836) (lf 1130512367516958732) (lf 1335431)) (node (lf 1368227) (lf 131951864864796) (lf 1368227) (lf 1368227)) (node (lf 12685058205) (lf 6420178592157042720796) (lf 12685058205) (lf 12685058205)) (node (lf 6510321741) (lf 9298122878036193493036) (lf 6510321741) (lf 6510321741))) (node (node (lf 11342520453) (lf 3211559) (lf 1130517865746268182) (lf 11342520453)) (node (lf 26941055131685) (lf 918829992434565166) (lf 26941055131685) (lf 26941055131685)) (node (lf 14027382981) (lf 8265096193911231774748) (lf 14027382981) (lf 14027382981)) (node (lf 1990891) (lf 9298023803242437673012) (lf 1990891) (lf 1990891))) (node (node (lf 114358739894408) (lf 3424597) (lf 101165472481336) (lf 114358739894408)) (node (lf 16308936883) (lf 131956428505155) (lf 16308936883) (lf 16308936883)) (node (lf 1712209) (lf 8265060166213724373022) (lf 1712209) (lf 1712209)) (node (lf 139104396091627) (lf 1135012667535769664) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 119307280507017) (lf 3211649) (lf 1099008061853302892) (lf 119307280507017)) (node (lf 7010591510958326464662) (lf 918829991696367662) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 65426781003799) (lf 1135019267558703180) (lf 65426781003799) (lf 65426781003799)) (node (lf 16980549875) (lf 1135039062526099552) (lf 16980549875) (lf 16980549875)))) (node (node (node (lf 2483200005) (lf 8523849793) (lf 675618017685717006) (lf 2483200005)) (node (lf 99517413499013) (lf 1134993975838007326) (lf 99517413499013) (lf 99517413499013)) (node (lf 8523341855) (lf 7084324429206577840156) (lf 8523341855) (lf 8523341855)) (node (lf 14832738461) (lf 9297969756748374245422) (lf 14832738461) (lf 14832738461))) (node (node (lf 42333143932939) (lf 3162419) (lf 90170356203556) (lf 42333143932939)) (node (lf 103915460010125) (lf 1008905279020490804) (lf 103915460010125) (lf 103915460010125)) (node (lf 5302231115) (lf 864783498035593246) (lf 5302231115) (lf 5302231115)) (node (lf 15906676933) (lf 1080981570393391156) (lf 15906676933) (lf 15906676933))) (node (node (lf 99516339626131) (lf 3490139) (lf 1130533261996294212) (lf 99516339626131)) (node (lf 93091568025198314593337380) (lf 954848893110747164) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 5704933395) (lf 9371954882630858309662) (lf 5704933395) (lf 5704933395)) (node (lf 9298240007368016167116) (lf 9372081002112122585152) (lf 9298240007368016167116) (lf 9298240007368016167116))) (node (node (lf 1302683) (lf 107214464548916) (lf 7969741115451901263886) (lf 1302683)) (node (lf 101717107875993) (lf 1135006072345428020) (lf 101717107875993) (lf 101717107875993)) (node (lf 8191327264458147414166) (lf 138554572603516) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 69826975260759) (lf 1130481580922486792) (lf 69826975260759) (lf 69826975260759)))) (node (node (node (lf 2617319431) (lf 3178761) (lf 1062934733740933134) (lf 2617319431)) (node (lf 100616656707719) (lf 123156577935456) (lf 100616656707719) (lf 100616656707719)) (node (lf 12953575609) (lf 1080959578549895196) (lf 12953575609) (lf 12953575609)) (node (lf 15101321375) (lf 9298023799943902789678) (lf 15101321375) (lf 15101321375))) (node (node (lf 13758603405) (lf 3244349) (lf 1130533259983028262) (lf 13758603405)) (node (lf 25841409253391) (lf 954868679756505152) (lf 25841409253391) (lf 25841409253391)) (node (lf 100344827939109294114947084) (lf 783713201815928862) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 16577847527) (lf 9371810780636921724982) (lf 16577847527) (lf 16577847527))) (node (node (lf 30238650327059) (lf 3342697) (lf 1130537660177088582) (lf 30238650327059)) (node (lf 9002857884217955877012) (lf 1008893188150919198) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 48933972254741) (lf 918829992770109486) (lf 48933972254741) (lf 48933972254741)) (node (lf 140203907735783) (lf 9371954907919625748556) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 8117414155484147122316) (lf 117657945423939) (lf 8707691955289546227748) (lf 8117414155484147122316)) (node (lf 1564861) (lf 131954281480256) (lf 1564861) (lf 1564861)) (node (lf 15101272277) (lf 8264952087519248678956) (lf 15101272277) (lf 15101272277)) (node (lf 140204310421719) (lf 1130512367248523272) (lf 140204310421719) (lf 140204310421719)))) (node (node (node (lf 13355901063) (lf 3440925) (lf 81372115697684) (lf 13355901063)) (node (lf 101166412513444) (lf 810742495423397932) (lf 101166412513444) (lf 101166412513444)) (node (lf 11953940561512599404548) (lf 7527136358968959959068) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 827459) (lf 9298122879135705120814) (lf 827459) (lf 827459))) (node (node (lf 10671480967) (lf 3227975) (lf 10402725936) (lf 10671480967)) (node (lf 1071961176664227982) (lf 1144026463994478659) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 8707854109071898083468) (lf 7822239229252087496734) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 16040960235) (lf 9298167919530025418806) (lf 16040960235) (lf 16040960235))) (node (node (lf 118208171532423) (lf 3187075) (lf 1130533263338471512) (lf 118208171532423)) (node (lf 93696104730989123407855654) (lf 139649252262014) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 134704470204565) (lf 918834390816620598) (lf 134704470204565) (lf 134704470204565)) (node (lf 16175169744) (lf 139654083887182) (lf 16175169744) (lf 16175169744))) (node (node (lf 1581215) (lf 92369916755996) (lf 1108015258624950320) (lf 1581215)) (node (lf 1548349) (lf 963886878691082324) (lf 1548349) (lf 1548349)) (node (lf 1810643) (lf 918828887218683948) (lf 1810643) (lf 1810643)) (node (lf 16376332472) (lf 1130481581190922252) (lf 16376332472) (lf 16376332472)))))) (node (node (node (node (node (lf 155653) (lf 1007723) (lf 1130485979237498892) (lf 155653)) (node (lf 1843357) (lf 783712101566103580) (lf 9076861041537218084932) (lf 1843357)) (node (lf 4094074925) (lf 1008923974476496982) (lf 4094074925) (lf 4094074925)) (node (lf 1827019) (lf 954857684640317484) (lf 1827019) (lf 1827019))) (node (node (lf 145136138895364) (lf 3408159) (lf 1130534358286712852) (lf 145136138895364)) (node (lf 3154485291) (lf 107213927071788) (lf 3154485291) (lf 3154485291)) (node (lf 14295801989) (lf 1080969474154692636) (lf 14295801989) (lf 14295801989)) (node (lf 942115) (lf 1135039059170656302) (lf 942115) (lf 942115))) (node (node (lf 783713206178758790) (lf 3391821) (lf 138004682096688) (lf 783713206178758790)) (node (lf 1369129474381430828) (lf 138546787237955) (lf 1369129474381430828) (lf 1369129474381430828)) (node (lf 61028331806791) (lf 7527136360068471586846) (lf 61028331806791) (lf 61028331806791)) (node (lf 9224444023324234301610) (lf 918839882334961728) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 7896026202252887867526) (lf 3441021) (lf 1130538760896692312) (lf 7896026202252887867526)) (node (lf 101717107957927) (lf 918828892184739884) (lf 101717107957927) (lf 101717107957927)) (node (lf 9003002017000365523092) (lf 918839888374759488) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 16577880275) (lf 9298167936022699835476) (lf 16577880275) (lf 16577880275)))) (node (node (node (lf 1335443) (lf 2089087) (lf 85221547245580) (lf 1335443)) (node (lf 55528894341157) (lf 878296495940796446) (lf 55528894341157) (lf 55528894341157)) (node (lf 9298023808193998979228) (lf 7822131141761518780444) (lf 9298023808193998979228) (lf 9298023808193998979228)) (node (lf 6241820701) (lf 1135039059036438572) (lf 6241820701) (lf 6241820701))) (node (node (lf 1006739467) (lf 3375405) (lf 1130533258909286422) (lf 1006739467)) (node (lf 59926672416805) (lf 1008901980485435427) (lf 59926672416805) (lf 59926672416805)) (node (lf 14564253833) (lf 1080981568782778396) (lf 14564253833) (lf 14564253833)) (node (lf 1876069) (lf 8265060178308352278580) (lf 1876069) (lf 1876069))) (node (node (lf 12013707411) (lf 3424599) (lf 1130537659237564472) (lf 12013707411)) (node (lf 1482805) (lf 139654084452478) (lf 1482805) (lf 1482805)) (node (lf 1712333) (lf 131951999172638) (lf 1712333) (lf 1712333)) (node (lf 130307900154029) (lf 9298113881832055013440) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 101715094446217) (lf 85772108062748) (lf 1108016360619688046) (lf 101715094446217)) (node (lf 9076653868811560468630) (lf 131953073520686) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 103367511432038939215151126) (lf 1008922876038611028) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 16980549861) (lf 85221278965768) (lf 16980549861) (lf 16980549861)))) (node (node (node (lf 11074084997) (lf 3187075) (lf 78073580355598) (lf 11074084997)) (node (lf 8412526037914533249156) (lf 98967322124340) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 12819292335) (lf 8264916049926136627228) (lf 12819292335) (lf 12819292335)) (node (lf 6510338127) (lf 7822239238048180518958) (lf 6510338127) (lf 6510338127))) (node (node (lf 9887797112474035109892) (lf 3522869) (lf 882796796832153638) (lf 9887797112474035109892)) (node (lf 1062944631225090188) (lf 954863182198366262) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 1679437) (lf 6641602572536254922782) (lf 1679437) (lf 1679437)) (node (lf 1892455) (lf 9371954894725486215220) (lf 1892455) (lf 1892455))) (node (node (lf 117110136316053) (lf 3473761) (lf 1130538759554515012) (lf 117110136316053)) (node (lf 103916265447573) (lf 1144000077460652060) (lf 103916265447573) (lf 103916265447573)) (node (lf 14430134419) (lf 864785697729937452) (lf 14430134419) (lf 14430134419)) (node (lf 9298240007367613317292) (lf 7896161338824648720460) (lf 9298240007367613317292) (lf 9298240007367613317292))) (node (node (lf 51129237020685) (lf 105564056256576) (lf 7674584206371291693076) (lf 51129237020685)) (node (lf 101716973658265) (lf 954863186761908278) (lf 101716973658265) (lf 101716973658265)) (node (lf 1777753) (lf 7084333445201925619756) (lf 1777753) (lf 1777753)) (node (lf 13798732086116386390070) (lf 1130485978969063432) (lf 13798732086116386390070) (lf 13798732086116386390070)))) (node (node (node (lf 2617434119) (lf 3178765) (lf 1130494775867523092) (lf 2617434119)) (node (lf 127005338427527) (lf 16107503683) (lf 127005338427527) (lf 127005338427527)) (node (lf 614467) (lf 7822230220953321111580) (lf 614467) (lf 614467)) (node (lf 6510338137) (lf 8265060175009817395246) (lf 6510338137) (lf 6510338137))) (node (node (lf 7527046286980775231620) (lf 3506497) (lf 1130538757541249062) (lf 7527046286980775231620)) (node (lf 91277957943850287122169870) (lf 131954483134528) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 130306155323589) (lf 9297942726354516951070) (lf 130306155323589) (lf 130306155323589)) (node (lf 15503777959) (lf 954863182198456374) (lf 15503777959) (lf 15503777959))) (node (node (lf 10256632915856606773254) (lf 3309933) (lf 1062963871671484496) (lf 10256632915856606773254)) (node (lf 65424767508531) (lf 95668787150894) (lf 65424767508531) (lf 65424767508531)) (node (lf 102762089264516544363790356) (lf 131953073651758) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 1144046262788374758) (lf 1008922871206674510) (lf 1144046262788374758) (lf 1144046262788374758))) (node (node (lf 10551960982613777399830) (lf 16107462808) (lf 8707800041680603316260) (lf 10551960982613777399830)) (node (lf 1564851) (lf 963882480644571212) (lf 1564851) (lf 1564851)) (node (lf 14564368537) (lf 7822239236948668891180) (lf 14564368537) (lf 14564368537)) (node (lf 140204310192311) (lf 85221278810120) (lf 140204310192311) (lf 140204310192311))))) (node (node (node (node (lf 1106053) (lf 2056427) (lf 85221546786828) (lf 1106053)) (node (lf 1008911880251736216) (lf 918820090991370268) (lf 9076861052532334362712) (lf 1008911880251736216)) (node (lf 8389107757) (lf 131956428963936) (lf 8389107757) (lf 8389107757)) (node (lf 2056403) (lf 1135001672419491884) (lf 2056403) (lf 2056403))) (node (node (lf 11342520455) (lf 3522847) (lf 747682760361295894) (lf 11342520455)) (node (lf 11611234443) (lf 131952938606636) (lf 11611234443) (lf 11611234443)) (node (lf 1630279) (lf 8265060165114212745244) (lf 1630279) (lf 1630279)) (node (lf 1990885) (lf 8264961099116549947444) (lf 1990885) (lf 1990885))) (node (node (lf 1171593) (lf 3457359) (lf 138005219033136) (lf 1171593)) (node (lf 3691421747) (lf 131955623100483) (lf 3691421747) (lf 3691421747)) (node (lf 43435743043599) (lf 8265006123018195828766) (lf 43435743043599) (lf 43435743043599)) (node (lf 59930162339885) (lf 1080976073640476736) (lf 59930162339885) (lf 59930162339885))) (node (node (lf 84122774184073) (lf 3383707) (lf 138004682096744) (lf 84122774184073)) (node (lf 135802102669463) (lf 1008900884732313644) (lf 135802102669463) (lf 135802102669463)) (node (lf 65426915254355) (lf 1008911880922333248) (lf 65426915254355) (lf 65426915254355)) (node (lf 2007157) (lf 9372081013107238862932) (lf 2007157) (lf 2007157)))) (node (node (node (lf 872488965) (lf 115457101795695841518534718) (lf 1071941932861472780) (lf 872488965)) (node (lf 88255274414894044026257412) (lf 819741998096760862) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 4362592287) (lf 9297870667660967264284) (lf 4362592287) (lf 4362592287)) (node (lf 15101305045) (lf 7084360467899201519662) (lf 15101305045) (lf 15101305045))) (node (node (lf 11476770955) (lf 3359023) (lf 882795697320525860) (lf 11476770955)) (node (lf 59926403915789) (lf 1135014320159031342) (lf 59926403915789) (lf 59926403915789)) (node (lf 14564335753) (lf 9298167905236374257692) (lf 14564335753) (lf 14564335753)) (node (lf 7047258149) (lf 963869282075787316) (lf 7047258149) (lf 7047258149))) (node (node (lf 1220629) (lf 3277145) (lf 936856485035114564) (lf 1220629)) (node (lf 64324987412501) (lf 774704908015599644) (lf 64324987412501) (lf 64324987412501)) (node (lf 16175079633) (lf 9298113863140357341214) (lf 16175079633) (lf 16175079633)) (node (lf 139104396091597) (lf 9298122889031309770816) (lf 139104396091597) (lf 139104396091597))) (node (node (lf 14564139161) (lf 107212988153886) (lf 9076861008551869251592) (lf 14564139161)) (node (lf 171528109367350) (lf 864790094702706740) (lf 171528109367350) (lf 171528109367350)) (node (lf 135804250415255) (lf 1008923975550238806) (lf 135804250415255) (lf 135804250415255)) (node (lf 16443547829) (lf 10402881640) (lf 16443547829) (lf 16443547829)))) (node (node (node (lf 13221601413) (lf 3285391) (lf 891797947900542990) (lf 13221601413)) (node (lf 56628540203047) (lf 107215269986368) (lf 56628540203047) (lf 56628540203047)) (node (lf 17114325167) (lf 6715398554930970476572) (lf 17114325167) (lf 17114325167)) (node (lf 8523604055) (lf 9297978763947629002798) (lf 8523604055) (lf 8523604055))) (node (node (lf 11610988683) (lf 3178809) (lf 936839992360697894) (lf 11610988683)) (node (lf 26941189349415) (lf 131953609695286) (lf 26941189349415) (lf 26941189349415)) (node (lf 59928820162629) (lf 7822194193255813709854) (lf 59928820162629) (lf 59928820162629)) (node (lf 7047274535) (lf 7527136373262611120182) (lf 7047274535) (lf 7047274535))) (node (node (lf 6641530511650192507012) (lf 3195235) (lf 108862053875782) (lf 6641530511650192507012)) (node (lf 103915996881045) (lf 810734804546256926) (lf 103915996881045) (lf 103915996881045)) (node (lf 48933972369477) (lf 963864889532268588) (lf 48933972369477) (lf 48933972369477)) (node (lf 69826438291535) (lf 9371900864724097204300) (lf 69826438291535) (lf 69826438291535))) (node (node (lf 85837127663780156267462668) (lf 112163273506892) (lf 7674584207470803320854) (lf 85837127663780156267462668)) (node (lf 12953526425) (lf 1135007171857055798) (lf 12953526425) (lf 12953526425)) (node (lf 14564384981) (lf 8264925065921484406828) (lf 14564384981) (lf 14564384981)) (node (lf 16577880247) (lf 85221278351368) (lf 16577880247) (lf 16577880247)))) (node (node (node (lf 10134560903) (lf 3211535) (lf 1130511268542185492) (lf 10134560903)) (node (lf 8486322021408760414342) (lf 138551552704636) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 1663171) (lf 7084369465202851627036) (lf 1663171) (lf 1663171)) (node (lf 15101321433) (lf 963865983540903982) (lf 15101321433) (lf 15101321433))) (node (node (lf 25840603750407) (lf 3195205) (lf 108862053597232) (lf 25840603750407)) (node (lf 105015105872015) (lf 1144021520621748288) (lf 105015105872015) (lf 105015105872015)) (node (lf 121509793800333) (lf 7822230222052832739358) (lf 121509793800333) (lf 121509793800333)) (node (lf 197919140266084) (lf 1135007169977630774) (lf 197919140266084) (lf 197919140266084))) (node (node (lf 100615582834823) (lf 3195253) (lf 1098992668690514000) (lf 100615582834823)) (node (lf 65424767508519) (lf 112161461567564) (lf 65424767508519) (lf 65424767508519)) (node (lf 117112149942421) (lf 918833291304992820) (lf 117112149942421) (lf 117112149942421)) (node (lf 1144045712696983726) (lf 131955757334606) (lf 1144045712696983726) (lf 1144045712696983726))) (node (node (lf 14966579351) (lf 138549405089916) (lf 9076861023945032040484) (lf 14966579351)) (node (lf 1466539) (lf 1144026465739718732) (lf 1466539) (lf 1466539)) (node (lf 761931) (lf 864785691690139692) (lf 761931) (lf 761931)) (node (lf 16577667257) (lf 1071941932593037320) (lf 16577667257) (lf 16577667257))))) (node (node (node (node (lf 1597573) (lf 68727329366077) (lf 882790748511567884) (lf 1597573)) (node (lf 352291) (lf 954848888547205148) (lf 352291) (lf 352291)) (node (lf 12953559213) (lf 139654084100222) (lf 12953559213) (lf 12953559213)) (node (lf 9224371956932425629850) (lf 9298113870836938735660) (lf 9224371956932425629850) (lf 9224371956932425629850))) (node (node (lf 11342520453) (lf 3309861) (lf 891797948437413910) (lf 11342520453)) (node (lf 15771984011) (lf 819750794189783086) (lf 15771984011) (lf 15771984011)) (node (lf 15503909063) (lf 1008892084881047580) (lf 15503909063) (lf 15503909063)) (node (lf 1990887) (lf 7896071253637961613364) (lf 1990887) (lf 1990887))) (node (node (lf 14026907785) (lf 3244369) (lf 1130517868027969592) (lf 14026907785)) (node (lf 92487031301390908245950482) (lf 131955757334595) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 100948774286038799349235726) (lf 918821190637289502) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 13429720636300764741676) (lf 963875879145553984) (lf 13429720636300764741676) (lf 13429720636300764741676))) (node (node (lf 12416393367) (lf 3506559) (lf 138005219033192) (lf 12416393367)) (node (lf 105015642742935) (lf 810743600639279150) (lf 105015642742935) (lf 105015642742935)) (node (lf 65426915254295) (lf 954875282463555660) (lf 65426915254295) (lf 65426915254295)) (node (lf 13724936101522781798484) (lf 1135039061855010902) (lf 13724936101522781798484) (lf 13724936101522781798484)))) (node (node (node (lf 1409392645) (lf 1148555359906676926) (lf 1107970729880502284) (lf 1409392645)) (node (lf 99517145063557) (lf 963857187447791646) (lf 99517145063557) (lf 99517145063557)) (node (lf 8523341879) (lf 131952670900252) (lf 8523341879) (lf 8523341879)) (node (lf 16980353237) (lf 7896017207143898185774) (lf 16980353237) (lf 16980353237))) (node (node (lf 7453250302387237781643) (lf 3211569) (lf 936838892849070116) (lf 7453250302387237781643)) (node (lf 90673421238057828838834188) (lf 98961281540148) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 118760544960648) (lf 9372080982320913285148) (lf 118760544960648) (lf 118760544960648)) (node (lf 7852564517) (lf 8265096207105371308084) (lf 7852564517) (lf 7852564517))) (node (node (lf 46732801187861) (lf 3391835) (lf 107762542248004) (lf 46732801187861)) (node (lf 64325524299797) (lf 864776900563173404) (lf 64325524299797) (lf 64325524299797)) (node (lf 1728595) (lf 9371909846634584522782) (lf 1728595) (lf 1728595)) (node (lf 139104127590573) (lf 9371954901322555981888) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 237595) (lf 95667712712750) (lf 8707691942095406694412) (lf 237595)) (node (lf 12416639157) (lf 963869286505037876) (lf 12416639157) (lf 12416639157)) (node (lf 122609976533143) (lf 131956429095008) (lf 122609976533143) (lf 122609976533143)) (node (lf 139104664330421) (lf 698134917183275016) (lf 139104664330421) (lf 139104664330421)))) (node (node (node (lf 1105927) (lf 3482023) (lf 972862741193359374) (lf 1105927)) (node (lf 100617059377319) (lf 11275624526) (lf 100617059377319) (lf 100617059377319)) (node (lf 4362575921) (lf 7822203199355556839452) (lf 4362575921) (lf 4362575921)) (node (lf 8523603999) (lf 7896071250339426730030) (lf 8523603999) (lf 8523603999))) (node (node (lf 11610988677) (lf 3473723) (lf 91269867831334) (lf 11610988677)) (node (lf 26941189316623) (lf 918841539252813888) (lf 26941189316623) (lf 26941189316623)) (node (lf 59928551661581) (lf 9297933719155262193694) (lf 59928551661581) (lf 59928551661581)) (node (lf 7986798663) (lf 8265006136212335362102) (lf 7986798663) (lf 7986798663))) (node (node (lf 7822230220957683957892) (lf 3228009) (lf 1130533262130511942) (lf 7822230220957683957892)) (node (lf 9002857885867424759972) (lf 86871619780638) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 46734814781461) (lf 1144008874627416108) (lf 46734814781461) (lf 46734814781461)) (node (lf 13503584176538450182190) (lf 9371909871923351961676) (lf 13503584176538450182190) (lf 13503584176538450182190))) (node (node (lf 14832345229) (lf 116558433779779) (lf 828752495148138532) (lf 14832345229)) (node (lf 1007679) (lf 954868684320047168) (lf 1007679) (lf 1007679)) (node (lf 1777879) (lf 810742496161595436) (lf 1777879) (lf 1777879)) (node (lf 16577781975) (lf 882790748243132424) (lf 16577781975) (lf 16577781975)))) (node (node (node (lf 11208351879) (lf 3326231) (lf 1130517865612050452) (lf 11208351879)) (node (lf 101716168335497) (lf 783720896249823267) (lf 101716168335497) (lf 101716168335497)) (node (lf 46734412128261) (lf 7896026204447548293148) (lf 46734412128261) (lf 46734412128261)) (node (lf 843877) (lf 9298113871936450363438) (lf 843877) (lf 843877))) (node (node (lf 9961593105864873598982) (lf 3342661) (lf 138002668585008) (lf 9961593105864873598982)) (node (lf 1071961176664260774) (lf 963882476215304259) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 8707800064226900869260) (lf 9297969747952281223198) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 1925227) (lf 1080981570527608886) (lf 1925227) (lf 1925227))) (node (node (lf 118208171532435) (lf 3309943) (lf 118757658525784) (lf 118208171532435)) (node (lf 65424633258007) (lf 123156577845344) (lf 65424633258007) (lf 65424633258007)) (node (lf 134704738771093) (lf 131953476304948) (lf 134704738771093) (lf 134704738771093)) (node (lf 132507124990160) (lf 1135030259721961550) (lf 132507124990160) (lf 132507124990160))) (node (node (lf 15100797085) (lf 139648178307139) (lf 9076861025044543668262) (lf 15100797085)) (node (lf 2056363) (lf 16107372622) (lf 2056363) (lf 2056363)) (node (lf 1007699) (lf 1080969475228434476) (lf 1007699) (lf 1007699)) (node (lf 135256306548920) (lf 1107970729612066824) (lf 135256306548920) (lf 135256306548920))))) (node (node (node (node (lf 1597575) (lf 1139548161054703804) (lf 936833944040112140) (lf 1597575)) (node (lf 1400995) (lf 1134992876326379548) (lf 1400995) (lf 1400995)) (node (lf 16980091061) (lf 6641539521041959993372) (lf 16980091061) (lf 16980091061)) (node (lf 8389402717) (lf 9371909854331165917228) (lf 8389402717) (lf 8389402717))) (node (node (lf 11342651529) (lf 3227943) (lf 85222218334230) (lf 11342651529)) (node (lf 26941055131661) (lf 918841538044854318) (lf 26941055131661) (lf 26941055131661)) (node (lf 14564253893) (lf 1080980469271134236) (lf 14564253893) (lf 14564253893)) (node (lf 1925315) (lf 9371810779537410097204) (lf 1925315) (lf 1925315))) (node (node (lf 1204243) (lf 3473749) (lf 138001058168888) (lf 1204243)) (node (lf 12282388627) (lf 1135030259721961539) (lf 12282388627) (lf 12282388627)) (node (lf 53331750412365) (lf 1080976071358775326) (lf 53331750412365) (lf 53331750412365)) (node (lf 132507057873101) (lf 1144019866924728384) (lf 132507057873101) (lf 132507057873101))) (node (node (lf 119309428007063) (lf 3244417) (lf 1130537662727225452) (lf 119309428007063)) (node (lf 9076653869361651925158) (lf 95667712802862) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 65427317907527) (lf 1144026466813460556) (lf 65427317907527) (lf 65427317907527)) (node (lf 16443662549) (lf 1144046261780856928) (lf 16443662549) (lf 16443662549)))) (node (node (node (lf 4630683653) (lf 8523620417) (lf 738675560569667598) (lf 4630683653)) (node (lf 125906229502117) (lf 94569275613228) (lf 125906229502117) (lf 125906229502117)) (node (lf 12953575607) (lf 7527046286976412385308) (lf 12953575607) (lf 12953575607)) (node (lf 16980353181) (lf 9371756733043346669614) (lf 16980353181) (lf 16980353181))) (node (node (lf 42333143932933) (lf 3375413) (lf 1062939682415673380) (lf 42333143932933)) (node (lf 130304812884133) (lf 131953475477556) (lf 130304812884133) (lf 130304812884133)) (node (lf 5302214667) (lf 918826693564137502) (lf 5302214667) (lf 5302214667)) (node (lf 15906676901) (lf 9298122882434240004148) (lf 15906676901) (lf 15906676901))) (node (node (lf 117108525670547) (lf 3539291) (lf 1071964473856475204) (lf 117108525670547)) (node (lf 93091568025198314593337364) (lf 963856092365504540) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 14430150867) (lf 1135039058096914462) (lf 14430150867) (lf 14430150867)) (node (lf 9298240007368016167084) (lf 963882476215320652) (lf 9298240007368016167084) (lf 9298240007368016167084))) (node (node (lf 1269907) (lf 100066498117686) (lf 972855590743572494) (lf 1269907)) (node (lf 12416639145) (lf 1144013271600185396) (lf 12416639145) (lf 12416639145)) (node (lf 9076798002144061571222) (lf 139654084231294) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 65428660084791) (lf 698139315229851656) (lf 65428660084791) (lf 65428660084791)))) (node (node (node (lf 4764803079) (lf 3211529) (lf 1071941932995690510) (lf 4764803079)) (node (lf 127005875314855) (lf 123156577386563) (lf 127005875314855) (lf 127005875314855)) (node (lf 12953559225) (lf 9297942725255005323292) (lf 12953559225) (lf 12953559225)) (node (lf 17114587351) (lf 9371810776238875213870) (lf 17114587351) (lf 17114587351))) (node (node (lf 13758734477) (lf 3350935) (lf 1071947981182058534) (lf 13758734477)) (node (lf 61026049810471) (lf 963875879145463872) (lf 61026049810471) (lf 61026049810471)) (node (lf 100344827939107644646129676) (lf 7822203200455068467230) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 16040911047) (lf 918834384776822838) (lf 16040911047) (lf 16040911047))) (node (node (lf 47830836371475) (lf 3457387) (lf 1107994370387132486) (lf 47830836371475)) (node (lf 9002857885867424645268) (lf 131951999778846) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 64327403610133) (lf 95668786544686) (lf 64327403610133) (lf 64327403610133)) (node (lf 132507192058031) (lf 1135039061183922252) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 1302559) (lf 117660831645782) (lf 7674728330355460833316) (lf 1302559)) (node (lf 1548467) (lf 1135012669415194688) (lf 1548467) (lf 1548467)) (node (lf 15101272277) (lf 1080962878158569516) (lf 15101272277) (lf 15101272277)) (node (lf 140204310421687) (lf 936833943771676680) (lf 140204310421687) (lf 140204310421687)))) (node (node (node (lf 13356032135) (lf 3473693) (lf 137998642249748) (lf 13356032135)) (node (lf 92919873962120) (lf 864785690951942188) (lf 92919873962120) (lf 92919873962120)) (node (lf 11953940565910645915652) (lf 864776895597117468) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 827427) (lf 9371909855430677545006) (lf 827427) (lf 827427))) (node (node (lf 11745222791) (lf 3260743) (lf 16845176880) (lf 11745222791)) (node (lf 35737416622125) (lf 116553870327875) (lf 35737416622125) (lf 35737416622125)) (node (lf 44535523139655) (lf 7896026205547059920926) (lf 44535523139655) (lf 44535523139655)) (node (lf 15906726091) (lf 9371954895824997842998) (lf 15906726091) (lf 15906726091))) (node (node (lf 118209782210711) (lf 3219847) (lf 1071975468972752984) (lf 118209782210711)) (node (lf 93696104730989123407855638) (lf 783720903363379244) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 9003002018649834406084) (lf 1008906383364194358) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 1990771) (lf 1144052852273938510) (lf 1990771) (lf 1990771))) (node (node (lf 1843359) (lf 774704902311346204) (lf 7305793459875714990136) (lf 1843359)) (node (lf 4362575925) (lf 1008922874964869204) (lf 4362575925) (lf 4362575925)) (node (lf 1810635) (lf 7822338316140471222316) (lf 1810635) (lf 1810635)) (node (lf 2056315) (lf 698139315498287116) (lf 2056315) (lf 2056315)))))) (node (node (node (node (node (lf 286725) (lf 2072827) (lf 738675560435449868) (lf 286725)) (node (lf 1581209) (lf 878297595318222876) (lf 7969930297422576746566) (lf 1581209)) (node (lf 4094074909) (lf 131955757875286) (lf 4094074909) (lf 4094074909)) (node (lf 2056415) (lf 963864884029276204) (lf 2056415) (lf 2056415))) (node (node (lf 145136138895364) (lf 3440927) (lf 1130537656821645332) (lf 145136138895364)) (node (lf 7181033515) (lf 954857684640227372) (lf 7181033515) (lf 7181033515)) (node (lf 125908377247941) (lf 9298023790048298139676) (lf 125908377247941) (lf 125908377247941)) (node (lf 106994141370981130044981282) (lf 1144046258425413678) (lf 106994141370981130044981282) (lf 106994141370981130044981282))) (node (node (lf 9597722761) (lf 3457357) (lf 134150821412912) (lf 9597722761)) (node (lf 167130062790702) (lf 963886874261880899) (lf 167130062790702) (lf 167130062790702)) (node (lf 44535523106831) (lf 864777995108745246) (lf 44535523106831) (lf 44535523106831)) (node (lf 1941613) (lf 7822338327135587500096) (lf 1941613) (lf 1941613))) (node (node (lf 7896026205551489900678) (lf 3506557) (lf 129752774836328) (lf 7896026205551489900678)) (node (lf 105015777091751) (lf 94568201175084) (lf 105015777091751) (lf 105015777091751)) (node (lf 9003002018649834291348) (lf 105564391194688) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 16577880243) (lf 9371954912317672259668) (lf 16577880243) (lf 16577880243)))) (node (node (node (lf 1597587) (lf 8523800687) (lf 137998105378828) (lf 1597587)) (node (lf 10773132750418740527108) (lf 783713199668355102) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 1564735) (lf 7895918118056491204636) (lf 1564735) (lf 1564735)) (node (lf 8389369933) (lf 1144046258291195948) (lf 8389369933) (lf 8389369933))) (node (node (lf 2885787659) (lf 3391789) (lf 1071941933532561430) (lf 2885787659)) (node (lf 33538393350157) (lf 1008901980485607470) (lf 33538393350157) (lf 33538393350157)) (node (lf 14564335813) (lf 9298122869240100470812) (lf 14564335813) (lf 14564335813)) (node (lf 7315726437) (lf 1080976072835170356) (lf 7315726437) (lf 7315726437))) (node (node (lf 12013723795) (lf 3539287) (lf 891820488761327684) (lf 12013723795)) (node (lf 31339638579237) (lf 1144052852273938499) (lf 31339638579237) (lf 31339638579237)) (node (lf 132506252353741) (lf 1134993975838097438) (lf 132506252353741) (lf 132506252353741)) (node (lf 139104396091621) (lf 9371900858127027437632) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 119307280490633) (lf 107212853936156) (lf 1130538762373087342) (lf 119307280490633)) (node (lf 1515577) (lf 1135002773810544686) (lf 1515577) (lf 1515577)) (node (lf 103367511432038389123694614) (lf 131955623788628) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 16980549845) (lf 85221547401228) (lf 16980549845) (lf 16980549845)))) (node (node (node (lf 13221568645) (lf 3195139) (lf 137998239137806) (lf 13221568645)) (node (lf 8412526040113556504708) (lf 100066832859171) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 12819292319) (lf 1080958479038251036) (lf 12819292319) (lf 12819292319)) (node (lf 8523620447) (lf 7896026214343152943150) (lf 8523620447) (lf 8523620447))) (node (node (lf 9887797121270128132100) (lf 3359031) (lf 1130511269750145062) (lf 9887797121270128132100)) (node (lf 1062952877763674252) (lf 963870381587324982) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 44535388921925) (lf 7084324430306089467934) (lf 44535388921925) (lf 44535388921925)) (node (lf 7449944167) (lf 1135039059573309492) (lf 7449944167) (lf 7449944167))) (node (node (lf 99516339626117) (lf 3514795) (lf 936857584546742342) (lf 99516339626117)) (node (lf 101716973625493) (lf 92369581178910) (lf 101716973625493) (lf 101716973625493)) (node (lf 16309182611) (lf 918828893258481708) (lf 16309182611) (lf 16309182611)) (node (lf 1957999) (lf 8265096220299510841420) (lf 1957999) (lf 1957999))) (node (node (lf 10478020865789331144716) (lf 105563317362752) (lf 7674737328758622568468) (lf 10478020865789331144716)) (node (lf 12416622761) (lf 963870386016665654) (lf 12416622761) (lf 12416622761)) (node (lf 53332287348821) (lf 783720898397323308) (lf 53332287348821) (lf 53332287348821)) (node (lf 13798700558169410289718) (lf 738675560167014408) (lf 13798700558169410289718) (lf 13798700558169410289718)))) (node (node (node (lf 4764917767) (lf 3195149) (lf 85222083657748) (lf 4764917767)) (node (lf 6715398561535624495238) (lf 16107724968) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 680003) (lf 7896017197248293535772) (lf 680003) (lf 680003)) (node (lf 6510321753) (lf 1080976072432517166) (lf 6510321753) (lf 6510321753))) (node (node (lf 1171471) (lf 3522881) (lf 101165472088112) (lf 1171471)) (node (lf 91277957943849737030778894) (lf 1135012667535679552) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 114912724033677) (lf 9371729702649489375262) (lf 114912724033677) (lf 114912724033677)) (node (lf 1108016365720617126) (lf 963870381587415094) (lf 1108016365720617126) (lf 1108016365720617126))) (node (node (lf 10256777044238822162438) (lf 3162479) (lf 1130533262801600592) (lf 10256777044238822162438)) (node (lf 34638441930775) (lf 98967322034228) (lf 34638441930775) (lf 34638441930775)) (node (lf 102762974726248130400632852) (lf 1135002774884286510) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 1080995317913796782) (lf 131955623100494) (lf 1080995317913796782) (lf 1080995317913796782))) (node (node (lf 10551960982613777399822) (lf 16107372611) (lf 8781587017975575740452) (lf 10551960982613777399822)) (node (lf 1564843) (lf 1008918476918358092) (lf 1564843) (lf 1564843)) (node (lf 1843417) (lf 8264961094718503436332) (lf 1843417) (lf 1843417)) (node (lf 9372058511608756486326) (lf 137997836943368) (lf 9372058511608756486326) (lf 9372058511608756486326))))) (node (node (node (node (lf 1138821) (lf 2072701) (lf 137998104920076) (lf 1138821)) (node (lf 1335331) (lf 918841536836894748) (lf 1108015258624950376) (lf 1335331)) (node (lf 8389107741) (lf 1135030261601239136) (lf 8389107741) (lf 8389107741)) (node (lf 1728667) (lf 7896161321232462676012) (lf 1728667) (lf 1728667))) (node (node (lf 1122439) (lf 3178789) (lf 1130494776001740822) (lf 1122439)) (node (lf 15772000427) (lf 131954482970668) (lf 15772000427) (lf 15772000427)) (node (lf 12027736550504854511682) (lf 1080976071224557596) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 1876163) (lf 1080963978207084596) (lf 1876163) (lf 1876163))) (node (node (lf 14026924169) (lf 3539279) (lf 1130511270958104632) (lf 14026924169)) (node (lf 3557187603) (lf 1135023662652096579) (lf 3557187603) (lf 3557187603)) (node (lf 52232104501263) (lf 1080969474288910366) (lf 52232104501263) (lf 52232104501263)) (node (lf 68726792233005) (lf 9298077853035035983936) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 101715094462613) (lf 3408255) (lf 134150821412968) (lf 101715094462613)) (node (lf 100617327796375) (lf 131952939302956) (lf 100617327796375) (lf 100617327796375)) (node (lf 48934106587159) (lf 131954281611328) (lf 48934106587159) (lf 48934106587159)) (node (lf 68727329415221) (lf 1080987070233313366) (lf 68727329415221) (lf 68727329415221)))) (node (node (node (lf 1409359877) (lf 1148555360443678942) (lf 1130534357749841932) (lf 1409359877)) (node (lf 99517413531813) (lf 864777994370547742) (lf 99517413531813) (lf 99517413531813)) (node (lf 8523358271) (lf 783718704608559132) (lf 8523358271) (lf 8523358271)) (node (lf 15101305037) (lf 7527082325669036064814) (lf 15101305037) (lf 15101305037))) (node (node (lf 13624254603) (lf 3457327) (lf 891802896575283236) (lf 13624254603)) (node (lf 90671650296583557193433100) (lf 819754092724666420) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 118761216065732) (lf 9371954881531346681884) (lf 118761216065732) (lf 118761216065732)) (node (lf 7315693637) (lf 1008905279020580916) (lf 7315693637) (lf 7315693637))) (node (node (lf 29139004465171) (lf 3293529) (lf 1130517868833275972) (lf 29139004465171)) (node (lf 33538930286613) (lf 783712107270357020) (lf 33538930286613) (lf 33538930286613)) (node (lf 1843409) (lf 8265105202209998159902) (lf 1843409) (lf 1843409)) (node (lf 139104396091565) (lf 9371909865326282195008) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 119309428007049) (lf 11275624600) (lf 6789140486433576091660) (lf 119309428007049)) (node (lf 171528109367348) (lf 918833290231250996) (lf 171528109367348) (lf 171528109367348)) (node (lf 135804116164807) (lf 131955758006358) (lf 135804116164807) (lf 135804116164807)) (node (lf 16443416757) (lf 129752774959212) (lf 16443416757) (lf 16443416757)))) (node (node (node (lf 11074183301) (lf 3293443) (lf 1130512367651176462) (lf 11074183301)) (node (lf 10847144912193109418018) (lf 112161461657676) (lf 10847144912193109418018) (lf 10847144912193109418018)) (node (lf 17114325151) (lf 7084333436405832597532) (lf 17114325151) (lf 17114325151)) (node (lf 6376054815) (lf 7527136368864564609070) (lf 6376054815) (lf 6376054815))) (node (node (lf 13758472331) (lf 3277113) (lf 1130517866820010022) (lf 13758472331)) (node (lf 26941189349391) (lf 1135007169977540662) (lf 26941189349391) (lf 26941189349391)) (node (lf 44535388872717) (lf 7895981169550786134046) (lf 44535388872717) (lf 44535388872717)) (node (lf 7986864231) (lf 864791189248278582) (lf 7986864231) (lf 7986864231))) (node (node (lf 7822122132367603810436) (lf 3309923) (lf 108859906392134) (lf 7822122132367603810436)) (node (lf 134702859460773) (lf 819742003801014302) (lf 134702859460773) (lf 134702859460773)) (node (lf 64327403610195) (lf 1008900885806055468) (lf 64327403610195) (lf 64327403610195)) (node (lf 69826438291503) (lf 8265105227498765598796) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 10537312397) (lf 10939990094) (lf 828744798566744086) (lf 10537312397)) (node (lf 12416524441) (lf 1144014371111813174) (lf 12416524441) (lf 12416524441)) (node (lf 14564384981) (lf 1080959579623637036) (lf 14564384981) (lf 14564384981)) (node (lf 17114783975) (lf 137997836484616) (lf 17114783975) (lf 17114783975)))) (node (node (node (lf 11208302727) (lf 3244303) (lf 891794098334777364) (lf 11208302727)) (node (lf 8486322024707295297670) (lf 139649252352126) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 1728707) (lf 7527091322972686172188) (lf 1728707) (lf 1728707)) (node (lf 15101305049) (lf 7896161322331974303790) (lf 15101305049) (lf 15101305049))) (node (node (lf 43433863667727) (lf 3227973) (lf 138001997414448) (lf 43433863667727)) (node (lf 131404458746023) (lf 112161125417036) (lf 131404458746023) (lf 131404458746023)) (node (lf 130305886822541) (lf 7896017198347805163550) (lf 130305886822541) (lf 130305886822541)) (node (lf 197919140266084) (lf 8265096208204882935862) (lf 197919140266084) (lf 197919140266084))) (node (node (lf 118207768879239) (lf 3162487) (lf 1130537660848177232) (lf 118207768879239)) (node (lf 65424767508503) (lf 11275534414) (lf 65424767508503) (lf 65424767508503)) (node (lf 121510599237829) (lf 98967321428020) (lf 121510599237829) (lf 121510599237829)) (node (lf 132507192107217) (lf 1135024762163740750) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 8191210140077751713934) (lf 138548666662979) (lf 972868784883105830) (lf 8191210140077751713934)) (node (lf 1466523) (lf 116558433779790) (lf 1466523) (lf 1466523)) (node (lf 1007709) (lf 7822284272944942678060) (lf 1007709) (lf 1007709)) (node (lf 16443449529) (lf 1130534357481406472) (lf 16443449529) (lf 16443449529))))) (node (node (node (node (lf 1138823) (lf 114852565098911132447113276) (lf 1130511268005314572) (lf 1138823)) (node (lf 417827) (lf 963856087936163868) (lf 417827) (lf 417827)) (node (lf 16980123837) (lf 1144052854018785404) (lf 16980123837) (lf 16980123837)) (node (lf 1810525) (lf 8265105209906579554348) (lf 1810525) (lf 1810525))) (node (node (lf 1122437) (lf 3326245) (lf 1130512368188047382) (lf 1122437)) (node (lf 8633859947400709554314) (lf 864786790463569966) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 14430036103) (lf 131951864954908) (lf 14430036103) (lf 14430036103)) (node (lf 1892547) (lf 8265006135112823734324) (lf 1892547) (lf 1892547))) (node (node (lf 1712269) (lf 3375445) (lf 972878682836893752) (lf 1712269)) (node (lf 12282405043) (lf 1135024762163740739) (lf 12282405043) (lf 12282405043)) (node (lf 100949364644900102929465358) (lf 7822338308443889827870) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 13429788191944845393964) (lf 1008911876090347584) (lf 13429788191944845393964) (lf 13429788191944845393964))) (node (node (lf 14563877015) (lf 3539327) (lf 1071986464089030764) (lf 14563877015)) (node (lf 135802505322663) (lf 819750799894036526) (lf 135802505322663) (lf 135802505322663)) (node (lf 65426781003847) (lf 1008918477992099916) (lf 65426781003847) (lf 65426781003847)) (node (lf 13724936101522781798452) (lf 1144046261109768278) (lf 13724936101522781798452) (lf 13724936101522781798452)))) (node (node (node (lf 2483134469) (lf 9408965512754617893054) (lf 1130538755796418572) (lf 2483134469)) (node (lf 125906229469349) (lf 1008893184392585246) (lf 125906229469349) (lf 125906229469349)) (node (lf 4228243487) (lf 1134999475544096796) (lf 4228243487) (lf 4228243487)) (node (lf 14832803997) (lf 8264952088618760306734) (lf 14832803997) (lf 14832803997))) (node (node (lf 1155085) (lf 3244337) (lf 936838890701586468) (lf 1155085)) (node (lf 95119232770189) (lf 954862082686738484) (lf 95119232770189) (lf 95119232770189)) (node (lf 118761216065672) (lf 774711505488019486) (lf 118761216065672) (lf 118761216065672)) (node (lf 6778560549) (lf 1080980470881746996) (lf 6778560549) (lf 6778560549))) (node (node (lf 99516071190675) (lf 3440987) (lf 138001863475268) (lf 99516071190675)) (node (lf 64324987297813) (lf 918820096091717660) (lf 64324987297813) (lf 64324987297813)) (node (lf 5839167571) (lf 1080987066475216926) (lf 5839167571) (lf 5839167571)) (node (lf 130307497500845) (lf 1135039060378615872) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 253979) (lf 98966986489908) (lf 9076861010750892507148) (lf 253979)) (node (lf 106115288719529) (lf 1008905282778824756) (lf 106115288719529) (lf 106115288719529)) (node (lf 135804116066455) (lf 1135030262674980960) (lf 135804116066455) (lf 135804116066455)) (node (lf 9298262528114529304756) (lf 1130480481410842632) (lf 9298262528114529304756) (lf 9298262528114529304756)))) (node (node (node (lf 1006706695) (lf 3514795) (lf 85221681463310) (lf 1006706695)) (node (lf 96218610196615) (lf 13087604814) (lf 96218610196615) (lf 96218610196615)) (node (lf 4362543153) (lf 7895990175650529263644) (lf 4362543153) (lf 4362543153)) (node (lf 15101321431) (lf 8265006131814288850990) (lf 15101321431) (lf 15101321431))) (node (node (lf 13758472325) (lf 3506491) (lf 137999850209318) (lf 13758472325)) (node (lf 61026184060967) (lf 105558351306816) (lf 61026184060967) (lf 61026184060967)) (node (lf 100344827939109294114947140) (lf 6641611579735509680158) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 7986798631) (lf 1080969475899523126) (lf 7986798631) (lf 7986798631))) (node (node (lf 7822230220957885309060) (lf 3260777) (lf 1071965573368102982) (lf 7822230220957885309060)) (node (lf 9002857885867424759956) (lf 954849992622374942) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 64327135158293) (lf 819750800967778350) (lf 64327135158293) (lf 64327135158293)) (node (lf 140203907735787) (lf 1080987069562224716) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 14832607389) (lf 116561320018004) (lf 936838887815643172) (lf 14832607389)) (node (lf 417835) (lf 963875883574804544) (lf 417835) (lf 417835)) (node (lf 14564384921) (lf 7822230229749414133804) (lf 14564384921) (lf 14564384921)) (node (lf 16577781943) (lf 1130511267736879112) (lf 16577781943) (lf 16577781943)))) (node (node (node (lf 13355835527) (lf 3375389) (lf 1130522263658627092) (lf 13355835527)) (node (lf 101716168319113) (lf 783720904101576748) (lf 101716168319113) (lf 101716168319113)) (node (lf 11953940565911115702338) (lf 8264961085922410414108) (lf 11953940565911115702338) (lf 11953940565911115702338)) (node (lf 876645) (lf 8265105211006091182126) (lf 876645) (lf 876645))) (node (node (lf 10671480971) (lf 3162439) (lf 118757658394672) (lf 10671480971)) (node (lf 1071952929991475342) (lf 1008918473160097859) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 8707854109071898132620) (lf 7084369466302363254814) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 7449976939) (lf 9298122883533751631926) (lf 7449976939) (lf 7449976939))) (node (node (lf 118209782145171) (lf 3342711) (lf 138003205652568) (lf 118209782145171)) (node (lf 65424633159703) (lf 16107503768) (lf 65424633159703) (lf 65424633159703)) (node (lf 134705007206597) (lf 1144013272673927220) (lf 134705007206597) (lf 134705007206597)) (node (lf 132507124990160) (lf 1144037459110920270) (lf 132507124990160) (lf 132507124990160))) (node (node (lf 1302681) (lf 139651064201342) (lf 1062950674377408560) (lf 1302681)) (node (lf 2056347) (lf 138548666662990) (lf 2056347) (lf 2056347)) (node (lf 104576584825608356753915930) (lf 9298023798844391161900) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 135256306548920) (lf 1130538755527983112) (lf 135256306548920) (lf 135256306548920))))) (node (node (node (node (lf 1204363) (lf 1139548161054572732) (lf 1130517865075179532) (lf 1204363)) (node (lf 1466531) (lf 1144000075715338268) (lf 1466531) (lf 1466531)) (node (lf 12684992669) (lf 6715326497336932417564) (lf 12684992669) (lf 12684992669)) (node (lf 6510321693) (lf 1080987067414741036) (lf 6510321693) (lf 6510321693))) (node (node (lf 1253513) (lf 3260711) (lf 82471627325462) (lf 1253513)) (node (lf 24741897609229) (lf 95668451000366) (lf 24741897609229) (lf 24741897609229)) (node (lf 13356277897) (lf 9298113862040845713436) (lf 13356277897) (lf 13356277897)) (node (lf 1925283) (lf 918833285265195060) (lf 1925283) (lf 1925283))) (node (node (lf 1543675923) (lf 3539285) (lf 1062950677531951160) (lf 1543675923)) (node (lf 16308953267) (lf 1144037459110920259) (lf 16308953267) (lf 16308953267)) (node (lf 184723389923404) (lf 9298077834343338311710) (lf 184723389923404) (lf 184723389923404)) (node (lf 132507057873069) (lf 7896161332227578953792) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 10268876937) (lf 11275624515) (lf 1108015261108060268) (lf 10268876937)) (node (lf 9076653869361651925142) (lf 954858788715397166) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 65426780905495) (lf 123156577386574) (lf 65426780905495) (lf 65426780905495)) (node (lf 16443662517) (lf 9372081019704308629600) (lf 16443662517) (lf 16443662517)))) (node (node (node (lf 4630814725) (lf 8389402689) (lf 747682759824424974) (lf 4630814725)) (node (lf 125905692565637) (lf 107213927809068) (lf 125905692565637) (lf 125905692565637)) (node (lf 12953575599) (lf 774704903049543708) (lf 12953575599) (lf 12953575599)) (node (lf 9298167940976408625308) (lf 7084369475098456277038) (lf 9298167940976408625308) (lf 9298167940976408625308))) (node (node (lf 42334217674757) (lf 3391797) (lf 1071946881670430756) (lf 42334217674757)) (node (lf 130303739076749) (lf 1135006070465912884) (lf 130303739076749) (lf 130303739076749)) (node (lf 15772262603) (lf 1008898686111711262) (lf 15772262603) (lf 15772262603)) (node (lf 16443547845) (lf 9371909858729212428340) (lf 16443547845) (lf 16443547845))) (node (node (lf 117110136283283) (lf 3318163) (lf 1130534361507938372) (lf 117110136283283)) (node (lf 93091568025196665124454420) (lf 1008892088639291420) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 16309199059) (lf 1144046257351671838) (lf 16309199059) (lf 16309199059)) (node (lf 8855504637150434525356) (lf 1008918473160114252) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 1269899) (lf 100065759223862) (lf 8781623034677966864398) (lf 1269899)) (node (lf 12416639129) (lf 864791194214334518) (lf 12416639129) (lf 12416639129)) (node (lf 9076770979996205891734) (lf 1144052855092527228) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 69826975162423) (lf 1130484879457419272) (lf 69826975162423) (lf 69826975162423)))) (node (node (node (lf 1543626759) (lf 3227913) (lf 1130534357884059662) (lf 1543626759)) (node (lf 127004935774343) (lf 123158389915744) (lf 127004935774343) (lf 127004935774343)) (node (lf 106115624304824) (lf 7084360458003596869660) (lf 106115624304824) (lf 106115624304824)) (node (lf 14967038111) (lf 918829986730311726) (lf 14967038111) (lf 14967038111))) (node (node (lf 112710479093893) (lf 3375425) (lf 1130534359494672422) (lf 112710479093893)) (node (lf 61026049777679) (lf 1008911876090257472) (lf 61026049777679) (lf 61026049777679)) (node (lf 130305886871749) (lf 7895990176750040891422) (lf 130305886871749) (lf 130305886871749)) (node (lf 16040911015) (lf 7822338321638029361206) (lf 16040911015) (lf 16040911015))) (node (node (lf 47832446984211) (lf 3539307) (lf 1130522267685158992) (lf 47832446984211)) (node (lf 1499191) (lf 1134993977717522462) (lf 1499191) (lf 1499191)) (node (lf 51132995510293) (lf 954858789789138990) (lf 51132995510293) (lf 51132995510293)) (node (lf 140203907735727) (lf 1144046260438679628) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 34636696838159) (lf 123155503644707) (lf 7674737337554715590692) (lf 34636696838159)) (node (lf 1548459) (lf 1144019868669952064) (lf 1548459) (lf 1548459)) (node (lf 123709622493337) (lf 9297969755648862617644) (lf 123709622493337) (lf 123709622493337)) (node (lf 135805995245751) (lf 1130517864806744072) (lf 135805995245751) (lf 135805995245751)))) (node (node (node (lf 7305658333200028598407) (lf 3490077) (lf 1062934734143586324) (lf 7305658333200028598407)) (node (lf 101166412513416) (lf 918828892922937388) (lf 101166412513416) (lf 101166412513416)) (node (lf 14295867589) (lf 7822284264148849655836) (lf 14295867589) (lf 14295867589)) (node (lf 843843) (lf 1080987067548958766) (lf 843843) (lf 843843))) (node (node (lf 11745353871) (lf 3293511) (lf 129752774836272) (lf 11745353871)) (node (lf 1369129474381430828) (lf 117653516173379) (lf 1369129474381430828) (lf 1369129474381430828)) (node (lf 61028331806795) (lf 8264961087021922041886) (lf 61028331806795) (lf 61028331806795)) (node (lf 15906726059) (lf 1135039059707527222) (lf 15906726059) (lf 15906726059))) (node (node (lf 6715326495144419672198) (lf 3375485) (lf 1130534362850115672) (lf 6715326495144419672198)) (node (lf 93696104703966975552176150) (lf 810742501127651372) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 8117540287063797563540) (lf 131953610522678) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 7986913395) (lf 8265105231896812109908) (lf 7986913395) (lf 7986913395))) (node (node (lf 1286297) (lf 878296495806578716) (lf 7674737355146901635140) (lf 1286297)) (node (lf 4362575917) (lf 131955623657556) (lf 4362575917) (lf 4362575917)) (node (lf 2056413) (lf 8265060173910305767468) (lf 2056413) (lf 2056413)) (node (lf 1024123) (lf 666609718919331852) (lf 1024123) (lf 1024123)))))) (node (node (node (node (node (lf 548871) (lf 2089211) (lf 747682759690207244) (lf 548871)) (node (lf 1843353) (lf 819740898585133084) (lf 9076861042636729712710) (lf 1843353)) (node (lf 8389107765) (lf 1135024764043100246) (lf 8389107765) (lf 8389107765)) (node (lf 1826971) (lf 1008900880974069804) (lf 1826971) (lf 1826971))) (node (node (lf 17716813830) (lf 3473695) (lf 1130538756333289492) (lf 17716813830)) (node (lf 7181000715) (lf 963864884029186092) (lf 7181000715) (lf 7181000715)) (node (lf 117111747289221) (lf 9371810766343270563868) (lf 117111747289221) (lf 117111747289221)) (node (lf 1892581) (lf 9372080992216517935150) (lf 1892581) (lf 1892581))) (node (node (lf 1171597) (lf 3359055) (lf 138005084799024) (lf 1171597)) (node (lf 167130062790700) (lf 963886881576763476) (lf 167130062790700) (lf 167130062790700)) (node (lf 61029271347279) (lf 7822284265248361283614) (lf 61029271347279) (lf 61029271347279)) (node (lf 68726792478797) (lf 7896125303430559924288) (lf 68726792478797) (lf 68726792478797))) (node (node (lf 7896026205551422750854) (lf 3539325) (lf 138004547862632) (lf 7896026205551422750854)) (node (lf 101717107859607) (lf 954857689203769388) (lf 101717107859607) (lf 101717107859607)) (node (lf 1761367) (lf 954868685393788992) (lf 1761367) (lf 1761367)) (node (lf 16309182643) (lf 1135039061720793172) (lf 16309182643) (lf 16309182643)))) (node (node (node (lf 7158066364012550996100) (lf 69826975227999) (lf 1062934733606715404) (lf 7158066364012550996100)) (node (lf 10773348923200854310916) (lf 783713201077731358) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 4362592311) (lf 8264852999531353325596) (lf 4362592311) (lf 4362592311)) (node (lf 6241755165) (lf 9372080991117006307372) (lf 6241755165) (lf 6241755165))) (node (node (lf 5033271307) (lf 3457325) (lf 747687708499165220) (lf 5033271307)) (node (lf 59926672416781) (lf 131953072824366) (lf 59926672416781) (lf 59926672416781)) (node (lf 14027366537) (lf 9371909845535072895004) (lf 14027366537) (lf 14027366537)) (node (lf 7852597349) (lf 9298077846437966217268) (lf 7852597349) (lf 7852597349))) (node (node (lf 14161207443) (lf 3178841) (lf 891820486613844036) (lf 14161207443)) (node (lf 31339638579221) (lf 711654513232298012) (lf 31339638579221) (lf 31339638579221)) (node (lf 15101206733) (lf 8265096195010743402526) (lf 15101206733) (lf 15101206733)) (node (lf 132507057823949) (lf 8265105220901695832128) (lf 132507057823949) (lf 132507057823949))) (node (node (lf 119309428007061) (lf 89620802109470) (lf 1130538762775740532) (lf 119309428007061)) (node (lf 35737953558581) (lf 1144009973065302062) (lf 35737953558581) (lf 35737953558581)) (node (lf 135804250415303) (lf 1135023665605214292) (lf 135804250415303) (lf 135804250415303)) (node (lf 16980549813) (lf 10402881584) (lf 16980549813) (lf 16980549813)))) (node (node (node (lf 10000375941) (lf 3219847) (lf 882790748645785614) (lf 10000375941)) (node (lf 1368103) (lf 100066833752118) (lf 1368103) (lf 1368103)) (node (lf 17114325175) (lf 9297933718055750565916) (lf 17114325175) (lf 17114325175)) (node (lf 6510338079) (lf 8264961095818015064110) (lf 6510338079) (lf 6510338079))) (node (node (lf 9887797121271134789636) (lf 3408183) (lf 891803996086911014) (lf 9887797121271134789636)) (node (lf 1062952877763625100) (lf 1008906378532118582) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 59928551710789) (lf 7527046288075924013086) (lf 59928551710789) (lf 59928551710789)) (node (lf 7986815079) (lf 1144046258828066868) (lf 7986815079) (lf 7986815079))) (node (node (lf 117108525670533) (lf 3539297) (lf 1130517868967493702) (lf 117108525670533)) (node (lf 134702591025317) (lf 774706007527227422) (lf 134702591025317) (lf 134702591025317)) (node (lf 8929188018558074372242) (lf 94569274916908) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 69826438324303) (lf 1080980472492359756) (lf 69826438324303) (lf 69826438324303))) (node (node (lf 10478164998020038606868) (lf 107215269855296) (lf 7969885233938512265236) (lf 10478164998020038606868)) (node (lf 12416622745) (lf 1008906382290452534) (lf 12416622745) (lf 12416622745)) (node (lf 189121973370964) (lf 7822203208151649861676) (lf 189121973370964) (lf 189121973370964)) (node (lf 17114783987) (lf 747682759421771784) (lf 17114783987) (lf 17114783987)))) (node (node (node (lf 4765048839) (lf 3244301) (lf 137998641790996) (lf 4765048839)) (node (lf 8486322024707362447522) (lf 138549740724348) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 1614019) (lf 8264952078723155656732) (lf 1614019) (lf 1614019)) (node (lf 6510288977) (lf 9298077843139431333934) (lf 6510288977) (lf 6510288977))) (node (node (lf 25840603750411) (lf 3547567) (lf 107762541953072) (lf 25840603750411)) (node (lf 96218744414351) (lf 1135014321366990912) (lf 96218744414351) (lf 96218744414351)) (node (lf 130306155323533) (lf 7084360459103108497438) (lf 130306155323533) (lf 130306155323533)) (node (lf 197919140266084) (lf 1008906378532208694) (lf 197919140266084) (lf 197919140266084))) (node (node (lf 100615582834835) (lf 3285391) (lf 1071971070926241872) (lf 100615582834835)) (node (lf 65425170178103) (lf 100066833662006) (lf 65425170178103) (lf 65425170178103)) (node (lf 102762974726246480931749908) (lf 1144009974139043886) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 1144046262788374702) (lf 1135023662652096590) (lf 1144046262788374702) (lf 1144046262788374702))) (node (node (lf 86441664369572064459407374) (lf 16107724952) (lf 9002947946860493013028) (lf 86441664369572064459407374)) (node (lf 1564827) (lf 131955086786636) (lf 1564827) (lf 1564827)) (node (lf 15101272217) (lf 1080963977670213676) (lf 15101272217) (lf 15101272217)) (node (lf 16577896665) (lf 1062934733338279944) (lf 16577896665) (lf 16577896665))))) (node (node (node (node (lf 1204357) (lf 8389566573) (lf 828747552983023628) (lf 1204357)) (node (lf 303139) (lf 85767142006812) (lf 303139) (lf 303139)) (node (lf 95509714830349899516968988) (lf 1144037460855996512) (lf 95509714830349899516968988) (lf 95509714830349899516968988)) (node (lf 2056395) (lf 8265096202707324796972) (lf 2056395) (lf 2056395))) (node (node (lf 92919001325703) (lf 3195173) (lf 85222217875478) (lf 92919001325703)) (node (lf 11745452171) (lf 1144008871808360492) (lf 11745452171) (lf 11745452171)) (node (lf 12027736546106338197510) (lf 9298077833243826683932) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 1876131) (lf 7527136372163099492404) (lf 1876131) (lf 1876131))) (node (node (lf 1712271) (lf 3178833) (lf 1130512370469748792) (lf 1712271)) (node (lf 7717953587) (lf 1144030862041055299) (lf 7717953587) (lf 7717953587)) (node (lf 61028197523471) (lf 9298023791147809767454) (lf 61028197523471) (lf 61028197523471)) (node (lf 13429788191944845590604) (lf 9371864829330008408128) (lf 13429788191944845590604) (lf 13429788191944845590604))) (node (node (lf 119307280507029) (lf 3441023) (lf 138005084799080) (lf 119307280507029)) (node (lf 135801968418983) (lf 1135001674298916908) (lf 135801968418983) (lf 135801968418983)) (node (lf 65426915254343) (lf 1135012670488936512) (lf 65426915254343) (lf 65426915254343)) (node (lf 68727329300533) (lf 9298167937122211463254) (lf 68727329300533) (lf 68727329300533)))) (node (node (node (lf 2483101701) (lf 1148555360443678910) (lf 1098963530625744908) (lf 2483101701)) (node (lf 95119098552453) (lf 86866653634590) (lf 95119098552453) (lf 95119098552453)) (node (lf 4228309039) (lf 864783497901375516) (lf 4228309039) (lf 4228309039)) (node (lf 16980386013) (lf 810743595673223214) (lf 16980386013) (lf 16980386013))) (node (node (lf 11476787339) (lf 3506479) (lf 1130512369127571492) (lf 11476787339)) (node (lf 90673421238059478307651620) (lf 864790088998453300) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 972891882010476680) (lf 1135039057962696732) (lf 972891882010476680) (lf 972891882010476680)) (node (lf 7315693605) (lf 131953475567668) (lf 7315693605) (lf 7315693605))) (node (node (lf 46732801122323) (lf 3342681) (lf 972885282054144068) (lf 46732801122323)) (node (lf 31339638464533) (lf 810733705034629148) (lf 31339638464533) (lf 31339638464533)) (node (lf 1974481) (lf 1080981568916996126) (lf 1974481) (lf 1974481)) (node (lf 132507057627309) (lf 1080987068756918336) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 7969822186296669536392) (lf 13087604888) (lf 7674584201973245181964) (lf 7969822186296669536392)) (node (lf 106115288719541) (lf 98966247686196) (lf 106115288719541) (lf 106115288719541)) (node (lf 118211661586583) (lf 1135024765116842070) (lf 118211661586583) (lf 118211661586583)) (node (lf 139104664461525) (lf 138004682096667) (lf 139104664461525) (lf 139104664461525)))) (node (node (node (lf 13221666949) (lf 3350935) (lf 936833944174329870) (lf 13221666949)) (node (lf 10847144907794593103878) (lf 112163273637964) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 9371810785588483047582) (lf 7527055294175667142684) (lf 9371810785588483047582) (lf 9371810785588483047582)) (node (lf 8523604047) (lf 864786791201767470) (lf 8523604047) (lf 8523604047))) (node (node (lf 112710479093899) (lf 3359035) (lf 972868789379727398) (lf 112710479093899)) (node (lf 61026184060971) (lf 1144014369366499382) (lf 61026184060971) (lf 61026184060971)) (node (lf 59928820162573) (lf 8264916051025648255006) (lf 59928820162573) (lf 59928820162573)) (node (lf 7449927751) (lf 7822284278442500816950) (lf 7449927751) (lf 7449927751))) (node (node (lf 7822230220957885309074) (lf 3178857) (lf 138001997692998) (lf 7822230220957885309074)) (node (lf 134702322458773) (lf 864778000074801182) (lf 134702322458773) (lf 134702322458773)) (node (lf 48933972369429) (lf 131952939434028) (lf 48933972369429) (lf 48933972369429)) (node (lf 69826438094895) (lf 1080981572004003916) (lf 69826438094895) (lf 69826438094895))) (node (node (lf 12684861589) (lf 10201186371) (lf 9076861016248450646038) (lf 12684861589)) (node (lf 7084382990303170461848) (lf 918839887301017664) (lf 7084382990303170461848) (lf 7084382990303170461848)) (node (lf 119311441764505) (lf 7084360466799689891884) (lf 119311441764505) (lf 119311441764505)) (node (lf 17114783959) (lf 828747552714588168) (lf 17114783959) (lf 17114783959)))) (node (node (node (lf 13355786375) (lf 3162391) (lf 1130512368053829652) (lf 13355786375)) (node (lf 101716168335525) (lf 139649252048963) (lf 101716168335525) (lf 101716168335525)) (node (lf 1613893) (lf 819740899323330588) (lf 1613893) (lf 1613893)) (node (lf 15101272273) (lf 8265096203806836424750) (lf 15101272273) (lf 15101272273))) (node (node (lf 9961448981879698046982) (lf 3260741) (lf 114359611818032) (lf 9961448981879698046982)) (node (lf 131403384938639) (lf 112163272900684) (lf 131403384938639) (lf 131403384938639)) (node (lf 8707854109071898132676) (lf 8264952079822667284510) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 24160051302) (lf 1080980471015964726) (lf 24160051302) (lf 24160051302))) (node (node (lf 118209782161559) (lf 3252619) (lf 1107999867945271376) (lf 118209782161559)) (node (lf 30239992635415) (lf 116559508078676) (lf 30239992635415) (lf 30239992635415)) (node (lf 134704738771141) (lf 954862088324022324) (lf 134704738771141) (lf 134704738771141)) (node (lf 132507124990160) (lf 1144031961552699470) (lf 132507124990160) (lf 132507124990160))) (node (node (lf 1302685) (lf 138551552573564) (lf 7305793449980110340134) (lf 1302685)) (node (lf 2056371) (lf 117657945423950) (lf 2056371) (lf 2056371)) (node (lf 1007711) (lf 7896071249239915102252) (lf 1007711) (lf 1007711)) (node (lf 16510779608) (lf 1098963530357309448) (lf 16510779608) (lf 16510779608))))) (node (node (node (node (lf 1204359) (lf 139104664527037) (lf 891797947766325260) (lf 1204359)) (node (lf 1351843) (lf 1008892084880957468) (lf 1351843) (lf 1351843)) (node (lf 12685058221) (lf 6346391615862070296604) (lf 12685058221) (lf 12685058221)) (node (lf 6510321749) (lf 1080981569856520236) (lf 6510321749) (lf 6510321749))) (node (node (lf 92919001325701) (lf 3162407) (lf 936833944711200790) (lf 92919001325701)) (node (lf 1417261) (lf 878307492130979886) (lf 1417261) (lf 1417261)) (node (lf 1035945575395639430) (lf 1134992876326469660) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 1892515) (lf 1080969475765305396) (lf 1892515) (lf 1892515))) (node (node (lf 1712265) (lf 3391829) (lf 1130522266074546232) (lf 1712265)) (node (lf 12148170899) (lf 1144031961552699459) (lf 12148170899) (lf 12148170899)) (node (lf 100949364644899552838074382) (lf 7896125284738862252062) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 13429788191944442740780) (lf 131954280874048) (lf 13429788191944442740780) (lf 13429788191944442740780))) (node (node (lf 101715094462601) (lf 3178881) (lf 1130534364192292972) (lf 101715094462601)) (node (lf 135801968320663) (lf 864786796167823406) (lf 135801968320663) (lf 135801968320663)) (node (lf 47834326425623) (lf 131955086917708) (lf 47834326425623) (lf 47834326425623)) (node (lf 13724904574675183108148) (lf 9372081014206750490710) (lf 13724904574675183108148) (lf 13724904574675183108148)))) (node (node (node (lf 4630618117) (lf 8523849825) (lf 698140415144149006) (lf 4630618117)) (node (lf 125905424130181) (lf 131951999082526) (lf 125905424130181) (lf 125905424130181)) (node (lf 8523341871) (lf 1144006674798854172) (lf 8523341871) (lf 8523341871)) (node (lf 16980353229) (lf 1080962878292787246) (lf 16980353229) (lf 16980353229))) (node (node (lf 24740957888523) (lf 3309873) (lf 1130517866685792292) (lf 24740957888523)) (node (lf 130303739125925) (lf 963869282075697204) (lf 130303739125925) (lf 130303739125925)) (node (lf 118761216049288) (lf 783718704742776862) (lf 118761216049288) (lf 118761216049288)) (node (lf 16443613413) (lf 8265105214304626065460) (lf 16443613413) (lf 16443613413))) (node (node (lf 117108257235091) (lf 3473755) (lf 1062957274601717828) (lf 117108257235091)) (node (lf 93089501971846011145191444) (lf 85772108152860) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 7718215763) (lf 9298167906335885885470) (lf 7718215763) (lf 7718215763)) (node (lf 139104127393965) (lf 1144046259633373248) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 1286299) (lf 98966247596084) (lf 7674584203072756809742) (lf 1286299)) (node (lf 12953526455) (lf 131953476173876) (lf 12953526455) (lf 12953526455)) (node (lf 9076798002144061571270) (lf 1144037461929738336) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 2023543) (lf 698136016694919176) (lf 2023543) (lf 2023543)))) (node (node (node (lf 1543577607) (lf 3547567) (lf 137998239596558) (lf 1543577607)) (node (lf 127005338443943) (lf 117659019165763) (lf 127005338443943) (lf 127005338443943)) (node (lf 11806208975238779568176) (lf 8264925057125391384604) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 17114603743) (lf 1080969475362652206) (lf 17114603743) (lf 17114603743))) (node (node (lf 11611119757) (lf 3522875) (lf 1062940781927301158) (lf 11611119757)) (node (lf 61026184060943) (lf 107215269249088) (lf 61026184060943) (lf 61026184060943)) (node (lf 100344237589254090412032012) (lf 7084333437505344225310) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 6912794663) (lf 9298023804341949300790) (lf 6912794663) (lf 6912794663))) (node (node (lf 1237015) (lf 3309929) (lf 1130534361642156102) (lf 1237015)) (node (lf 9002839869819446395028) (lf 963857191877132318) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 64327403610181) (lf 864786797241565230) (lf 64327403610181) (lf 64327403610181)) (node (lf 132507192090799) (lf 9298167931624653324364) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 121506572181645) (lf 117658684162134) (lf 7674674287159932289060) (lf 121506572181645)) (node (lf 94905178124558540946620442) (lf 1008911879848591424) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 14564384921) (lf 7896017206044386557996) (lf 14564384921) (lf 14564384921)) (node (lf 16577650871) (lf 891797947497889800) (lf 16577650871) (lf 16577650871)))) (node (node (node (lf 11208417415) (lf 3391773) (lf 85222084116500) (lf 11208417415)) (node (lf 828755251310133384) (lf 878297596391964716) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 11953868503918561476612) (lf 1080963976596471836) (lf 11953868503918561476612) (lf 11953868503918561476612)) (node (lf 942181) (lf 1080981569990737966) (lf 942181) (lf 942181))) (node (node (lf 11745222795) (lf 3211591) (lf 138003205521456) (lf 11745222795)) (node (lf 1071961176664260750) (lf 131955086164035) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 8707854107422429315212) (lf 7527091324072197799966) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 109412288176133265261412394) (lf 1080987068085829686) (lf 109412288176133265261412394) (lf 109412288176133265261412394))) (node (node (lf 100615985488007) (lf 3449251) (lf 1062968269717995608) (lf 100615985488007)) (node (lf 93694038668630720082395158) (lf 138549740634236) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 121510330671253) (lf 864791195288076342) (lf 121510330671253) (lf 121510330671253)) (node (lf 16175186128) (lf 138554572243022) (lf 16175186128) (lf 16175186128))) (node (node (lf 12953313433) (lf 711654507528044572) (lf 1071975465952673840) (lf 12953313433)) (node (lf 9224227824150015983770) (lf 139648178307150) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 1827037) (lf 9371810775139363586092) (lf 1827037) (lf 1827037)) (node (lf 16510550200) (lf 698136016963354636) (lf 16510550200) (lf 16510550200))))) (node (node (node (node (lf 1335435) (lf 1139548160517701820) (lf 972862741059141644) (lf 1335435)) (node (lf 1351717) (lf 92369916772382) (lf 1351717) (lf 1351717)) (node (lf 16980091053) (lf 7084261378811794538524) (lf 16980091053) (lf 16980091053)) (node (lf 6241820749) (lf 9298167914032467279916) (lf 6241820749) (lf 6241820749))) (node (node (lf 1384585) (lf 3309863) (lf 137998776467478) (lf 1384585)) (node (lf 59926403964965) (lf 107214061289518) (lf 59926403964965) (lf 59926403964965)) (node (lf 14564335815) (lf 9371900838335818137628) (lf 14564335815) (lf 14564335815)) (node (lf 1990819) (lf 7822338320538517733428) (lf 1990819) (lf 1990819))) (node (node (lf 5570207763) (lf 3359063) (lf 1130533261190987832) (lf 5570207763)) (node (lf 16308920467) (lf 138554572243011) (lf 16308920467) (lf 16308920467)) (node (lf 15101206733) (lf 963857187447881758) (lf 15101206733) (lf 15101206733)) (node (lf 139104127639757) (lf 8265096213702441074752) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 12416393365) (lf 85772107800604) (lf 1130538762238869612) (lf 12416393365)) (node (lf 9076626847213796245654) (lf 963865987970154542) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 103367511432038939215151174) (lf 16107503694) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 139104664576213) (lf 1144052859924365436) (lf 139104664576213) (lf 139104664576213)))) (node (node (node (lf 9463472261) (lf 211114689265728) (lf 1130494775464869902) (lf 9463472261)) (node (lf 6641602578041397330052) (lf 95668787241006) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 12953575583) (lf 7822194192156302082076) (lf 12953575583) (lf 12953575583)) (node (lf 1826911) (lf 7527091332868290822190) (lf 1826911) (lf 1826911))) (node (node (lf 42334217805837) (lf 3424565) (lf 91269867372582) (lf 42334217805837)) (node (lf 846771849111306380) (lf 1144013269854871604) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 13758980235) (lf 131952670916638) (lf 13758980235) (lf 13758980235)) (node (lf 16443547813) (lf 1080987067951611956) (lf 16443547813) (lf 16443547813))) (node (node (lf 99516071190661) (lf 3375457) (lf 1130537660042870852) (lf 99516071190661)) (node (lf 99517816152213) (lf 131951865561116) (lf 99517816152213) (lf 99517816152213)) (node (lf 14295916691) (lf 9372080983420424912926) (lf 14295916691) (lf 14295916691)) (node (lf 9298240007368015970476) (lf 131955086180428) (lf 9298240007368015970476) (lf 9298240007368015970476))) (node (node (lf 1286173) (lf 107214598766646) (lf 9076861011850404134926) (lf 1286173)) (node (lf 106115288703145) (lf 918834389742878774) (lf 106115288703145) (lf 106115288703145)) (node (lf 9076798002144061472918) (lf 6641611587432091074604) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 69826975031351) (lf 698140414741495816) (lf 69826975031351) (lf 69826975031351)))) (node (node (node (lf 2617368583) (lf 3293449) (lf 1098963530759962638) (lf 2617368583)) (node (lf 100617059360903) (lf 16107503651) (lf 100617059360903) (lf 100617059360903)) (node (lf 565315) (lf 7527082315773431414812) (lf 565315) (lf 565315)) (node (lf 17114587295) (lf 7822338317239982850094) (lf 17114587295) (lf 17114587295))) (node (node (lf 112711552835717) (lf 3408193) (lf 1130537658029604902) (lf 112711552835717)) (node (lf 91276186993368266130636814) (lf 131954280759331) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 112713566560397) (lf 8264925058224903012382) (lf 112713566560397) (lf 112713566560397)) (node (lf 16577781959) (lf 8265060179407863906358) (lf 16577781959) (lf 16577781959))) (node (node (lf 30238650327047) (lf 3195245) (lf 114359612014672) (lf 30238650327047)) (node (lf 31339772796967) (lf 1144001176972279838) (lf 31339772796967) (lf 31339772796967)) (node (lf 64327135043605) (lf 963865989043896366) (lf 64327135043605) (lf 64327135043605)) (node (lf 140203773485231) (lf 9372081008709192351820) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 10551816850382935736334) (lf 123155503644739) (lf 7969930278730879074340) (lf 10551816850382935736334)) (node (lf 1548443) (lf 112160387219532) (lf 1548443) (lf 1548443)) (node (lf 1777877) (lf 7084369473998944649260) (lf 1777877) (lf 1777877)) (node (lf 140204310323415) (lf 972862740790706184) (lf 140204310323415) (lf 140204310323415)))) (node (node (node (lf 1122313) (lf 3522845) (lf 1130533258775068692) (lf 1122313)) (node (lf 101166412497032) (lf 918841537910636588) (lf 101166412497032) (lf 101166412497032)) (node (lf 13758931077) (lf 7896071240443822080028) (lf 13758931077) (lf 13758931077)) (node (lf 876611) (lf 9298167915131978907694) (lf 876611) (lf 876611))) (node (node (lf 96217938911371) (lf 3342663) (lf 138004547862576) (lf 96217938911371)) (node (lf 1369129474381430828) (lf 123151745400899) (lf 1369129474381430828) (lf 1369129474381430828)) (node (lf 44535523139599) (lf 1080963976730689566) (lf 44535523139599) (lf 44535523139599)) (node (lf 16040943819) (lf 1144046258962284598) (lf 16040943819) (lf 16040943819))) (node (node (lf 7895918115861830975622) (lf 3391869) (lf 1130537661385048152) (lf 7895918115861830975622)) (node (lf 93696104730989123407757334) (lf 819749700382408748) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 9003002018649834406036) (lf 1135007172930797622) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 16577896691) (lf 1080981572540874836) (lf 16577896691) (lf 16577896691))) (node (node (lf 12953297049) (lf 783712100156727324) (lf 7969885260326791331908) (lf 12953297049)) (node (lf 4362575901) (lf 1135023664531472468) (lf 4362575901) (lf 4362575901)) (node (lf 1810587) (lf 1080976072298299436) (lf 1810587) (lf 1810587)) (node (lf 1040507) (lf 1130484879725854732) (lf 1040507) (lf 1040507)))))))
set_option maxRecDepth 524288 in
private def p37579 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x19dc339859d26920db49c9c8fd27261f129b3d37126ce1b5610886d4a753209416a8d66a74f1bd438953a58d2a1a5c01353a388c20dd49a4937f26cf4d9c47e53a189d6137c30945ad8b5a184a9cfc1e903014e762d58182a737225c4bc8859010d4b5696a8086a7331f1c350539780b64dc21c7c38f072a0fda9cac97b12961a129c9c93d12e54e4610c826aa71f25e44b6538d84d61f5c24b538ba5ce020297ec21100b21b5636a92fc81131be439e4087810e00040445389871209aa9c3c45507594e1622f803108f54a2637c8764831b0634944538390ee220a973d2e711d54e0601885bea6ff084436b8250a6fb2504334537b88aa0c12976c21106d24bb4043537983d246da9bbc2d3049d4dd647e9367049d4dce0c481cd008e4af29b8c4610da6163c248536fa69a22829b6c1cd26d7002c00b81a10ae205329b4c34902a14d9e49e889ea6cb180c27753638d4a1bb29b0c6d90fca4d7e34c876aa6bb4d64376535b8dda4bdc9acd2cb129d4d5e16a824e8b7f117c358855708f516f62de86010b7d4d5629d85baa6a71dfc35e86a0a6a3156423d534ba6924d2c0b2534f86ea4d029a6c8db12b21ba29a5c35b11f54d26369859d09214d1e992805b268b255c9a1c085074324f442f439f873e0f8c1d052c3841e4b0a9a0c211265d4cfe1648766a67b08441b5825125ba1bba99dc8310ed54ce610882d3049e03bc44d886d92de21b299bc00f001605f299ac00b02fd4cce108824f26634bac042532f8d96018c128532d842204741b48251113b059444e835b92ce21c21abc35b07b60d5a929c07b24a54cae995883d107636f2995cdb5265320e46db41858bfa17dc22388308303061400b8180a64f1f443a947c38d8e1a9c3be86e7129e25e44b687c28e8704840a5473f8e861a2439f48a792d2229a992c6c90dd94c8e14182e2a6431b04122531f8ad6184a136c445089209b298ecb4f16960e9c5a6531b88860e6298cc12102fd4c5e46d8958a62b1ae491f4227841e00d41558226a62704840a85311824202a4013530f84324c36370826ca61710f4930530988ce18ac3168488932b265446bc3d711ce235a983c37b131f263c464c97711914c1629e8788a60723dc980c97b12d54bfe02d92d8a5fb0dac12852fb80321a8297cc6d725ef118424752f588c2019c24852f3862a0fda978c3df07e20afa977c2190dba1a82976c25125d71da442c52e98106223e44792e792f6216a972c95325c725bc45a52e18dd64b7e12792dd8ed2253a96dc97911614b66230848f25af020c96ac8f512f22162969c28905e124664bb89188f071a8440487830c2508ae107924f04554b4622f8478a59f118424652cd911a4b2e4bc88f4a59317fc30884f0a58f083c113478190121e02962c45f0d5211e23c0c7810c254b0e19786ab007208a2960c6a90dd94afe3d9881ca57b04840a652bb8972186426b48338cbe113441952b98c6211f427852b7900e196c3f18830a56b06d421a80ed03c94ace2908778a5631ebc3cf86a0a55f168c956c85111094aae7978f9b10723e6240fc637103d4aa6402881d103e1dfc35b86a0829f053c0078154a54f085c02186bf068e09d412148478012211c42252a58dfe1302950c07925414a8e40387c7106218043c4524b800e000492552a188d216d436f8496a53f112c41a529d8d56089a94dcb630e9e2de2465c3bd0fed1d4e223882e8aeb20943a945698ad215d4309484b8d8a1bba421c8cb119a210c425896d12aa4a663e286770dd94946003800124a14a5e18e83f6a52b18c427a52938f5a1fd2948c04f02a14a3e2d48496a51b212c49585c6a51711a40b78496a51304840c14835900e20d2943c955250b259c466528388ce085c0288026a50315242e3527f85120afa4b2c97912c949f682e905b0c2549ee93c895091e324f4478527992f6223a494c847092e24a42c385c6a4ef0e9c5b2489582460fda427c84f112902ce0de80b2a4a31aa4376924108f5492e2e3924b08f522069288880a4eb00740c35273887a11720a3c147110149c6289926f90a6221a936c807106549ae370826aa4d308641365267824a05f2932c12102f9051e4c5893e8277051c09d8026a4c704dc0a08026a4c30a2417b525f8c6215f292ec469092d496e23486e3092d496610c86e304d92586476886792de219a483c98b120d230e4b7896090af215c461499b92de266a92bc805103d49564bd88eaa4a71b8c135491f9316247a485c8771281214e429890a914b26044525251931625f2428c8511245493e478893d112549362099230a49723ac4bd8928a49322fc4bb8878a48f0f243fb482f900e20ba922c00700021aa423c92438dda4906475897b12a148fe37c873aa47b1b643b1523b85120bca91cc6870d121d8a91bc855130948d63829230a467086c10e83f6a4630a24162521f884e487a917c8df10ef260443b522d845a105c15f48bd930222f2915c46b08da184a914c3a506f5489e29a85a2a44b0c54911c289082e0fda910c1b30c52071a90fc30b06f51da64bc88968ecf1d9c348876891cb215c47249499086252434248ad92d222b2455c98b115548760908026a43714ec2bf497f930225fa90cc8dd242f262c4405215932622264a288889313262c4c4521387b60e6a42ac85510f948460d9861d07fe071a907c4bd09dd) (ReplayFast.packedGroup 6 0x4fc41d488db064621cc2d881652386046c02081510a92171c495892d12ce24f44aa89732531233607991e90dc608648d4806f08d2027c9c648b580764d4244bd1a910fb128c079487188864892436c87d07ae11e64a288d4833b01b41399388825f236c45040f3a35204bc0ce91e123ba03cc8ef86c908c211e48ee91e110da46a409786c900d604844388979129e1bba438c21108c2225c47a825109220d742c3818290db46a48e8806d23ba03cc8ef812f008221b4139938923d2163c9b888f512f2249c2e3854910e216f48d4827316e121c61c392bd03de4992436d1dd01e6477c09791d710da472c8f086c908c2164424888fd127a255c10c887110964b04992802523ca476c9d586dd27f647a2436d1df23ba048443688fd127a255c438d1e10d924b0499293db26c6212c8ed86a323ce478c8f284670af21be4948879d25dd21b68d4806d23c21b24230849126e2161c8f48397030503ce09780f323b909ae25f84f481e746a40d2804101e6474443691d704d6472c03581210ba6177c0c683b302a121b643891a9034a478436486ed129e25e444b93ad239601ac090939c81e721c48d491e10d921184036886d04e64e2407991e923964d749a4486da3aa475c43691cb235201b410c887123c21b2423086ed129e254c4aa897912de259c47a88b5119a4d248f4845507560d7498682c9060921b68d4806d10e24784364886d0dd921c68d491e10d524f0a436d1e1024246a40d280410d9211844a7895512f2259c47a88cd0922161c98c818306ba0ea419193ce8dab084442582d525bd04be8ee812f23a247548d491e104221b24377894f12f2225c12782d32765168e10882d525c116164ab86ea84d7478436484610fd61fb48f491e70efa16749e29348825f04bc8e191e123ba1b248d4806d04e64e248f4858523be163c9b888fd11f624f44b3895712e621c4135835d070e16c48e5426ba35209cc036938923d208648f0826b0dba479441286e70cee1f022c2c12f23ba46a4139806d271247a48f086c908c203cc8e58585269103ce8d481ad04e601b410c91e10d9211841c3826504d61b748f280f30b0e12442c2c8fd127a255c3f691e7091f1a9c37340f3859206040ed80fd236e4f0428788f910da03ca1b3c65b253d04be8e191e123ba1b248eb812f23be123c8e8858506ce06448d4448fa3ba04bc1b391e123ae477c8e186c908c246a410c806d091e472c08e8591269612448f488fb0dc2259c43885b106ba0284135448fa3524774097819106cf477c8eb91c323c21b241b391d1091e16168e585912659123e8d491df06ce4744035858488f71be43504367a3c21b24230836708f3472c2c8849111fa24f44ab93ee86cf470c1b391e90dc208648f086c908c24fd41cb83ad23b64fbc4a8894f12f625e44b588f50922161c0c0847926f2479223cc46723c2475c8e1847923ce0d5c35383310ab62edc5d887970eae1dec24086a088f3119c3bf93530ebe1f921d6c03b258249049a84367a6e223f449e895723c21b249f743638bea248c2d1432da6de1b52097c12f23b90a1e10c839724d504be8e191d72806476c01d91e10d521b2423090b52162475449791e90dda25444a7895512f625e44b3894b11d6211447a88cd08f211ec248848f0c3e12e42a9859b0bea24e44a288d508aa0eac1d6836306ce1eec196812f07ae084c00482870d09500e25491a8a69711849a5492f8076478435486c908c21bb44a8897b11d611ec2af892ea803211c47b53ff821646a2497c7e723cd0d0e437894e82ab0d0c0e781550296152408d892e83a3074407141558686073c0aa538984324e229fec941122f260448b535188be1aa49a853eda45e115a3c0c46127d9151e3c08613024e151a98fc577263d4fee8f086ed26c61a9c8f191e726a61be442591e4a7e31b1c9f853f988be11ea9fbc21104a14eb610886cb27594dd610893c105ba4dd29bcd3c126f14fd603b8219072e4c329f8c95912ea4a628d4d3f123514fce46d8861010d4fc604391e110c2236c4ac93ef0ce61bc29f7c6ef23c14fa610c93e8a7db1644248535784224d5a9f5c5f51247248c4bb8934a7d30e1c92953e78d964dda9f2c07524b94f8e35493e18d8a1baa9efc6a7264a4f764ab885f927a217c04353db8d4e4c929c4c6e127114a3e23486e3251d4f6602d93d7805a020a9a2c03126894f5603d925aa7a74904992534da69a218298bd31710c116c608e81648b5b16c42d653d190be0c0449e88b692bf25ec4af53cf83de1d0a434c97910d14f3615386ad09a64e9a44ec05b023a227296dd2db06014f2e08193c985920c029e3c01d020522761ba859d113a4dfa9d8c21127614e76033939c919f262c46783d6a6f70b249bd53c586ea4e4a9e1c4a923b54dde1089376a7831b3c28792f6a69716741b6934aa77f106c1a853bd86d24dfa9ddc21924a54ce63eb839e8b0b044499c91ae8b0316042fc8584a673042c8ea9339236d4d9e0339366a77304742ac892f82ca171c43988db125d4e769bf86d506ba4e748f453b7a5ee4ed6078886d11f14ce636b80670422118416980a3049e4ce444c88a103b625ec46d884511fe12442c3931902fe470c08d803300114ece08591b6a763093c18292dba5b6225a9d7c03b0ab2047423d816511d221be4bc886ea75b0da412853ab8cf2)) (q (ReplayFast.packedGroup 6 0x24ea935c44507391e060328780a4b31e64350525392a21bba468c77d0b7e1f1446888ee92cf10ec22e490f806e13344874911914e2122487c51d1222243c92a92cb12cd492e030883105ae4ed2912c31506a1487e3708268a4270a4435051e9a4821bba8f3c9510dcd47962bc8488a3c71b24354935aa3c31c048efc0ab05294776262887ca3b71ab40518037054e2586062896125a1475e0ed91d58cc2082a8e8c4cb2589472e2ac8476a38718bc1d551b78db649728d7c3490af520ce02f883292b7256c4a550b7839a053a85ac1cd0a92053a859c6f9120542c64ab86ee827b04f4094493b806e24ea857c6b127f1262e920847493031aa42d1497ba5ee4d6437749798c0219c24bbc67325a125ce318857d0de3182427846ef8de219cc37749718cbe07b24b7c6570ce125b625f80b292d742b4857861292d313349684967a5a219cc97b495da4824b024add2dd2581206e05684df1035256696086a90076254492a93f8929b1b2497b494b80be4f9a4a2c6cb049d24f6909845c9277133496249398ff21dfc3fb492f925e207249bc6a70de124d60648026906720cc36b82d3125d24ce1ae87e4926318042bf492f91fe04bc127492d8dba09a22a3d22b0a8d24ae365933c9253016499945a38d96168a36ac6cb0da9249e36586ee865b1b2c19649238d9e4dd2489c05527cd241602c93769207119c9a948fd80ce4e8a47dc461269123e603393bc91eb083c94e48eb900a4afa473c51b2575071e0d981c683bf06d40ef41e5836a079240ac7fd1029089610782248453083c11441c9836607220e5c1b3039507160d981c488eb117c23a447788be11da46dc3a7243d079e0da81e683c706d40f141e1836a0782248c4610921093e108824e849b0844126482b8ffe20aa445c8e7111521fe473887e90e72514439486191b62182421c93d1085236649e88fc917325a445c48d592d2241245fc977117d21364c0884c908b260442248d39302240a43ec98b10f923164c588c491a3259c4b8440f92de103a466c96f122521964bd8864862725e4189484192f2210237bc95d0ded22e64ad86f68d0b253434245f5927617d2450c9350be9225e49b85f490fb24c42fa4873927217d2426c9330be9103e46c840e87af23541eb484991a60f5a422c8d107ad0c4e45c831280132124004484190820022421c84d001120ce36b80670a0a4bda418c061278120b6033937e84db08641364821842e4c8240fc8092609089e3578226903b019c97c481b88d64a9240cc805103d1e2632892b4825306ec094470390121e2214ac21b05291a0e403882c8b8f201c4184269843209a2133c21904cd130623584c083b306dc0ec4245842e0912121c2170485090610b824084cb0864132448988ce12222d8c80b0e05125e402881c891b201440d43ab900a2062190c21d064108fe10b823e83db06e40f64385900a2082143c077050d0e0e22392b68683201c41941cf80f6496208dc3eb07ca0e6a079c11b23ba03cc03081ce85871b24230935d0919073e9ff91b6823746a408d84a323be0b0c8e8834323ae0d040c5812100821b8c0e791e1093a476c354846900d64a8424b91e90b0e1b1c376884312aa0ea44b3832312564a040a8434384e64fa21a0d1a90946477c16191d10dc6478424e91db08d2046c03591c30ab222d449488ea858f1dfc3f242c3a3c21b2c0e791a9093a476c35484a323be046c16192a123d20b1c02081210682017c8db83430b0e492c2a4855702a2479c191834923ae210c1d44343823604848d4804108d201ac24b93190d2e03d40134341a3c21aa412842c7a3c21b2c8d4849d23b61aa425191df2386490c45a42518d9608449b78250839f47848d4849d23b61aa425191df08d2046c03590b3216e0d7416391d104321b8c9dd925901420264950849723d2161c36386ed075a25548e1896702424994495802704da171c14785490aae4af40a891e7039e0d041fb42c7a352128c8ef849d23b6478408d92a123d20b0c1b591d70d960d74354806b058e470c0208121031a161c376895512ce24ac2e385490aae2332163d1a90946477c24e91db23c21b2c1d642c3a3c21b2c08d91a903160eb48e1411ba3c2046c8eb91a923960b0c03291dd23aa12748ed86a90756472c161806523ba46a444b835d013e4eea161c11b0b61068e16183dd058d05563eb87f4823746a408d91df10fa46a408d91df2396019425191dc823746a48e5811b00ba4eca08dc897235209cc10c806d01e61b8c1349253070a0e0c1ae8469033a47a48e5859323c21b1c85990b7034612748ed845f0d524ee48e18041068646dc0888155235e0fdc0518037051e009c373811b0d050d0e07984692352225c03682192396478407b802702361b9c1a181648347225c8d48273043203cc929835d033a47a48e5859323c2068c8e1884510e5225e8e591d123c2018c07991d50d9608449ff91b705a6093c45088db12b246a444b91e0919b4da48f344798bea0f5c23c8938908b117c35493ae8d0725444a7897b12f221144b680090d061f122d8d1cb01e646a48f091d70b62474410886cb06d24cbc45088db12b2225e9608873893a476a2d8c5b123c2475c8ea80f3043246a4050849d24a6476c1ae86a9075711541d592870de116c68f091d7112e477c8e591a9119a1b1c2c9836d1086) (q (ReplayFast.packedGroup 6 0x864a6d802708d21a3480b824104e21bac7d989570062016c9a154db80864d2c7d948eb8c66106c47552bb8dc601ec95d54d984aa095c92e54d7817e0722a6ac253077209f2a69c143078606baa68c27b042e009c11b86a0a99f0f340d7804d04fd533638d87270d4111b623684690b7150ce28d8619017e0724a1984d8a9971ae435b857aa99319743eb817b0b75531e210863b2956495c3cc94b691c3232447054c59016530e37f8612a983086c10c82f0a97f05cc0bc8026a97b0d3ca5454bb851e0bdaa5cc46708d613ba26cc61909b152de39287190d4152d63d087b10d4152ce32086451e5952c624984aca95f19143238d1081131db404454ad8c6a1e94a55c421092d51de31d9476a8e7026ca39549f87fa0beca4f54a98d7e0912a53c25504ed52961dc825904ed528e2f884c50ac5528622582f98f9e196c2e342f585f20f9417a549f85060ac2a4ec72b09dd526e29a887ca933094c1cf54978eba5242a4ac54b10f9524e32b9491889649b2a47c10905ed523646a88869177231445d42678dc2099aa45c791067552262a18128a90f105492b52158ca610e43df9214a90b01cc13254838d760902a40c409286e1e4443f898728f151f614c8336a82f1e14a0b498f931e20aa90ac161105648540f342e3a8fa0b8aa3fc7d10b8d51f644488aea8f71afc35d8384a8f31c343128814a8ef108492b54758eba4c9aa39c3cd04fd136625c84d8a8e31e9c24b546f8d6e0222a36c25f263551ae4218684a8cb1ca438e86a0a8a7107ca2940d381a65192a34c58f0a21519e1168350a8cb032c0135463845a09daa30c31506a9517e30184f4a8bb09641cc545b8c1213d2a2cc41f0c5e125aa2bc1430afd51564648884a8a718bca2154518eba112c179807305ed513e29f8128923b21fc48e544d8ca203b40f3544b857e1aec12154498a7616e24c1c6291305511e25c8514a88b01cc01354438e5a495aa20c72f01b60b124cad26f0a2926463ff87bf06162652486c0ed0ca21ffc3a7851512122434429884d111626440f385991055260e18588c1880e1e44099833b118222fc42a898303962054a1fc0b50e0a0b12439c873132550f648c8560932b2654415543b887a0bdaa1cc329056550de201861f017e04cc0e5543581fa0bdaa19c8d510f550c62608612a85f0afc1468738a85b013411f542b84a60bc26e6cdcd0e9e3892a14ce091e7e02fc64a54279b3e03b46b1541b80b21b5ca0d54258d6a47aaa11c18b263150860218240a3cf479c447c88f010d075e0238153036e075c309521d80e24872a0fc6d7049d507629a8478a8374b5c2485419a5d247aa906c58703d106460c8920ca82f048c1905415848a03840a747018e020fda943c073250d07a60f493c780e24f1c0c35413883a054aa08c6ab005e216c42c92790ed223d4114894508060a0ca05540f805e4ba49d9540d80ae020aa05c6cb00b225149fb830b085e212617188ad10915026226865f0b8d501e32b85c6a5cf00b49eb92e726a1501602c938aa15f157c857540380624d1a25dd25500b2084401886a9108e4fe496884bb0c3e14549ffc853112d24b6039892ca7f71b2c96048a3919e228c15853f1831205429f7c50525fd4fa601692de844b0cbc11253e78b5249729e7d285270d4aee360805125754f1603b838727214f0e02686bf069e090a9e0cbf30a36302a9dec9210b3d4ee604183a112ae4b029dac5b324b94ece35591eaa3571b040288488832306448d593afa162021a9d6c08321630e8485853aba5c60c029d1c6c9005e1aac9ab47018e020a529cec03101094e3635586c526ff25848f5537980564dd602a8082a6d309bc9f4535b8056020a9acc02b0d8a4d5e9a68082a6a7130c968534ba7ba1baa9a4c34502954cf6354932ca65f1b14281935aa65b4fe4968861f0a6a4c8626c88d5112d4c363689356a5cb05942c3925ca5c30d1412152d98da22412901c6d10056480a4b4c6b512d14a9625e85b0a40f0c541ce520385ba4cca8fcc6e304d146d6367805b0056140c96c419182224b848da8191094612a49039203253248328f9d24325a147ae01a82a1258d479e01d832f0451467e48c88a0a33b1afc121497b807a08a493d93248323467c8ce819123d6010c4bd806f013e479c8f993bb23f21b8c134887104821afc3fa897b013e47e48f391f307664eea8fcd1e723e647e4906897b013e01bc0c891eb008608fc12182970d0e09a494fc2c924170c04904d2e50ddd479e4bd849d241a4a9494f51cf8bee16ea8dfc7ad103d25ee970920712f61464256497b894e483490486c9021646fc030850512f5258693c91e6832347e44b091cf043e04440c891b503460a8404f8b6092c304448fc91b50542087c0d1815712c2482c24e809f240e16f42c88d4a92c3480c01e86b523f2042c08b8111237e48248da82a1099a028c4b05305807a1ad496f832f25f323cc4278228a5c3045c90452df8ab24fe295fc2a1257d4b762a48150a54b12742509203241a4a9490452bf8d6a4b1c92793f8a5774e44134824310e2090295bc6c104854ad63608240a54b1b2c082895d23694a7e90191bf23f2256e365895a89f301649eb44f389e617ec27c492f8dae019c16a8503125d472e01d91caa53b1cbc3b952998d524f4c49d528785de4a0636e9268925b0bbc496495d92ba) (ReplayFast.packedGroup 6 0x10ac1ff865103ca220c43b884d0aa6071a45bc10b05ed1c4e1f88713059213241ef82c5116e00a44b08a8d1f6601140219013280640143568a22951b0a9c18088b312be49e49e6822714ff29fc02880451f8929fe7e980432155258630885ff20563fac153804509ee29fc89d48b78e260b244b088b694474b1c9d5889092c30fc41f3871305e613241ef82c5009a0b240148961151a288a6e6c387266d2a360de81bb2506020c42e92e306020a9c80986ad2686408a511c2c920560a9c905918892c306f40dd9283010e216c42e925525c6016c18082a720263fec80b86ad27d24b4480f849f29a122dea01885f8602217c45b471392c22a343898fc50992288ca0181bd0372021c42e92e31556040c81d48c3821e3eda389d0810992258451186f528061abc113889111861c4c26792e31556130ca0181bd03723734081904e9b9b0f7c1f882c50a5e06dc30383e7285249b46e6508189922584511940321014ee602c930ca10340143578029258e49e44a893e120452a3626489611446500c54690050d5e011437a8029258e224446192e30e2653440868aab1fed2a362ff86110992011427b83df07e20b144b08a230dea500c54686af044e224446192e3279a1c4ca688aab021a411a555c2d706012a3602290ab14ff134c0498d44944742f4357902b0052089c44983a111e2288c0228feb0c22181c2ff860d037a06e49ba810324f9288e81580292276288626992d092c313241ef83f1058a18440dd81b70bfe18340de9283009a13dc4b0913b2056420426982a7187635141198dd1140b04cc6fd8b830bc615f24b0c4c9008606f40dd9283005225845028fd3037a06ec94191330d8a4f749b14a0589a61ab44b1d3cd12c627f647892d092c306f40dd928320261ab481186c529b513261ef83f1058a18440dd85ff037a13244b08217043e4a0c34f8aab004e13dc4fe8a05054e2a34a719022940b11a42ff861109ee0fc40db83e7204e465489b915114420bcc86b82d5153602fc5024a218d9e00dc1388fe7230a016c9dc49fd87be0fc41628961037a06ec2ff8611250613dc55584c907ce29f44fe9027232a44dc26691631442537c08782f694430b5c087905893fb0f7c1f882c50bfe18440de81bb12c24a0c27b8217004e2aac10f84c907ce2a341798a2292c313241ef83f1058a06ec1f381bd14422584a018a7d29ba0bdc1798219004e119c53f9403036e27f481390bb01765392a6ed403037606f4a6f94dd1446465485d82d5006a435c10c94e5004d288ea6f81bd0372040c0dd81bd15020864013846714455376a6f81bd037240ac16b81031fed500ea0194dd204d258651084c907be0fc4162861103760f9c2ff81bd09ee119c013821905e629dc54094df28062584813540385420a9c85d4a8195020b5c16990da9503184430385ff0c1a40f416a927c94ef06f40dc8102944313241ef83f1058a18440dd83e70bfe06f40dc90fd201644048548a77055613dc233802704320bcc85f94df05ba040c82044c987be0fc41628611037617fc0de81b9099243f48058aab21520aac53b84f708ce009c10c8a21217e28ec2c2822721d6223436b80670ed2093c1648103150203b48204a77a1520aac0dd81bd14fa133c26990ef21ce119c013821914ed2aae80590fd07be0fc416281bb037a085c941869f004e439c23484d30d5a00dc87592d1013e23cc7e5886128052a0e86182d3208d25868038ff7200a0b4c15194de8d3f06ec0de8a82899313241ef83f1058a25840dd81bd0d3e0a8c1539005042e4a0c01384690d1a090455594ed813e12c2555c2a708d2405c0de81bb0546401494190130bfe184427b900707e20f9ca7682f11fee2aac169870d153553b603386d7021a3ecca73c03126652aae80383f107be0f9c2ff82f11fee0b4c92b8aaaa66706f40dc810305924cca541c241042e1a34013469f87be0fc4162896109921a7c2ff861109ee2a0c53e8a7f821e534253ec1bb037a29f453f8026a9a3534426784cb2025534680d84d322552a0e1f881bb07ce06f40dc82f129be288c0138a811442534453e4a2383722a0c53f8a2329a303b482384d31fed1a7e1ef83f1058a25840dd81bd08ce1a7c0134a77894e09ec51d44c987be0fc41628961037606f481384c9004e085c85d82a10d3f28ec34e86970d3e06ec0de809f29a1161624e827a8a2b027c13d44c987be0fc41628961204e1d148c290d708d2454403386d708ce44dc01b8fad07e206c40db83e70d52161447888d927f24b4449d92f70922187c26485350c922134484851501ca0b4c1788a05017e29da2c2c6d70b0925860dd81bd0432009c23384690d1a2584813913722a200dca7390bb048209c47f3918529d7016ca74c6c92771539e2339137006e0a84a72d18508d2454447a8a3d1126027c1d08fe72807016c04149618bfe184423384f708d22a3415186af14fe500c8099017007a2584811540388ce00d42699133054611a423391250d5e2586364896111e92a36346846908ce500c1538a7f09a6133c895852f1519500e8099017200a1ab412082711f66500c81153578d924d5aa71d02b204e1a941ef83f1058a402c0dd83e7037a401c17982d529be0a8c8028217004e11a480b94e180ce168aa6fc1bb037a29dc53a8026a9bb0a8c8025343837a06ec94190130d8a)))) (q (q (ReplayFast.packedGroup 6 0x4192106c1b713f102de15480990716064c84785c3037606f40d4819f1f96419402b811d016e009c2338469096502de8058fcb00560fc41ef81b7042e083410c82bf217e09ec27c89f91476267442d80b7108d0e2e154809921f229fc85f838b22124d4447b927a871700a40ce8fcb149a439c47f8193211d0aa604c90f9037606e4477817f02fa0d741c3838b217e44246a2935104a249ec02c89511f9649541544d458c1a170c30385b708d206ec0de8027042e42a4355825100b2017c7e5810b208123be04c81bb037a23bc8d784671a8a009c10c90bea35f170c0dd85ff0c1a06f487391af20ca15f42ac89d513a2009a8d7c1bb036e17fc306814d235e052a6a2c24711de06ec0de84672506009c28a89ac91df026487c88ef217e29fe36593510dda23de4a8895724aa0e841548a7e91df423c87c88f7008a01040ce82a921ce419488488ef0ab2164c94648f791ee43ac37190f90052423c2e186070c1a3f2c47f90e7149a16ec92e4a4d810e216c92a85bf0fd2441247fc05726a200a4028804f215241949eb885b074249e44ab8229066a441493d87e9221123de014908f21f21b243c0806511ee23fc92a8861055202047e542a9808a010487388b520c9026687c82a921ea402c30885ff149a01140218041022e439c854906521de13c449d84cd11e6213c96190e5035a02645b54a4da1f20aa49a8802921ea402c7e58d450106293494790e4a6a31aa435590e700a242a2947d28f0fd64422947c3a112ae49ee36386ec847308e415f4a4d8742255c42d927924aa465487386a9127643bc37686c914994656028804f21524b0c8324d45837606e402d805900ae43ac85f908f0936127c2d48187072e439c8779109099a1b1c9224a4d893e43aa154d0f5055206f40dd8a4d1a8a009a7d3c1bb036e06840a64a4d8552402c1f883df042e0afc10b8219036e045c13d8a3b13f202fc2918a4c9a8b43e425290e70d52402c01b846921d6045c9a38fca855343e47d3900b037606c40de90ef1a8a009c10b8219215242fc01a86ab0d9646543758951129e255c93c876907424b1c11482a9053a12a424d8fcb21d646d49bc940aa32b43bc805895d21cd351687790f92016119c23490e721d612c449d88ed119a1334085851d0a0a4102663c7a5092d27f610c90bf00ce1b5c0dd81b90ed24b2c3c08491211e161c0c3835d105925860dd81bd2749223e34887408d5f125c39f44c983760f9c1f681b902fe061c0cd839a844f132435790fd2016258487380451f960144854888f044d2586357900b21fa132435684d312c20aac8548043009a3f2c83289fd21ea4dd49f44a7f810e3f2a4fec0431f9600a496888f310c2020402d805900ae43ac85f928f211d25862ff861108de13dc357900b21fa134c26483df07e20b144b0804d13fa37441198d4493fb41942378a0492c31abc80590fd099200a485484d30d5a089c448c9fd112508ae2378a0504564b42357c4c90d5e224404a8fe691231abc2648891226e409c01489612176013483e918514fe331c8a8935124f646529a8ca7705de4e2c86b527b8d8a25744ac91630ab2127c8bb4cc7837a06e402d86c901060e84081933312ae435c9f182ef232929fe35784c9112244dc014902712c242ec02691850d5241f482c805526f24b9c42d83a122ee49544ab893b22c61bac364849f22a125868c2942511260e849bc8083271a416402c919514ee0bbc86b489180a2011485d8fe7010e409c42d927927664612357c4c9012a1aba389c0a301891abe2648713112225849a886110bfe1abc23784d309ee49ea357ca7f1fa61abc24c8cc6a4f7132438983df07e20b14448896126a20a9c0878fb7144649ea9a8cfdf054e0f7c1f882c50c22181c2ff84f51fb6133c33886671bf949ee0db8c3b07be0fb453f8fd3043e013c7dd84831bf604cc5c18dd1078e0d424b0c3df07e20b142648713112200a430885ff012a4d4427a8fdb0232258453f8fd30d5e126c663cfe31fae1b24375927b044d258615384cf0372331c0db8c3b1f4606c40de86ad25a223b443392e302060b244b083031bf611442f085d904154d4638984c9012a22449a8810f14463eda9a8c4c90e2602542528fd2912300a47d98045008601048099403200a3fec81188f5112623c48e89351203612ac80f4713899200a43899357202e408c35293ab11224f3693c9252a75700a40dd81bd250601348098ffb2756127c80f937526a14eae809901b23a24dd69f988f2a6af1c4c264802926ae408a448d403258e4012389c713099200a41ef83f1058a22449ba805b27564d5c82a8a7705de434c36b9332a6af016c3529356a757016c01493ab144644cc02890b925d2089a9d5c6a50d924d369a69378a6eb00a49d582a722964f3442d88b306020b2453b937520954f3635286110376181c2ff860d037a495493c822712d64a0c5109124a75718442ff849909ee4eac08782a7208e134c2978dfea757288c9d552eba5d64de29d5d133268742c49bc4891854e01fc2649343099e53448af805101e64ecc44892e306020b2453b8118a68718442ff84f507be0fc41629342a71701643659332a6870a9c8edc7791bfd420694184b0940b06dc61d85ff0c1a28126fcd38b25a12a360de81b905de040a511c4d323b5258631180e5059203141818df9014e) (ReplayFast.packedGroup 6 0xb4c54f422582160202063c469010200d480b9125099a042c23490c707e20f9c178904b05a62a6a05bc081037606f405b914508d2031c10b8043004d031e865901b010200d41f883df07ce0afc07982a102160bc482782d31a82024ca6f40b7a196020405b901b0102031c01a4163837606f451d8a3d004d031e36b8067037a06e4081904f05a64ddc44d92e306020c1414b82a108aa03cc888804304ea1a7a05bc3f107ce042c17840a58dae4bfa040c035016e0bf404080a4818b44ec823892d218502960dd81bd2046029415080c4814b408c7f1915f229606ec0de80a5018b420485c40a5814a016c01581bd037246d404194192312216c33988650e264154999810305de434a052c05b005606ec0de81b9099a44cc94190b90542020ca0c885d0ce64b8c97f850527964152040c0b7006a41947f18081204606f40dd928321720a842348219004e013c83b80290372029484d808710b649e4112911903263732052c6e3014e50341ae885d24d24b8c9e44081806a02dc17e915f25ae46247f18fab204606f40dd846920ca086401380290dc606c489984cd12d242e40269077014a0a9414d80c52136015c053808106ba216c42e93bb24aa233413784770a3a44642ae85530a0e13f41b2836108f103160de81bb08d2086401380292046457c4b490b9009a41dc26686e3010e216c92a91cb27ce45ca053c057023a020442c886f25c9029601a80b720ca408c7f182fd22be44cc26681bd037611a410c8027005225a485c80a7009a41dc30885ff09e23eac0d884b7140a374411991f92776496c164835d0b52029484d40a7837a06ec2348219004e0a5c11791f90592217a052c057023a020442d885910ba4954432886f25c64b4423b80c5018e05940b183030cee19ec2ae85530266029c05281c10c9a10ac1898478a5af00d417e80b722be408c0de81bb08d2419410c80270052089c30885ff25ae13c4899896921724c144968118a60b1be435d92ef07be17fc117924f0e814b5e11386f9037a06ec23490650432009c37183f107be17fc35c928325de0afc23f874125520fb4306928d8f321c0a929d2e308aa0c1a927c799092d25a6a12924f12d1419617e80b7006a06ec0de90231fc6457c869802b00b24194899928321720464a0c86732665419602c802b099a020c42d885924aa1da49688673120a093c83290549abb00ac95f42fd816e00d417e902323123f8c015928d1aba494c8698059257f4cc4986525388d206ec0de8219004e013c02691332172509444983a126f2494a6aed28d016e3f8c17e90770bfe183424f84990afa00d481184992266127c8b98559257e42e40db808710b6217492a92e32396357405f852f193535760de81bb08d2085c0139189006a4b5c53b905505ae371c1178d5ca5af4f2401a52bf80564afa946c0b7251a452a947c1bb036e01341a281a702954a3605b82fd2312408c01a8a7f24a7043c82a524b85e629da8d7c02b0062404a8cad0bd215a1b3c97f510980aa4cc44824a8d805e00ac80242fd844e0bf447b80b7006a408c7f191330056442485c94250d6a224c1d0941926f2016482a8a8d21a5442635d85230111439602694bc93fb1da44829054913b52d424b42fd844e02dc01a83f107be0afc8729023052e1be43b686bb05fa06f40dd92830056085c44e84b30db211a492e86a10fb21d8a44ed1730eda1be430383e7232213248a586db13f9132602d92d7272d0bf6015849f2296016c17e86c312c21b6436e804d2322434c83b889d0106426c42c84c92596161c27c42fd893e452c884805b0056020c882885d05924b8c17e5109836e06e42288455223219bc0d5820aa20b1db494450e5816e3f8a870c6ab26fd42a69f18831208d23de35c88f6a0cb0b2453b4a4da7ba212a05bd3af016d2676802901711ff016c9d140b7949a23fc7e980b71fbe3ecc24f899d1fb5293601a8a4d1fd623fc7d98fd714fe3edc08784b09a8b043c7ed4a7f8146143c9254a4d844e1be47d988ff1fa600dc35480b71fbe00d41ef85ff133a3f6c24f876d1fae1b249608951129e495493c876925a24ecc2618fc50d761ce424b87e70d92181c1f385c70ec61d9c36e82c91f8e019c12749fd8b8e1d8a4cec6a9127649544a886e70d861b1c3648ff31fae169c92e48ff9f6600d40dd81bd11fd02de01a81bb037a02dc9d78fb31fa623fe9418fc5279a4eca47bc4e3011102de05b803491df23bc36e86d921c123be8d186e121b513e602d849088f706ec0db804d029902de35481bb036e02dc37683ad12a2255c92a92790742021c7d98fbb006e50949fc85bf1f8a15247f7804d041b0d3c0a940b7a4a61b2c36481bb037a495493c88b50dde255c1d080871f663f5c7e38fbb284a08647e2804d08d2009a04cc6f925dd00d6113900b21f2026405b90e5006a3f2c015808710b60e8492a927912ae0834233846921ce43ac154c6c92581083610690e70d5216fc9fd92c124f6441485f86c30d8a442435b877f043211ec880420d837606f494191952152009c35582190dda1b2c85f4035a1f2026405b900b07e20f7c154821704320afc85490bf04f200d435586cb041a1bb451d8951129e02fc92a89fd25a243ac24e90e68553026405b90e50552170c0dd81bd004e119c234838b822e12b2154c0450086010487390a9260a)) (q (ReplayFast.packedGroup 6 0xa5c10582450a4e14c41a386ae82b30a9c180411f806602040018fd700f63f1c7e58fe31296226492a827d0356067c7ef8fbb116a12647e940c389c60b12001c0e502320d947e5800305ae3fac36e82c9060a3f7c7d984a51fa6030c1154009996a03b46a3400380660c147ef8fb3094a3f4c01b80811f963ecc1828fdf06ca01dc7df800904aa097c1f880e507ce0bdc01980530006098c00c800b0036148c0618fd30146288c7f18fe70d521be408f888d11d24ecc23b8fc50a921aec7d3873904863eeca5a90af1fdd047e3648461259621a4420849101de058456440c39fa61db40b140c1852e154a001c0a300a6002c0db8003023a3eec7d3936b034215cc2a48fd31fde1ac423b88e910d203bc0ac815b0b962f12019c0e50231002607281190a3202041b280771f7e0c147ef84611f66028c7d18fcb00a606c4337811f035606847e78fbb023a00cc0e188410012211c43188b106b621ac07880ef0a1a142c0ee83030182059430e8619018505963348165127d030601982a503820302181cfcb040a115472a416590fa165c0b28361119e0a6c18041c3836206dc0dc8213042a27fc5518a250382070c323866903ba233c49f411f97360c147ef866f037206dc105845101020d942308fb301463f2c02983f107be1434285850f1fd61b742838fbb0cee1db418182c51fce22cc1538a73023d19de7d98fcb07e20f7c94482c51fce0a9c5bd4507801606dc7d3936b0ae615247e98fef006e1ac423b88ed10ce4b8c18192891fce0a9c269871286071db418182a71fcd11de9fc8fd286cb0c147ef848b01ca3f2c0408053036e06e47e3807d0dae0b4c0ca81190cde082c22893b0823f219428c8fa3036200cc423811f0182030c14b82a70542130c7f38fc50d76022208fc11f038621f45d0893f0cd10c16072811901020c147e380771f7e16442e186070c1a122c2dc8fb31f960fc41ef81b906ca0b2416b8feb08ee0b147f382a7199a03b470244778dba44121b2c081060a3f1c03b8fbf0b86181c306848b0b720d9412a84770b223ecc7e583f107be0b147f382a71a9511de1f880e507ce0bdc23b85068aa70a84a418fc48a0f23dc2e1848b096511de1f880e507ce0bdc3b686f90102098c12a80771f7e16447d980530032002c00d83df0bfe0a5c15f86bb048611dc44e873888ef130c2718fd3006e1c4c4318867259623b44bb849086cb020403b8fbf0b22170c303860d091616e42978e76860b02047e586d700a64ddc3b4894f124e3f8a17ec7cf0b6d08ae944816394463f9a079c591283503160dd81b7005a2a347fd819f269102de2c88b06810300d408b8080806b03148af8081016e08640dd81bd01e600d40218027013a26ba01ac0c5006a03cc04083f107be0afc17e809502c503ce04080b70432154c062912b0d52406c01a81bb037a09c407991eb24f22544049802708d20aa48a240c5810202dc10c8553006a06ec0de8365018a09c411584690a0d08ae11591332172133401b82a10d6a2244963422b8c22181c2ff860d045624ec4ae88f30d92213c9d9896a8457449485586c921c1031623b822b016e0c1436e826905920d943a280810432154c1238677224a03143648061014614149db4677837a06ec05b82190cee009c1b286110bfe02042a984f1099a293a33bc095010111de05b8081043206ec0de846908ed08ae05b86110bfe020410c855309e20c14496803506ca0fc40dd83df037a44cc26680370cee11a4013804300820afc85c907705421ad41154677a0aa06ec0de914b0a0a2bbc23b4365816e0c141b2892d010208647fb81bb037a02540138469202e15762828a5486cb020405b82190aa6404c13982712046403c8028093007a1aa40dd81b7037a009c23490170d921bac4a8925524f24fe411492c30a920c8c0a98ffa860b184404080b70bfe08642a984f1060a0f7c1f88271057e089c0498364860b020405b83f107ce157402189610609157604080b70c2217fc10c855309e2089c1f883df057e02541b2c1bb037a009c346869b0eee1cf2182c8b704d10bf680d82a101e508961de816f0fae0e7205bc225016d031e30886070bfe183480b82a112d502de1ef83f1060a0afc05b8081006a0d9406382fd054215749d9889311e219dc49d8a828cef011404f81628abb415416990d285fb429c169903a818f00d41b283e707e20bc417e83df060a0afc04081b7018e29d450082a1017e42b454c849d2591031e04080c70aa706ec0de8467008a009a063c0b705fa020430881bb0bfe06f427880c708ef0254013436587ce0fc417882fd010200d480b90071fee0b4c23481bb037a025423b802685fb02dc040803507e206ec1f381bd05fa08941788365200e3fdc28282d31ab62a74283c093004d0d961f383f1044a0bc430882fd07be0c1415f80b7010200d42ff855309e20d942668095037606f40138a7d0a0e2bb22a9c1bb037a0114013809f1476294c283c2a109fb141481d4477813e28fa1b2d0ab208e430c150850505a63712189c3f107ce492a17ec22507e218442ff846709e202dc01a83e705f90c1605b8081006a18441f881bb07ce17fc0de82172506010c2788027018e089417ec2f105fa0c14189903d21861414030890e86271b5c169904712ba4152182ca9b153e1334282904685fb401c7fb82758a0a) (q (ReplayFast.packedGroup 6 0x20403a904100f642fc029807f2406075c880411f8102002c01e86bb04820f9c03a83f100f60bc403f81d71502046408f8d6283af0f9c040807507e201ec178803d0df21b6c3b2815d8eda04620a9c0490d760af41204091811a00d2034c14d06b100d608b81110069010636c8764807b01a48b1815d1fce12848a8918504e244dc04890bb0d6a4f4c034916302ba3f9c2509151230a12ac8bb8271226e024485d86b5007a06ec0db93f925be152483e804102a60c8c4bd415d84e244dc04890bb0d6a05748a881d70742255c992918483af05748a8805b04e244dc04890bb007a020a0aec271226e024485d803d041a020c0ae907d012242ec13891370d6a00f41fa8611037606dc303860d10b6495493c93f904521524191815303ae0d82106c15d20fa11a4029805921ae114c023822682bb024485d806922c6127c8bb8271226e1ad401e937525bd0246048800b0092089a048c091230902de02d939c8123085c138913700d2458c0dd86070bfe18340de815d1fce12ac250917722a208348cc857b0aae0d9423d80910316009c850846d016d0d96034916302ba3f9c255917704e244dc25091510d920d92106c06922c605747f384a122a21b24255917704e244dc1068365875a41f2106c1bb036e4f0c1a780a10295057613891370d52085c0349163037606dc0de803102ba4544234849f004e45dc02992e720fa021442d925527f24e042a4820d233105763648271226e1aa41b2934d016a09c402d86c9226e00c422f80691f5a06c482c808325fe020442d8859074201c403987692596255c85090d709f24f8c9a085970c92057425d436580d2458c8138365021241621b2c271226e01a47d681b100b600c404192ff10b62164286850b24aa4b2c99684f884e301a48b18271022a409a138c06922c6129c7f384a522ee0d9485d81bd03764a0c015849922a2016c8c286c9010a21649658781214201c403b905904e2435a1b2c06922c6129c7f3802b230a1aac24c934722a109c60349163022a43f481392eb120901a613880690222409a138cfe700d2409c1ba804b04e242ec87e836520b201540178467010621643b483ed22a2114c86b894b2309114e0dd81bd043201ec01343ed84e242ec017836520b20154041885d119a06f4034902706ea012c0db83f107be0b0407184c30a0a14721bac271217644dc35a803d0a3217fc30884ef06ca41640349027036e06f41ba8fe700aa020c13a885b052e4954071804720fa479c9f490af223a45dc3f6919886eb0fc41ef81b7037a00fc16080e284eb1ad401e92e9258d09c60349027037606f410b804904e2435c1ba9283004e44dc234915100ce1b5c13a810529ce3f9a13ac069204e06f402481bb06ea43f410b802708d2454413890d707e20f9c82c82f104e90dd61ba90a108a643f21bac37504e2055c1b283ed20b1114e1ba915104e2435c038883320b10fb6072808d00f90dd613890d700ea41641ba913721fa256c8c2437580f201d40378fe700a64164850827121ae01a48138049230a1b2c976911d21fa0b4c489889b113e4b8c1d0830101060a5c0168821068a41f2138c27100e601b403d905922a246143648fe70a0a01a4813851925fe12c425a802d26da41f2138c069204e012410b8519037606f4941802708d20d941ba827109610dd60de81bb042e01a48138049004e11a48a8855d20b10d960348107204d01a605a836520b20dd48c280691fce00ac02c808310b649541f6836520b2146430885ff016a13d40dd81bd127644dc94191ab00ea103e2ef84b487db01a47f3802b06ca3eb40d890bb230a1aac1f690d700b24d64041940f28210fb61b29059016a01cc1134375a1ae01cc040406986ca416405a806886cb02d41b28fe706ea14148a8806f044d0dd61ba90d701ca146430885ff016a13d41f883df036e0f9c16290fd05e20b4c6288e5d017e37121bac3651fce02d4036822686cb039428c80b500fe04621b0c00b044d0d6e07d80808667194c0f2406980d2089a182c07514ed0c0e0398102854b455485290db01e645ea131d0ef0a0643aa115c07b23f107762f286708387237c22b41c1a71216ea0b2c6110c0e17fc306904f24fa140c82541638fda125a08fc3df07e20b1439683e7010201ec03a82f10c0e1db4540926d1aca359c29888371ac103064ce902280670b5496d930c800702040018fb700ea3f5c0398fc70dae084423080711f7e3e8c7d98fcb0032006c0d88fe300660b4416a82cb1fd603047ed88fd12ba3fcc7e986d9023e1c1437c86b912061a847f7877b0d4e1bac4a8894f12a649e49ca876925964ecc47c882d0f0220747e28fcf06de3f7c27d928f0dee3eec46b82a503820ccc2298811081d047e0608fdb1f963ecc30883f107be17fc1628fe709ea0a9c26791da8183000c46140339f6e01cc7e38fcb1fc601d47eb86d700e2014c00c824f1132226c3b4925525c6253c0ac8fe701f600cc6a286d70dd624bc49d86a71fd63f4c7f786f90db2240a019cfbf1f8e3f5c30383e707da18347f983a30b8216741ba8e4480073ecc7e580810016000c7eb807b1f8e0b4c0198fe31296226c97181591fce030418040338102000c7eb8fcb00f63f1c1698fb300a6002c1ef81b70bfe06e47f1827b04fa1b2c4a5889b25c600cc08f81591fce1aec9d8830108a2) (ReplayFast.packedGroup 6 0xbc89980310106216c93c925500fe06dc10f86b5011209ec9fc8229008e41dc96f91e7026645cc88c81ab1651021e9d7800921f200bc89981b901e211a42298047009241dc85c86b523ce03bc88c8057213637340cd808722e6216c92a93e881df4ebc00490f9005e44cc078846908a6012485c86b5008e03bc83b40f1805e44cc018803d036e06f48a5805b01e242e415e804901c6130c273808322be216c92a92d1020e19cc9f7905481e3016c01791330112011c83b86b500b603be018808323ce216c88c9255215e4b7c8c687ed22e5022601791330d6a00c40db81bd010609d442d829724aa4d4c071402f807a06ec0db81bd08ce1ae402584ed0912038c14b82bd217200bc07790d30432114c013914b00a601cc03b808320aa426c42d885924f24b2c963883111f61acc8c4919111de0222077c02f00fe0164041885b10b249e43b492c70ce61acc482824f231a4154164856f02120c1425a40c580b2168a060c8f5259a4bda052c059001600a499940a389da12c2004c08100a6047c004807300e2028c06080a5200e431c84590db00561b248da8083219621641d092cb12ae1e041b084a5219d0296040800900e6028c08f80c100e2014c36580c50056402c80b9001014a40aca7092ed0d4e403c3f4902e818b1b2c040807100a6020c42c83a10ed2255c4a280c505aa43ac84792ff01e6098c87a84a52582439a062c08100a61b2c039807122aa429415288fd25da468c3f591208183020402990f92046434c6ae91888147028c01e86f9010200240388073023e0d6c060914b21a6426c47e8041232103069cd811f0012028c1ad803d0df202040388073008203048639093269e456a060c081001201c403980530181028e01e86f9010200240388073023e014c3b680c50146020408f8019003601fc01e86a10d7212c2062c6d90182452c80b90c72126456c0159331269d0306052802b275a434c84d88fd23210296800900711fa40ca051c081001201c4039811f00a6002c05180a50056408c80090070d924bb4062900e814b0204029811f001201cc038803d0eda028c34986f90032006c0d883df036e17fc0dc80ef21f23eac869909b22be020c07980a50dae23f497684fb0a0221648b9919122321da496592a9049e20b424882cb05a20dbc0b0859703562c9c5ae8629081a11e2051d14b202e00ac9d64009823e00248a590172686412a004c009023e020402980a30d9203c403b815b0056020c97f885910ba0e8496592e312ae030481b878120a6075c0b2905b094a42a20ebc05300ee40dc47d90610d9200f435d801b0df24bbc10686ea8183020403b803d0d76002c282850f0182423c84b90a50df21b743b6876505920954120815d852e0c02060c6c900a6091c01e86bb0032006c1ef85ff11f61e0447782a903ae05748bd912f23021be43b684e30181075e12388ef007a44ac8b3916f0df2240c9ed916a82bb091c477801b007a129489d91410df21db43b187c725dd056e36481b11f4a3fdc800808710b6216492a92cb25ee12443c0850b0a1a141480f901b094a46bc99e901281e31b240408053007a0fc41f382f101de46bc015900b1fee401c48989231066227c815901b11b21be43b684a50922010480f858f206503be04080532759031e26192c48147020402990f920464154015808310b21da4051909b00ee434c36b8904814700f487c90552046020453f91890012047c03f815700fa1b7405182c902ba4a22051c03d001629fc8c486dd0df2014c015808310b221a405186bb01e2031c282829722be09043b682550ec9031e01593d10105030695487388013047c040805307e20f9c0dc92f1151a020c42d885924f24b2c060846100120b24178825f00ee095406390f92172408c82a909b041e506415080a3108e19cc65a815b0921031e230808100a62a34041885910d24b2c364849111fe40ec8029089014603bc0ad8161148a2102060d14b21d6031c47a90ac80130204004807f04f609740298a8d0106216496580c10d924bfc0eb88ff04e1075e03f803d0df21d943b688ff09fa46a2060c08100fe09ec12e807700a62a3401e808310b24b2c42d9279003243e485c902320aa426ca12941914fe23ec89986b323124644044d0b32319002608f8a8d0112075c308860700fe0464978808100a606dc2ff860d01062164965822701820024138896a818330b46a0852d0a4610246b094331ab1002654681d725e2020402981b90182503c150800920a909c681d88312179089e5468d47232a0a8406041d7a1d6410487c91010d8a143c97f408980fe046454692f10102014c01e86f90eda23dc0eb90f921ce020c354885b24aa4b443b284c30d0e02220ebc07f023e046401e876d25e206e40608d4f197e0a84a13903a823f020403f80750232020403d811f07ce01d41f882f100a600f413881d721a6429c85f940f200d075e040805303ae44048c490bd281e40aa0ebca8d0102014c99886d1261a093c16e9040823f0f9c040807507e201ec1788053001601fc01e811f04fa089c138849903ae440485f90412406402a0ebc1d720b6415481e8981208d075e0eb885907421da44ab836112264b648c44361a1a6436c9f190c284e31be436d876d0ec9089e03f808100ea0462106c6a70efe417a0ebc08326f2031208fc11f2016))))) (q (q (q (ReplayFast.packedGroup 6 0x25a27dfc5d70b793eee0d7834f0fe90e6618a83989f6f261c40a433f867e0fda7d9c8c510e9099e2eb82669f5b0c543e8839a9f5701ac0c1419b848e066a7d3c7b710553e9603693909f4751541c04e5d84fe09e46e6c06d261d371603692809abb05dca2e4905889624126adc7d128111cde3948736913318d444c426784ce073c13280770b79352e18a890310e220246a54d4f88362a7238bc3ff07fa310a38ac72d06bd19d638b86750e29352e18a88710886202c420471b8e364a926a3c7ad02860d5a6a2c22d034535062f487f8920b1d843af8904985b1f440c28496960f1d149934aef8f4e141a576c7ab046a0d5a564c72f034509761a0875504b917be396947686df0dbc2f781e4954748ac95448f791ee1b841794a9f816a072254ec72b10312a6e2f481ae953308744894a8d8512112c3ae827511ee1b8491d4a8384c248ea540c5f728bd29f6405828d07ed240e20b823b0f560d4a1b7c1b5242e22ac1b788ce81c303844814a7783420d5a53ac23b0f560d5a539c22d04f1293e1ea82db06f129160dd8317244529063d587f492d704044b54a3da93e2896453887a940b03941284a018a424a720a2c07704d104e609c8145004d021e2238315128a4c9c3e8890f0fee0e0c3aa875928120e6c1ce85e9010e4bbc012817e913718c444d49ff88fa13ca4fec53506c926762af895892f7237490b87891ee125de1f583dd07e223ea4b8cc0302c22d624b5c0ff004d25a618c870292c30d4c1aa804d0481251618c879d2545248e2f487f486cf1f3c1b34913862e009a487c7ab0fe1241620b922324660c6435042e38f1210d4171436f85be0dbc0ef49038c7207623f0c75d0eed1f6e3f087da91ef0bcc47b82f691ff12f425f829491f748cc90983f691f310ac2138cfc91e310a447848f780e64e420cdd455033523d6116827a91e3109c72348ef86320fda474c46708d212b246bc16103bd233611d81a29187486422b48b98096122245bc01d030522ce25b84ad00de497244ec06d04c9226e23e84ee808350240208340906b197c2268834913305240ec4891882e18e407081d9068a068a446c7610d411f6e3ed86a090df1d743b8486b82c221a632681e290cb050c2c04863846a09fa42fc28f06d1213e37b8770908f142c1208043096d2106350882104c20e6a410c7cb0faa1a82408c31524d51dee116827e8e6f105c11d828905811bde3ab875b0d411ad602394148d5f1b2c9b145eb8bd6528a355c4092865021602c808487db18d41f643758c820dd234fc6c526c519ee353927a8cef016c97b4611811e529226cc51b09b115ce016940c8ae3200c45c44e78812139a1b0c5e306c10d7e20d835e866b103419a456f80ce507a01dc03b215d157636d93b48aa701aca11451d881651e2286c06511f5083635d820c82b71af40ad445388d2114a285c0512569141e31d94aa8a03014441044fd88961d8412b923a89cf189ca6b44bb8c4e4fb4a6b447b84a64c6a23cc7cb0faa533223bc657088e171a236c62d0a4a19c21f6c1490f5a15fa1f3c75d06810f46810901f0c250dfe95781e286fb0f941ec82c086eb17149134369888650aa1b2c4b90c3e17d21b0c5f70c021eb4a2b435f8f4e12321adc2f305ee02a4a2243358c520722189c3e507b21cbc16243058f6e0e02168c7cf0fe50a9639b881884eb112c3ae882e84e319442e38683084a1d144ca81e484c71f349cc425d889a197c1a085c70eb24e62128c44d12e1089e21382fb0506115c1eb820f86be0b7a106c049057a09120f0c4dd09d2184a0ebc6b7013106ae01894ea83370dfc1e8837c8317194493881e082cb01644a2415d8d52490c9c0415b809e479208fc06b0242062c0c140f18db61d8a060c5d30fed0246033932e80a71ee49ca403d88fa12da01cd36f049d00261b48250800702440608039096a00e4004809101823f8c7e580531f6e000c01e81b7037a11a407884531f8e0b4c4ad894b1fa6226c27692e302ba038a078c00301df012c25b40c1812203c2029c009012203ba01cc053007201bc01a4053801200e424d8fd31fc61aa4234805308a600a400180471f7601247e280c11fde047c7f593e312a249e496187ed1f9d047e0048003007211a4029845301aa06ec03d821901a600f424d8fd31fc61aa401480471f7601247e280c11fde1adc37c92ef0f321d02029c49b1fa63f8c7e58fc70d96256c9608fb7129e01d43b480530db60c1492e82c90b52093c0318fbe80a701d41894039812200240018fcb1fae03c47ed803900a63f1a078c009022a000a060d0af066a4be2029c833020e3eda01ccfe31fae1b2410c803d037606dc0de84b11fb6119c35c804b09da009c24480e300a601cc2b88297057a3edc7dd8fc50a0a00e406040ef820e000a052c1bb037a28fc520802681130c8c9c3408780364bea017c1070101002600493af21f200bc8998031010e434c077914b01121b5c02c8083014a27f442c4089a75e021c8698059001243e40179133006201fc01e8089010642e442d86bb02a60af4122925504fa0d141a39077215e4632077d3af010e434c02c800921f200bc8998031007a06dc0de80ef001601d40449055010642e442d8859057a49543b480e326ee130c4bb40ef88d24ebc00481bb037a03bc85c82170092009a077c009010e4ebc86990f900b2) (ReplayFast.packedGroup 6 0x12d29a9c40d1be922660e7827c8a7f106444c413d8a7e04f28dfc319237d4d461ff81c8a69b086c16053498c32185c78253478c32185c72f53438d761d029a0c61b0c2e3c8a99ecbd30b8a2f5299ccbff0b8a301a999c43b087a073a644c61d0c32185c64453318e4a1cac2444a9988322a641aa8353042e04e297cc21725f14cb606a8026827b0c5c09e531b8d765082447c687111d4c1630d861d0c32323a40fc3e3103d4bfe48b8560a5f7186c30e861719394be610c827691731ae445c4cb5996a32e2978c3ff07fa100462352ed828e078a975c3eb07ba0d62974c317026a04a2039c07100e60e62973c6b90e81244e919891307ed47c616b82d323e147de16e91f6996f109c1bc4cb5996e0bec65a459f8c82167a45bc015116d4b9685d92dfa70621aa0efc435036a077a854c79b215140ae226902a922318cc48852db885a10ac69c50f5836604cc87a90baa5b3116c8e6439183720e440f652d78a0e51bca3b52b18d6e1cf2857c6332562125a16cc133215e42ea0efd217118a233c0ef82d906ed4b3618591e4a59305ac12f839ea58f1adc3f8497192e22f1a08dc3bb04a6046c1b452c38d7e1ed295bc6bb04890e461c883f68e03007418d8700a56b35ec6b883a71b1545ae8b58ec095db0f14576484985062122551c44d036e201c2108aa2a4fb11346ad82f903050e461c8927c91c3109c47052af843a008c00c817f07454a3e39992838f461232815c1b9100e48cc815527d824a49f2940c3c30466025c13b527d8f0a0c8293cc30b06f710c41bd526b836606d4613525f8a6a213287ec6b70f690c960b390fc855b06cc19282ad0395038620e80e0a4b707649e182bea4b31d14820c4332081493e20a8cc78876331a925c30b2155492620a83d4a48f0fec19d447b863611ea917ce35074e391a901c7c92405489e3e485410b6d48863c587eea4271f243e99464a4071f4ca6651f985960dda8f5c54302520fbc30947838dbe1e0a170c82b0f6e0b828f3c88323cb0a0c2018844a3b7101c40a51d38d0e1aec80251cb8d264d7a23dc3bb08f50ca62e99246855f22944228329055d092e4418887108a22b4184824b05bd41867cc90611c3946c64358daaa35f3bdc4358f8ca353107c92748c3874e230a8d1c3bb073523861d388e0a3330f3413e51958d761ce2855c405215642ea8c8c7210e661f6a8a2c7cf2289463605a82bea3130c2c4365185888244aa861c4052176492486147878f0e150c1905181863a0e6a19cc30b0671263e219898f07010b1e3fb82c70ff145ee404831f07ed00f62ef803ca083192c82051778e0a45ce3c58814a2df21dc85d516b874e3be28b3c00b09110a9620f82a4a2c748bc85d515f845e025c13f515b8f1a4e528aac217043209e28a8c5d722971f5c3fb4cc7876e11721eac633198d0b861ea830905c142ae09990aaa28b17349aa51418e560eaa89dc427085a3bea89bc2630e6318dc39850ef84f243bc13e50b98f4a42e2899c281048e0bc2897c43d22570f2422e5125882a125a398c73122431e8c1d5511d8c6e206424b871f0e62496288cc43b076a11727f9c3db073924463d283aa865f11147f942ad865e0c9c48882ac864b100c1925101a2020da249ec43b0fa224f2888c7450ee144163c48e06a2030fac23d50fd863611ea87cd4a90ff143d643a8879119e22fca3e432590ea21ec46788a7064943be02194a885c30e6c12382e0864b0f5419282aca1d7177c3fc429985320f5a873c78b0fe1438612f82f0a1b70c6c1fb50d7863a434e3cd881ea19f1c143bc50cb8fae05bc99c822b1f7d27fe29089fea18f20543c587f291c3238446d50c38266522a85fc7a90f362232470c8e108ad42f63d487f8a17710143118133038d21ae218886aa173178c3f950b380a24ada857c879117e0cda1bdc1610c9a0deca2a81e2a15b22fc44250aba4920cea854c7a90d413ede314840d1f6e0cd2853c2c505824296024919c808f01240238350a1434e0c273509b87fa0aba446c75f1119425e36e8762a1270ff4158508f8f4e3502845c355009a0d4a844c96109194206329843903c50cce21c8332a0fb011427950778bd212da832cff1101e3fa2830c70d1ea9417e24984b4a0b7109c22b505988fa497a82ac21b04320bca829d1f523a60aac8d8504fa8aa0dda39dc6bb0e75412e12b82f4a08f17a425a50418f7e20aa420c3150f561e74420503d82ee05c4013503ba06e01dc17848ef901223ba81bc2f705e240ce36e9390a05f106ca384aa3a46618ec0db947715461be41a0502b8c6e206438f8aa2a04f20e460750238a86184a807c7ad0c6a403a80fc44728fd406e1a886bf06a9405e03c81829abb11146ae50139c3e20e4710500f82924002805c88907ad25861a986bb12c1401e4c9882aa00b09e413f806d24d123fe47f83f6944b2894158424b848e0e6a124c24b049251aa800c5cd24353fee32e81ec9fef1f441ce4ff38cba05ec0f64fef944a0ab2107c883110e2114456820e9f6f21fc7db4feb888211727f3c1b310d93f8e3ac882e8e371d5438d4fdf8c1617f42be4fdb8dc21fc27ebc53506ff19341bf4fd382d651b2551c80528120d0432f86d915453f3e24491ab00960afa34dc6950d361d8a7e5c013004a05327d3cfa70fe11ec620b87b10e6612327e3c40d24413f162a087c90f3a)) (q (ReplayFast.packedGroup 6 0x3ee47e184a51fba140c90692ce8d9f4b549d780330d9e502c37091931016202423386c125de462c12d82570d8613e4418850d0b0e415c0f4909e8d9f00cc9d790fb04de446c02d91350062020c42c885d25964b8c4a5918b0d9e20c497b90570a06043c8b0494b9016201c36e937b0ed5212e26187408357202440386e1072e1f920c6d1310fce450a031d3dd091d00ce0318033013e3f240c690c5283e1b440d590c88da3212c86887ed21be1fac871867b12a2255c92a83a120ba1524368484b88d2202c30783f50c0a17f410b884b21c61e0c35f90df23d24e02425c6a90062202440286c724f60eb44a8906324aa0d1482e85bf0a924b0c86f46d180624e0401d90d120c601341a281a702a20484a06908c831b027c0318fc90066063486484c9a8161b6c52690dc831b027c0318fc9283e00cc245818d096a018ca0f80332182027c7e4818d21a2122ca0584c9005600b4804906309ca056c86f86a727b6253c965939721c61b6408793ec8993018ca0f8033013e3f240c690d100b6502c264808321c60e8436c8957109643720c6c7ed27be437a031c6d1013e00cc0c6894f0ed23f340318fd900ce4c347f6856f0592093c36c8ff5269e3f0c365894b1f7244241ae92cb241a4bd2127c80b100e1daa031c6d1013e00cc0c6894f0ed21b2c4058809042e11a496e8fe100c61b6ca08940b0d420b247ea86bf049e49442ab8ff080c7027c01986cb0da23f340c6894f0ed244241ae8809100e3fb498680631f864c44a0c8ff4a6231b4404f8fed283e3f340c6894f0ed24c3400082d500660fcc1f482f325ba201c3db88250fde3a1446c877709323f5296ec6d1013e507c7e68033031a253c3b4894b1f720f34365910906ba1fac7fa934f1f8616a49cf5109849a20b416482d51fb250447f6505d8d524e12822c4c30d7623f615e87408ddb4d1437648d98d52202440283470d7e1ed42a493f924824f3244fd04512ae0e8402c80830056041c80646d78dd64c5c04246d1a75e00ca287d05d021240b20c6c6ef006503ce86a805921f6462c986889f07424d6c812804911b21b4410b8467094a12648ba914f103a143c3c09057213e4afc038802b005a4094988907a8067507c86a818d213e0f1404f8fe500b243ec4058809042e00cc89a80310106216c42c92550ed24c348c580f3229e11a436d86a10d461aec35f938525a2461c8c78557099645d424f916081e723f407991930fd645d2019c05921f6502c2809421052e453c47e803323250636a0f83bb078a0f3486a809f1fca43ec99f9135006206340428469013e3f9402c880b1012085c42d885924aa1da4986918b0db61a84a0786a3046e41ec9c2812125b906367f291350062435487d914f0dae4afc0c6910920ad063636b803100b2201c038808510b6216492a87692596093c97a82c90b0e4d840c6919320f64e5c01d91750fda463a95fd0d500b243ec95f918aa67f435402c90fb2816140414b933f00671b64019918aa67f4354a10914f2816016487d91930dca4cfc812802b099245d4252916126b620cc42c905725964bd42c3939ea67f50848a7940b0d8601442338217057a045402c90fb100e4584419905700e202a4013812120f600b404188590ed21de499f824ea843502c36d918b052e016401990faa83f027c13e536f805600b47ff52fda6de4bf2078c80b100e03c2a0dc5a70fc922c618088b125c61da44a9856f0dd21a9c86f54119016201ca0854198dbe16d43f25415a19a019c8a354118db61daaa07c80b1012085ca0586a1226a1afc01d918ea817202c404821708ce1b04350540385921daa49bc4691016202410b89370d421b0c36d92c1109644f29fdd19727c644e249bc6bb0d7e4fcc365893721bd4fce9b1848f23354fbe36486cb21914fb69f5904d207e538482e53eba5961da44a590dd106243229f4c6a90d4e44fa02fc05f05a600e29e9c3c124e54f4636e827aa79b1b2c37653cb89961ab497b800125a11bc631886f10b0500e6365803883bf10ac1fd830b08ae077c46e50078ca610dc3c4874f1112401a482c80712094f2620d862f28e14ede01886ad27f142961a390a4a447105c9118a7d0ec94ed65238a49074e290a9d9d3eb0b494bd636b92f492c7134c01b8962a76320ec7635163a2c6115a304c6090bf615ea9d5c62b12f215ea9d2cbe7171a02fc59f53a38882104422e490b921619a29afc41126be1172366c415091915d63668574a43718ac2e4921aa7370f2c6a053999f8e4e0c0f1538d8e56244289bc91128121c7c89b5353882a2a72952c44b105d4a3e2ef84aca3ef1c7c95251f181da26528f6c405038d3eb61d98faca0ab0f346a040878766021a539c3c514e526461ff935291af107c94748af8862235a192c3b90649157603c855c87e30fc4001870507be0b12053c02d014d089e457822691831884460435ba0aa0d6a219c4331321243621c890c8977102425d51bd812e533a8ddc4331c7945ee0dd917aa37347b48dc91bd05aa46ea8f6d1f123ee47b29c5c40903914e261ec839ca6a710249a94d47878e351a00ac0150016038a9c3c4e71bbd34ce32286470c8234ca9bfc6bd09114de637186a0a6ef39cc2e28e78a6db34c42e28d2a917313b445c536b850e16da9afc3e307b20d4a9acc05912554d3610b934ca6af18ec1c253558bc2) (q (ReplayFast.packedGroup 6 0x35c0a7456f89f202dc27788070066366c4028d990bca20dc6ca40c987e6183c0468a990192042c05944f9816e13e2257c0b709de122c01990730cee19bc2b78d930d9e41d42578557254e4212367c033100a366440387ed210a1e446b585e507820d8a337c0b720e61524337907a8cef00cc26584cd0ceb41fc0a98ffe8cdf1b24337895d1ffd19be354803302a641fc265898b26c515be05b907320d200cc1f083e920f64a647ff815320ce11743bc84551b1913e624584ac816f02dc2e1848b0957045c259418d868e3f7c3da40b78cde02dc0c6878b0ff106362f2866f03190d8e99587b8831b00cc1f083e9100a201c995845d0f7102de2b780b722ea463c3f39192816f15bc05b86a9031a4fa205bc66f0ade1fec9928951129e255c92a92cb074219d405b8fb1227e23f43648031270a015c27c867725a214d432484b90c3e0d8a05bc56f00664f0c05b906b09564f647ea40b78fce02dc2558ff48ceb00cc1f083e9100a201c88b90f708ba11546c686ed1b2119be2b786cf0fda19bc3f591a68cdf1b3c3f6856f10ba464c8a186c927d21b9c4a892550076421c0d391930d92450c3f685fd100a201c305866f0cea421c2c1855f18022ffc41b8bfa8ceb045c7fa87ed27d200cc5268345285a1aec14b81912286203c373895112be495433a9385216a212a42ec7eb0d9f15bc245917523061b243f4917f226245d435486cf20ea490c01d46cf806629341a2942d0d761b3c259456f8a5e15ba3dccd911b1620dc6c746ed9b1e14ac41b8d8a8adf15bc8ba80330bd22dd22b7c99d0da600cc40588050ade45f489e86a90dda465c0a986bb0e72217481646ed8d521b4c0198805100e1b9c4a8894f259612ac3dc8fec8adf1b4c40588070ece1d8c16486dd0ade253c49392c1218915be3b486ed0d5215bc86246ed8ed21b4c2b790d1218a12ac7e4805b0dd91ee692a86d308c213e40188dbb1b72297c96887b90e0e4e52526c04d25c126760198807104a36ea4a5d2a70fed23f62558ff090bb130c01b91f290b746849e1908290b341fc9e1919a9097450c0c884d320691b3e1f983e10d9d13be019860f0bfa13c40a984ee8e1f12948b046cf82260b1211fc03307e60f8411f82430d760b1211bc2170d8219cc86a80332842142a118cfed1f920fcc1f482f31f9a0b546aa41e99012201c36f941a831f14bc3b14063a6e641ba019c1e927ba063c01986ef229d015e02b939c806707a49d7803303d2018c10b86730d7e08c436786e300f608dc11a870f109600c48c7909f00ae020c42d92552702127c8ba484ba75e4582387c70f22c245b438490730dde1e4e920803a8e1f127c9d78031231e45d49ba85be8d9f08c424881e8846307a40c780331016202410b84670d824bbc3399157149a453a031c1e9031e00cc10b80630d7e19cc9d7914e80c707a4019809f042e08c403186cf0dc619cca0586a30e1e4d2c89a909f0062132c02b8df88e1f01ec37193e70e1d1e0688d910d22462674834470f8a3212da384c5fd0c1604849f3857b27e11b3e0318705046207a40c78709229d16ae01891d080c708c40f4818f0066085c2d586cf0d8219cc03191588d9f16ac11881e90d9e1aec384d3dd27e51b3e2d5823103d2063c019880b100a085c33991592252123c018895d12a2406492a92c5098623f48a946739016202423493788b57063c019880b1012085c8a7918708d21b8c339423183d2063c4058809042e1b0ca0582310b56453c8c384690ce71aec35045aba75e07a2118c23109234ebc89a42318ce600c4265937525a107a60c7803304de027c405860f101217f410b8fe51fb211a4371940b0d423f5435186bb0d7e08c411a8fe91fe21bbc4a8895f24aa1fe424f8fdd09de132c23a81e920ca1c3a0f4c80503d217a45f441e98f221c246e8418f8066027c40588090c0a182c24586cf1fca1b240c78fe10dde253c96587811f8612447ea84670d82502c977825704b61b847f685b7106207a47dc4491813e063c245846f0965093e40588050e761ce415e84c31f6a00dc962418f813e1b3c7f286c910b23f54354935d042e2024405818f013e00cc3678fe510b23f544258fdd0f263f0c24885ab0d42009403b8195021e060c7dc82531062093c7f645ab8dba3fb441885aa89231b242c3849100c216ae0878fb8835716ac0d54793831e00cc04f86cf1fca1b247e6826f1fa2202c40483e107d2201c10b80650a1a25342488ff50b0e1b843f286a108ba094c22a824f15d62a5c3a78fec831f00cc04f86cf1fca21647ea86a90d923f341378fd108c220241f083e9100a201c34386bb0d7e08dc11a8fe91fe24fcc4a8925500763ef442e84910b0e063c7e1850d1fea1f9422e825308aa419412787711e69063e92a803b1f7a4c040d5818f02423fd40a8877d0a921e4c23a93f90e0e00149ca485d8d9201949288fc30a92063c989484b8066027c3678fe50d521b24992895d12a2253c7da9255259621747f6894b2796212c35d8fe892971b7440588070a0a1dac1778fb890971b244058805129a4f2c0008fe910964b1242ec09f0d9e3f943549325129e4b2c4a892550d9225747da880b100a140c99793cb00023fa482292c490970af442548598066027c3678fe50d92202c40484670d82502c977825704b61b847f68ff50dde253c96588310a1a) (ReplayFast.packedGroup 6 0x465c39d8529055100a636293e312a2495401480c7006200dc7f481132051031e0148033018e090435f919b0b7e06920f4c0572145031e021849f03d100a60199483055200a40634213842e44e489e90e90d7619cc86286d500b212847ea418d842e06349fd86bb0ce624da0c6c4690066202c30783f50c0a17f410b818d21fe054c35d900d0ce61e0c01b90c1093e1fbc46c87f6831b254492a8033031a465c0a9902d006e127c8be88b50b7e216a0c6c95124aa1aa4362818d093e12840f486bb00c2093c261803125a107a601991791fd222d40ae8858831b1b14234880b07e6183c40483f507c218142fe8217031a1b7c3c194650d7e0b148cd81131fd205740d2c49f22f106364a992e3052e00cc1f983e9100a201c0d282f3031a438c16a8d671aca20e417f41a588d200cc1f9880907c218141f4860b042e08ac37193bb00f619cca32823d24ba0b141ad849f02ea16ea0c6c3f307d20bcc019818d093e12843fb86d11f91063640393a8800b0024019880b07e6183c40483f50c0a0fa42fe8805100e085c2779147225a11a48b081e9000a459435d873928ca19cc3c190f30d861b6c86682f322e245a416a93e31ace253c24987691abe1efc126400583d20a5c8968009228e4584354845f08d200cc405860f07ea18142fe82170e0a06348b6800522d21bd4362869f12a2253c4af87110ee6297c4a4877d0f1a45c46b9823b0f0500160f482171012202c004914708d21b6c350823d04764584109818d052e00cc3778951129e43cc00286cb219a4a7c1154005a2da44b492a803b20e64584354845f0bfa20143058215034a45742bd85bf0aae001423a8da71ade1c1c8ad4215a22645848b6912d0d52117c40291710efa08549dd90cd04220cb41b58949248a1c1c6bf421587d20fbc1cd839d00f61c22109c009228e45840c6916d03d20a5c89686a91f5200cc3fd82c3219a4eec9b4835d071242648b8877d0d8e084c8b4892d20a20174373894f12ae4e3c1d087c50b264574251939d1fb9084e363877d0d52117c37a869f0f8625444a78829104e257c92a9395271e4e9c3888213000a08543e284c709a2204ca0e93f8858744b48b086a9279a254492a856f203a43cc02f810720a10636004914722c211a489680331016183c40483f50c0a17f440282170d7e4f0c33987830d4241cc36182c30fda0632161d171219a1aa488992fd075a3f74251915c83d344b4004914722c21aa42778033042e07a480e82a922ca15bc92a8951058645b435f86730d5e4332161d12d09a6203c4028d988553202c402934283d300cc02482410d7e45b40a9916509de20140f4880f0bd22dda0f4d16d225a17f4402860b22ba15ec2ab8d931a921c346d341a587c2201440381e9198e069205bc80b07e60fa440387630ece1b741784061901620148ca405389963cfa004c0b700660024896805320d64f0c89a86c927d20aa480a86eb129e4b2c030810720910186030850512990aa600490e9016a00cc004805320d64f0c026823f068a0aa414b82a7290644e2154d10d227e44d4364848f24a6254a029c0b7001244b4277848b0066202c40280532272054c35d8741202a0a5c874913509620b0c89e8a7f05510b0e4048805060e024453582c2860f20244038a710587026486288330553042c8244091907248241834053801244d435286c9016e1bac4a78769091600cc4048807095a12c404886870d7e014c8a182a9218a20b42e98932855344fc89a86a50dd62554942812b033a3e943c0835d06620ea2029c0090d7e44fc34391350d4a1b2405b912d0dd6253c965812b09de00cc1f08805100e0fbc28682c300a64244862892d278a412480d87810a0a0cc46b64091816e002489a86a50d921bac4a7870509de00cc4058809100a201c048914300a60b0c86282a925dd0b0e965876908c2084441692f50f761efc4a48dbd0e0e366a029c6a50d9244b4375894f12ca2544230913d0a061bd43a882c314a2014a048c009226a1a9405b912d1016202410b84f90d421b8436c90c5012244f227cc0b70e0a00cc154c77914c9002615480b709de00cc27c800904864582004c4f9055202dc27780330012090e2658d9680131b2400480b7091600cc1f083e9100a201c4ac84ad0abe090a27cc2a90e0a02dc3bc42a9801202dc01983e107d2201440382a922c21b244ac85590abe4574121d16d0fda090a1e8d17902a60f42154c4f9001202dc27785df0cde0aa435891870066054c81246b1806613346c9855f231d0aa6004866f25320aa43c980c88cdf1fb4257c03307c20fa440288070485002601984af2786182c2fe80090bbe15ea064c0332336054c8184009816e00240648fdd00b600c4a7491608193002425780b7019200cc9e1916122ca45b435886c927e6254492a856f022240722b7c0371441032601986bb149a0322121c45d034b17941b140c987c218141f485fd100a201c22e81dd06c5002625780090add019649791968013132c266866f00664f0c02680b7091612b425881a50486032495e8111202240c481290030d620194004932f0d9e4024496902c8d9f40947fc850523c50326266803327860134064868d0482080c06b8a5d021640947fc851b00c2478a121c04d0066090c35d8677822240a2337c033016e122c52683450d7650b481484ad034e)))) (q (q (ReplayFast.packedGroup 6 0x16ac92a8951126d00c689a90d500621ab4265940525a100de36586d6805300a400093af230d00a6014800908d20004002851909de00cc404821702a61aec03082a928ca19cc36d8037099a4094816900d20121aa40624037842e002435d8673000244d402f90e9218a016436a40298012001428c84ef00660fcc1f48217005244e402f86bb0e8a19cc87482f300724312014c00908d20004002851909de202410b80310052461c35d80610552519433990fb0d861b6c86a8063231500a6000803100fe00240028519096e1aa496288f324aa21844a8802927c2031a014c6a900524f3486c40298012000410b86730d7e466c33d8191035607a2004c00100fe001428c84b0800300240008fd9000a0024894914f006e454c01990ed0052406401d90c912b60414826403b801200cc0029129229e00dc8a990ed0052406428c84ef0076455c3b9810500a61424826403b801200cc002914f006e14644968779016d00a63548963144600a48ab892d209900de00491290d52001428c84ef0066054c1549019052e00dc266893b11da495443389510e264134014892d27c2455a014d3ef12b9000600280330052015c0008fe91faa054c0638fb50d8a2572000c00100be031c33b800100be128c06386a9000a24ec92a895100de1b9c365803b21b1031e23480050066202c404821702a61aec35086c30db62574816405f88d2202c4048217227244f435d86db0d410006002851909de085c00091390d760aa433990e9052e431416a920a80031b1400280330d52128c373895124aa24ec02f88b5000203249e1867480bf00cc30786050bfa182c1e840018d8a001435486e712a2495449d8033042e16fc000867702a61aec339900d1302402202bc02908d2001428c84ef0066202c1f9880907d2085c8c3913502a61aec81286730d4243ec26690d50db6462c179803985aa3562014c02900ae00e489a810b20ae044487d8a23204900e601c913d0d4a031c86286cb0dce254c97190e90d4a017c8249411020a0b240ac9014818f00cc11582c921d2482c1538111202900e6251803900de00ee10b86730d7e00cc9dd86e324ba055401986050c164da40e04039800a132c38284690a3213bc019880b101217f4305821700761b6c35086bf0072437c25190d10af6155c3bc8f4680731b2c36d86a51016201c375895124aa474400094030071015e38280050a3213bc0198fd509961de46cb4029800a00a47ea84cb0e8a1c1428c84ef006600ee3b98d96805300143a287050a3213bc019802900761dcc12186a50e8a0fcc1f48057020a0bdc824822b00be431202bc70507e60f841629015099e0a9c6ff403b800a146427780570d7e1d1438285190bfa182c8748773220e132c251803b21ed015e02180050e8a1c1428c84ef00660fa440382170ce6090487487732476132c7ae8e650e9e3cfa014c0050e0a44d426590fb226a1d14002851909de17f43058773094645d401486bf231e00ee2bd85571e8d00a6002851909de1d1401983e9042e19cc42390d524760b547324005800a00ec01481171fc900a601d8009229e00ec02b918b226a00c400280290d5a00cc1f983e921f6258c81292bf291e08aa031c2d51251015e002880b100e1b6c0c7403b800a00a4004803310160f841f48805100e1a9401d8063225244f407881170db63f543b5852b05920d8c02a845d00ae4312031c03b000a4ebc00480630066202c4048807042e11a408b8fed0db61a843b186bf0a56127c7f885fd100a201c305857b018e3f82031c1171fb1015602c80388077001401486a50d8a00ec08b810921d23f3401880550dd649544ab83a1093e43dc0ae88b5010a441c01982170d7e4f0c0314109801243b202ac9510d3d00ee002803b0942001436280290d4a01549a58fd480af00cc302860b0dc64eec03d93690712497424f85ba80ab001401486a512c600ec01993e312a2253c4ab92550ed20e8408480551f6a00c402b92c52006043416482d504564022086c07900621b1401487050066085c0b290090dc64eec3398287093e49741ae86bf109640842c388d1206104269f1895124aa001401d86c500521d1401985fd0c164edc4ac8fbd2786042424f857a82131c143b88da480ab4f8c4a89255000a00ec0198055093e3f8445a85571f7a4f0c7f8408985920b541158fc880ab4f8c4ab83a1000a00ec3a2803300620152031c67320c501561f983e90212021404182f700aa08ac81f403b8d8a00a435280092252258c80c93e312a225544ab9255250a0e840898fd9276e15240318549006642948ac815d0076452483781a7068a42da031c049221e015c84a808922b200ec0314089806602248ce4029801200a489491530066453c87681a522ae06347ec931b052e4f8c4a992e31556043482641a5806606347ec931b052e054c80c8037229e1db403084c3258a23b492a886712a21c4c826892d27de4b020c6c03302a6406401b914f1016201c9ee93e322ae1db4030818d09864324a0292c4831b1db484b40298066202c404821708d200a489a918702a61aec81286730d4243ec01b90d50d861b6c8c582d5125212847f2402988d200cc40588090bfa2014403860b042e00a436d86a10ec61aec35f91392336127c29591790af6031e2ab8da71b5220dc6d140298426063440588050052) (q (ReplayFast.packedGroup 6 0x119ca76405590f200fe48c8562807719b401cc8070cae48aa01bc03f01dd00ce37c86fd05ed00c634386910e7900b60cb8faa805722e40ad81d8805318bc892400580a2000422992ba800300ac0029161000a00ac014911300660004859832321e61bbc9e78954805300a4002802b22ba00cc00090b30646502c360850b0bfa182c1a38a4d22da15fc83991ab0ab64584353802d253a201440383c11f123e1c41c8f20805b1b6c36e86d9228e505401b9170805700cc000850b07e60f8401591ab09ca030a015c033000242cc3d680290066000436085fd0c1600ac526857f005900ae000802b005b148c8d5402b8002502c01586e10db2129c01680f31fc900b600084a7281600ac37086d9093200cc85983e107de0d540a1802d0dde253c3b480312192455c9dc90ec8063253c96583f307d20bcc0189103218220c444f40318002502c361894f2596016c97b8957074200cc9f5803126b6143a018c807253500b67ec8fcd1fda3f2403386d48057000401990b3252600a62578005006600048598347005a45b4015940b00521b848b886a70efa202c23388090d824bbc8b486c30646142c40388250dce254498087970a9246ac5008dba805b1294000402b800200143874029800a00042529161000a00cc00084a521660d1c8b690cd0d82293483986a7279a255c1d084a909363f74a0a93d6801336ec41b8db8800b000401584a9000200240028033005242ca004c0050056000436080330bfa182c9538030800b00b401580330002142c14b940b0d82119c40588090c0a201c305849d235612a400292ef0dc228042db8dbb1b3e36b400480390e9e482a01cd157234a163c8be4009a1da442c2c790f6800b00048d5802b093a502c019850b07e60fa400282f30dca28043db87d30ff620144038da51b7636e46cf8d631b5a1884327874f086e14d48ab8faf105613ec4394005800246ac01584a9093a00b4002940b006642cc2858605100e182c36c85b7001245248bc90d123061cbc0338dad125636ec3df9117076635f2004c60500021b04015849d0952182ca0586d90b6e46ac00280330a1600e401d8009278629343fa4039800200ac24e84a928161b648d5802d000a1b0c019850b129600e201dc605000200ac24e84a90c1616dc8d580050066142c2ad894b00750026837907f0012421a01dd1592336469c004c72f001100e601c919b0e5e369201cc6a71b4a1b9c397894f22a643640c892cb00ce4dc201bc77d26e24c0c3cb402d80560014000940b00661b0428584670bfa182c01684a9230e45d401b92a7149a463c2bf907b2356156c39780390076042c05b403ba1aa43ec1f983e905e6462c16a8e70807345d48a7880b1012181430592ef0dc2462c8c985b70a06163c7b040378056000401990fb095245d4016914f0a32502c85986c10a16119c40588090c0a182c88d803721aa4bbc370918b232616dc281858f1ed64a7494991aa806f4d9c49791930db2462a016c49d000100ae000802b00ae00e402b803300021b0401d8a4d21660d1c015940b0d86142c14b84671016202402a915920de1a9c01690ed006e1bac864895312ae4bbc97183a122ae0c0455585730592413484a83872909015610b80010d8219cc02b84c90002015c10b86c10ce6181423385fd1016183c1fa8783000a016402a405780660004015850b052e502c7ec86db1f9a3f947f68089241500ee015800128161b0423380331016183c1fa860507d217f41f7821700763f647e886730f061b6c7e4839b1fea0dac1184053837e082a01dc02b00024ebc01cc237229d00ae28c880b0002119c40486c100564bbca0586e1100e1ddc01c8053231600ec8c94053806600042858297100a201c6dd80911b7100e628c8777100e440c01d910a805700ac87d8001281600ac7f2848b000a146436180330a16201c02986d9230e43540a9803912520b243b3872f081e46aa029c057125e462a015c05300563f347e4892f1fd900ae002803300b6015c85880830056017c0a9806521fd017e806892f2059015e002803321b243740a991b52011014e0028001281600cc36c805300b6015c86c815300724eb202bc00100b6502c36c800500ab0154858808480ab00043608033005a00e40a9819120fe24ac526911e80730004360803300564dbc526803880a70004a0586d90e8a118400286c3006642cc191850b052e1b043fd8fa11f9a3f247fa821100ce24ac7e88347149a3fc47de877d0cf61a9c4588951129e0b2c980939525961e543cb92f5103a18842aa859b09f615c444b403b8a0620947bc40298f5a1fe2002c7050052001201cd025201240d49ac90108013163c6d64005800a146430285fd0ce20004019850b001236cc6cf851b01b6365a004c0010e0a00cc004850a806329342bf4005800200cc00280310a161c141f983e1058a041c05b40318e0a00a628c877880130fcc1f082c4800b000428c87050066142c1f983e1058a1dcc01980010a16367c06d91ab1b2e176428d8db280030024018803327760d7403d86e3000201fc002851907d20fbc014925d096e16a42d385d50b96427c1ce80a720f601341a290b7047d00a60148001000a00e48f485aa80731244000403180520024000800500621a9401c90e9218a016402a85a30592504489e4039800a00a400080090062) (ReplayFast.packedGroup 6 0x49b42fb860324ae0f742d845fb87b20f9492b85fb0b6109de2528752845f0e9c9254097812e08bc13b46d183124af2367c1bb037a009c01794c08d9719849e08be68d8f0bdc04c82f08d8b16fc25646c38ffa1884426469b9daa20f434d468d8d1a21d2358c29123ed1abe0fe8bc88d5b1f343b092a48d531f7c3ec82648d4f07d45e446a58b8a14d433493fd0ac91a860768e4881130a2493082f12462022415f469f8c7651dc28385d525611a6e77b8207179101ce31786550ce21e94039849928911a56724868da42e1e2233dc6570c5e171c2e5926c8cef47c43c442438c4604cc1214675868612b2339c38711390ade15b82bb07ed19be5ff8bd3107230022ffc4970bee17fc2e3923304c519b63d990008cd736cc6c6883d1b71181620d85fd8f4e42222f3c50b263613ca2eac41f2352235c92b872104c9172e36c92570df20e2a23bc7d108ed16fe37c86db04c916ae2f287ee8b4f0f5448883db07b24a8c417875907d1168e3e888ca8b3b14d432085a08b37059c0b581a68af7191c97686688ae714342ce93928097012c45c84890d7a0e122b8c6fb0adf02b42604013802648722afc013226d156e00989128ab3004c8574139802604e22aac0132151152600991908a1f004c81e44f98026480a277c01324251396009911c89a7004c42044d180262232266c013217d1326009896a898f004c48244b3802623ea257c01312ed0976009825c894f004c6a544a580261f6a131c01304c511e600984788133004c04c41d78026075a250c01328c9127e00986f68923004c427448f80262082234c013297d119e009926287df004ca6343e9802652da1e8c01329990efe00994b48277004c09d40d38026034a1d6c01325dd0e2e00992a884cb004c35040278026009a0ccc65b0f9e1a0a036c06d0332026c90f839d04c90bfe8f288de80e714ec2e4857a808f004c2218289062a21c452281bd07e2011c013807321c10b2e1f583dd06a1093639f86b909e1069e00980cd2659034600980d11269031e5b78b730b8a2dc205bd33d17ad022600986bb01310166007933480731dfc8c0401387a201641c5803907a201640098088814f03f4224926080cf1124a1a40658cae1a0a01cc0390027004c01d405781ae0afa01dc52f0eed00e610289e6804b0f2413f4021882a44aa00dc441105d004e01280590406009402c820700360eb4009802500b2149403280b70c5a1c14001803913de27d441c89c68027004c00dc025077d004e009802500b2029c2f389c6802700ec033801313ea20e44f74013804a0164053866b0cda0eb400d801300422014a29922b01c6020201dc3ad004a016429880a70076433c0014025875a019c01283e9075a0fbc23384690c8a015c033883b138e031c20a820124923f2c165824d0782069a165c5c311d10936334894110ee27544d290bb1371031e16582010499015e234883b07de015c10080c680af11a441d83ef018e08144e584670a360bfc02b8a1085ff177c474405788d20fbc41d80c7040a015c0fc89aa80af076c1028467075a015c47485d30ef20094346801307d22754927872d05fe090423ac3c10f4e4d7a235c15103b111a61d6802500ae29c20aec41102b9119e29783ac87df0eb429483ad004a02dc1f78a6b106e29c21f7c05707590fa64f7883713e90eb634d83ad07a3179405343bf841201621d7c41508b90eb61c5805887530eeca4c43a195de082a1c5c02500ce279a17fc9ab13b626fc97289b8818b242c85d407f82c23f5a012c06708d2009400d84670a5e12c403f865f089a49f408581ec80ff019c330807f018a08c6228820a820b13ec42640c583fa03142108230818b03140828230818b0bfc062807e846301fc41e89ee818b08c44e5863f0bee11a423386190a360e2c33485c301890e2e01280131282234c41e89ef15de0f54a3b81510e0a076405a84d88357112c0d5407f8a5e01fa1a3c7450a2105fe22682f880ff0d1c22082f9040a009400d81f902fe0d6c4d7869500fe0f243bb875d20090e2642989430cd1093630d861915ce093456941478f12051c334435b888e0edc3e88ff3198d0d1e02b8a4a868b10442208300865b10441804307875e4e8a180c3c108b90bfe02b8a54818f031c56942e38f1212e4076851b13290b2e30e861914190b263d685e310c90b0e39594768553107c396848c850f107ca21424f87aa0542126c529016f18dc05b4243a17624742b24159813e056211fc2fb047b0a0c11bc0ed05c508c623584670c7214a406c84f08457036429f42158f4e4152109c1e3270642ea0f4c63303831cb4a4341ab8eba0bda0d3c11307c611720d2c44105f1063e31c80d903b1016602c89e0831b18ec08a8165884207620aec3af12cd056629784b082ab18dc81740598bd20162089c7a7021b106c1aa4109862a111c7fb40578a5e015a02cc05914b9041640281b70c7648aa079c3c5045a0d5a078c7b70b7903be38686aa8193111c7d640c78a362b5a062c52f0959030e43f8364816f11ac233949c814f11a4233838b09650286317896e812310f4969408995c620ec5914085882649ca041c3bf274501fe346801300be4614208824480cf11a423385e9013a12ca032c62d2971018e32e820a80c30c5420b946680bf104c8c2405b88224f4a02cc46908ce0284259405788d2))) (q (ReplayFast.packedGroup 6 0xc36245278006172a287c0030ba913e6001869e89df000c33d40478006011a068c00301a1069e00181a68027000c00944e58006157a269c0030ab104e6001813889a3000c2aa44cd80061522264c0030a1d129e00184f8894b000c27744a18006139224fc00309a5124600184d0891f000c26644798006132212ec00304b911a600184a688cf000c25242638006098a22cc00308f10fbe00184a087d3000c24f43d1800612421dfc003091d0e6e00184688717000c233435780060fba180c00307d10b0600183d084cb000c1df413b800604ea069c00301a5086e001838a842f000c13240278006009a052c2b70481015e1ed88170e05008e5de8b7f05f62e5200fc74f0479006632a925c80070c0400140118efa115a001c00303ea26b2001c0030022292400f852714c1004602b835700ae27e452c839b14c2004422380188023000c2938a3b004628fc17d83ff143e10ac22880111106485c43b88dd2422115c09583a508b100460118011147d015e50f842b08a2000c10d82170dd6015c51d83fd04060e6c2258447147e2bbc17d93b508ae237490b80118f12294a001ca6700062924008883d04062962008c0031492299c008883d14b1000e533821b042e007c20982c10e0a000c37b82090149116622c93b486af0d5c0084605878e181200cc3830fa2356c00c46d787f61b5a1cdc39b14b120b605f8a3d09cd11b632a85d108d9176631585d89053179423645c98a7617242dd4711a7764daa23dc7770df21de2080c6550e2103fe08080ff004e143c23d404384fa010c13c450d87260e341fb411d823a500428648278f960c741ce45658c4604cc2b248258ce2067c49848218f4a1fba40ec625097217d2409c42126ad17662ec8710871f0ae415a838e901f003c00581828ff706ec06983f08fdb20ec41b8bda84bf42cc27941cb8256072a044c44305120bc412f8805083e022406981bb21b5022620f880508860a241f8929701111f9e3d68d408fbf178c99383bd0fa21d543ac85550fe51b5636a85a78f4a169a269c3b309a516762e2859c856f000415b466d8c6619b21f0c62b07c11c1e319870682130ecc08444af87ca12ba2b8c6af18ed13862708570855f102487a42ad88060aba124c409055908461088248841f10bc107422791c6089a380c1bb0e011f6e20e925a89a7110c26944338c9610ca3ecc1b512191f161fd88e0894f0ecc25347c3885e293a3ddc3bd22a11ee61db893c895f0fcc257421d8cb61aa42e34219863a1c0a00cc21d04320062293c41f0a4d1e0606d8ac88def086c10e880708820fda02bc41d00ad1bb62e28fd68daf10ac461886a8d2f1edc2fd468f8f1608ba2c8c3a70616491a293c72d2699008e10c821b004514161d384ba88b3087410b93be873720ec5364357a7921412034c3bd2195008e225845880334abc1de839a802300442e885050032081c37683d9002227ac41c82f913e10066034820700220d5c28283b3078a1b5c32a8019004605fc0be85bb0bf21c4429343578f021412034c0110a0a0f143e785908023004410389e280231bdc32b85050022008c10b820700d20f642e3868f0bb605341ab468f8d2e14c432b868f00221ee2034c531040e141432b86970d1e004403487b98ce24c2445940698dda0044011821d042e176c3f680688f670d643f6835086af1fac3f383568f2f14d41214793a31a07223c1c745046d1e061e28a668def081c37b477d8366237446f88cf10ee0a749c541dd8cae07723b4c2fb08ad1bbe43a84e68d9f18dc8a0469d85f612ea22cc75d05e50f8632a85c90ce10c0610c82170a29059631d8164803f081400f84590ddd06c63a780ed242902064369436806b0c2c1418fe6803f007c04083c9006a1414402880714ce0296536883714b1020600f83e108b900d600f83e10601007e008821b0032087400f8035082a1bac1fb800301021c1440c80e2806b06c4052821b0032087422d803507ed06c68aa869c814b029422d92f90d390296008821b003208741fb845d01021b3c05a81b1036e06e4008801907920edc1e08a1f13f2299c51d80a5148e290c20487fd066a0a0c21a91888ecb03f417842a1a3b247d415091b28d3b08144d645278d3a1a5c2e385270d051d8e3df837a8ea314ac3bb473da0b2073495c473b8c4a45ca37ec30b2185149e22587648a0b081c10182090a4e081c104850513a218ac2ed86fd0cae19c429889e28dfb1bdc4e145938f9e16aa2c8c6d714cd149e28289b513d626844e18791045e20e44dd847713e114162f282030dfa0044011820702961cec293873d13a21414317801902661a5c10490bb138621d42159217131214b433880a10c7e19544f881e303ca275c92e89cd0b22164c8e2850910551416099862f0d2e006410490bb138621d421592170a5a19c48e4863f0caa07944e6925d0a0a471a39ec2071341149e31785268e77081c39d45278f4a15fc29389788e7707ec4d347138a3e19c2388c52b0ce11c3e317846d0a4a1caca2f470989724c82293c62f0d3a1a3c1d594590a62149c39e47078f4a400237ec2071369070e42281c28def27c441c89ea8deb196c8a246efa2aa26b2376c0110046087410b835306a21eb40a646eb836e201421092328dcf195ca4b46d7907229b236ac7cd0f8e0fa448845fb874e49e22d8c7190bf6) (q (ReplayFast.packedGroup 6 0x17143e040dd95fa171457d40cfa8ee124c035c421033212841ab86f909f1012e210863b0b8601ac8178aa328ee1bdc067804b09c622e425081650f9a1fdc25a81a90aa64a444658123013e0f3c22393270dba0e8a067c647036a51dc38285070f16117c232846108c6449c332866710fa47f4480891509aa04540b2812b0ace2bc4409887103fe232a035c0cf0cb6170c035804b244e141ca3b81990f4612ac2a440cf8cb6170c2a182fc80d718ec32d85c3205e1f3c551901f0b7a033c0be933700d605440c684b4819f05b4067818902c9033e06780dd004d234e5928b0d0b8a234a468c867295a2342469cb15111a2282468c1fd13d9232e4f989d3034a22d62e289d890cf07f443348b1889a0be457e489d8f122a520ffc1ff07111f060fe89d88def28cc2e28a3087132b6c2e28ad8800f227410080068057117c23286170ac5001e1c48007005620ec4e2438983fa2272015c007113a14b41008add005652b41c4461f822a1dda1c4c52d04022b740f78a350ca606d43ff845f08ca118c58488391636141c58c878b0586187c37b412f8c9e2bfa015c8391635001e44e83890a5a001c01587c1114204bc58881a515b904be097861b0ffa119423084630cb61f3c0d28ae1292e0664a048ad5152a1d14516864301da06d49ff851691432c540d28ae48f831f0458a888d963e1f3c32d852d163611842319497033250245818aa9108e1d1451c864301da145c93781e48f8314b43fe883d162207bc51a87c1111a2c640da865b0a5a1184231949703322bfc55287450ca203b434f89090a2d1f0629681ef146a196c58c949705f2066457f8aa507b20f943a29441047e2a220b1c46108c6190c288402b871214b458e889d000e2c94100883d15d1001e0159477000e2be43958b20800f1084015800715e62a7458940078a0e1e64a3b86b708420f5431d902f100a06dc003865b0f9e066402588b90ab207842e981650b7a150c0c49290825f080456d402b884218ec26188a128ee141c1ea802b16422c4c003c7990d6e1a0422f80070cfa11843e781990ab2075c90091ff23de1f040b1897523f604bc1b593f69143130c296845f08ca118ca3b94ad0a0e0d5c382804b0c3e1e2c45885611236235426a88a11622227c58e48b1960a227c58748a18a32146c57e85d32961227e3ac8198913b0e242968a17142a21ce5078873141220f441d8a1b143a286432d94970f9e0be4501940907b227dc54e8a0b1137146c42c4873840a268a1c4c873113628241028388913714b44398a170c82226c41e87d91436281c41d8a1d14324c9c3e887450eb21d7450781851406143c11f89fa913721cc4fb81f507112236296861b0c4a2bd230fc52d111a2c2430f8af4911b185c30c8af090e707f41c440f581f203d4013487190262b62419c45f08ca118c30b883290cb1e2c97f4389934614b44ef83890c2e274c30d94ad13d90e2629689df0c821194230846307121edc2cf892110ca27b43fe884d036a26a441e81f113892196210852d13be118423283890f6e167c490891708be141c3c5856107aa274a1c4c87113da14b44ef838913e61cf641d8864871314b44ef864108ca118455189a90712111c39e89bc8713108429689df105e1d144e783890a5a277c28d89e5153a27221c4c46108c60e2428848718a5a277c433c83d10cb08044e24813907a2c2c1618b0c809f20f441d8b248097108431d804b02ca013c0ad84890d72204a086c3b30219218648f87b70b3d2176099856290831194230884090b749bc2884859886a1f7a427c4bd042d172632a85c887170e2c01384870af9212e3ba879907d1211e214842b144d210634f93bc9067467c2b148318f6e0dea3efc0ed0fbd13be22584ee8a5b07ec29647fb8e564aca296c52d040e26a2387c62f0ce1185646a84da8a5b18542f2870f0a5a02823efc46108c6194493881e48e1f1c3c10389f28e1f14b438787fb0c461f7a3fdc5e5040e185431786710c061fec4e489d311361cac4f2470f8bca081c30a87fb13921ffc0da846508c6194c43e887513ca2a7438783f9016a07243ef47fb8c2a194c3ff81b5040e119423187df13ca189ca29887d0dde26c23efc203040e268a389c1b508ca118c2fa888b03c500f604f803c8c2b081c3fd8831106621044e9862b0ffa17940da87df0cae1854441869f0c4a1c4c4e44615906610ac30a81e28fbf1f7c4184841885606d423284630ff61b0c44181e30c2a20e44f9461588ee18544de816113b120ce1048207138920c610389ec902f02740d747fb8ca2273a3efc9f304121f7a30ac5e505f2112c4d98615139d1f7e41c89c48fb31194230873d82c21684492888b10d51bdea1e88a08c2b1bdc32881b508ca118c3fe884d0c4a185428f852b15ed185623181b50dee194423287fd109a189431486150d8603b423086710c02180c32b8789110e214c28b874f15f2287439e8b0e8def220c3c446eb88224bca36ac41b0f4e30b20e1c42d0ffe0a0c1fe81c28203174408046c589721f62086c31502191aa614481ab04ea041c3e687c707de0b1234fc46308ca213233dc521096d1756225923a81ff03f417a4003800603fa2e5c0030da9022600180888b7f000c3fd421d800608722d3c0030fbd09de00182768b37000c2cd455f8006169a2acc0030b7d155600186a88a93) (ReplayFast.packedGroup 6 0x1f7e3e987f289c71854367812f107a20ec33187cf0e7a27942eb87df15761e9c27147df8c2a04bc41e883b0cc61b3c39e82f908962a9c0bf8a370056199c3ef8b008e7b0be422583d902fe1f3c003812f0c3a22d454e873d005642ec2e18879123248842d2473d825e2acc5148a911562146c3ef46cf825e20f4446804e8c2b04bc41e86150d9e013c58f8b0d162a27b42e2802b0c822af41e38087159a1f6451c825d0f563502367c615025e20ec003846508c21b3c5898b0b164219042e2802b157640bc1af86d50c6e2b2c57b87d9146e50241a087b70df2167c131892111ae21dc2738a8a8d9f1854097883b000e187444b86cf0e7a199c0918865160a2a1c85d82a910f21e2c48c85a490cb1cf409785c5150a1cb446b886f04ba2a8437b87df01b91cf645a812f0e7a1904432802b14f20a1c46b85f704ba407c51487d9155921960978641150a0a1c46b85f704ba407c51887d915851cf6582802b156d1b3e45a86cf0246226c55b88b5025e190439e8865281209d45148a9115661f6414182fb155a2c1c11b4865800e04bc30e845f08ca11843db87c70f9a167c180892110ca0eaa39ec12f0c82001c23284610bee18dc80f8ab1155a139c3ec88750e7a28a245ac805205e0d7c20d87a70bf217dc39287190bfe098c1f187030d061d64180489b8246001c582889b156a21d481784e70c6e2bc2091c12f024622d438d8ab4916b04bc2e28ab70e370f1c84746cf800e04bc30e86cf160a276485d8879123216943c5905514ad1b3e00383ff025e22d42e181230b8a168c56183a70d9e21d443b921711be21ac22b86f705f60f9c55046cf800e139c5788523013a2a7436787310e56411c1ee87990ede1b6c38d8216916b04bc32080070c3a00ac44d8875127e07242738669016a2bc428c8a9d0e621cac1ec83dd15021c6c13185c6913704bc2328461242e247c2cf87b7281209d45188aa10f122bea015c12f000e42ec0998879123200aa44bc12f000e11945878b170b8a22d4547889715f218dc395902f11360eaa45ac00708ca0aa438a889b8f16090c55f4897800e04bc30e845f08c602fc273887b10f2235448c84db00561c14099835f157d1856097883b107a001c30e845f08c6225c5928b210c6624449c682870e0a2be454780bf0c2a139a44bc12f000e225c1ea85cb1222107c4f287051516178c44d90b9217a098c38f8b010d562bda44dc5cb079a298a44bc12f107a2c7c58a89ed0bc6169c5668861157a226c44b83cd14d1226e0978641281209d451c8aa916061f643338858912f1edc85e85fb04ba28e2430c3c70fcd185630a887a8e7b2184a044663825e198c17c817f07b2112c44683d5161628c45508a9d15f6226c5784663961e2c9459085539222173441087250e3214b63e987c9042d0ea614784c8825f04bc296855315ba0ea458e87ff000e06cc22f846508c620e458d8b190cc62bd4313887d10ea240448a873d15720d7c38a87051512219e05f84da8e7b001c313852d0e7a2a2414382a90c661e2c2d28b088e7b001c313852d08be118c05f943709b62c24389c7051221198e29683a9163a154c56e8b1910722c6c09787ff000e06cc2328463271a18dc3958b09205e0eac3118ab90f1621f433145538a5a154a097c52d075204bc58e4663922a16921d4c52d0752154c56e43a98a5a1cf451a842b0e262c4432688671612198c58d8007112e2b1c36a8ab915fe42ec43a92170752078a44bc8970a5a198c58d871316221cf451a864d10ce2c2400392e50fb22ae42e187a70fe60f1c4ef48978a5a1c4c588873d146a193423284610f6e1f4417e8ac690e70bec282473d8a5a1cf2438c0312511219e29686631636172c58c4813874a12ea3e0c4270a091ea63a280e50a2d1cf60fa89de8e271f3c32d852d0b8e0f64220844b15ba2a94389852d0cc62c6c24b863715ea1234003852d0cc62c6c382882d15120aa458c47138a5a1c4c58480070f9e196c2e3844115ba0e0c563866316361e2c11787a715711c4e29687cf0cb6171c1ec866307aa2c6a332c7550b610e1639983848cc714b457f8665089a197c2e3926d0f6e1f3c3a28663162119962968a3515fe14b43328add0856001c31487fd036611942318651109a1c4c44183a98f122a9422581570a5a0be45888161158e1f441d48a5a8ccb001c314880d0ffa06cc296846508c2118c0d28b110cca28d4326887d112e213443a885311062bfc19a886b0f1202d45638aa5203e1f441db9327030a021413a86030e8a2a2428884e70a322bd4278931509e9199629681a516220d04a0487450f6e2bfc331c0070c521ff40d9846508c2118c32488970cc6214c0ab8a050a2d198e00386290ffa06cc232846108c64eca2d2c00708be119409985668aa708144ef44e3878e1fca255c0b5094f04ac0b243cb883a035c0ec4007800e14b450b81fd13bd06269378516809719741cd81ec800f001c33181890096170c2718a150b8a284c2558a1b106e20f450e8a0914320f2c9cd87f70f52129c12e89f689c7012c43944ab80964924504883b143a172c50c44a788ca11843db87d1140e0bf60b0886b255a16920ffc7f7094e4aca0d4c47d0cf5062602589a2824722d44e9411590762b82025c04b03fa1cf2025c04b03fa27ca025c00710ce2344469804b019e04540fe89d2822b)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x23f63c5859091f7244485c871f077d23ce20f83d4830b061417848ed8e5a0aa446b879907a116c63ae85b1292e17dc13a87cd0f8e238c180912091d3235c13148e384c64a92470c3ff07f63192111c22104461a12287c8d70a1e46a424887cd2549093e2108aef049d236609390168e671ccc390821690df3ca441d8f9489fb13f43ae844b10de20bc3e383ee8cff0f3449c87f90cfe1fda469c255011e4662468c4050391232e1448413249a0afc35d8a4d21661602461c8c30f11159e3c5856691631e2478948a188fe13ca37bc4290ded225e32388968d0b210c342489da7ea1fda44dc8810f11225e3218d1e8cfb202494b411d885619f2003c0070239084600382108d0b001c342488d800e4e52421c007108514ae14584c883bb14ac0ee4867885610a466e485b84a621661b4810b04f90f7e3bc870508b20f7a420c5e50ff120ce2098cc6902f18843c891da8fb314ac3bc451f8c5a147c0ee47af877644023cac4ad0dbe22ca2b0c46f0ac119ee23e85df0cf51cf641e8bd48def109c72246e9907a3ca234fc52108fa1ddc3ad88b28d0320dc604467fa1de1b8412987e48cfb109c67d4679906e20f479645e19e5620ec7cb45a58ca23da22bac30b0955070631d81c089ef1c1441644e38f9a0192255c883110a211446491f888cb1e2c382833b0956527a231c70d105911861b690aa88bf4f2412983bb04f243bc02191c30e4a09121efd0e710290e2620a835f0f4e1c141a982b3843e0aca17ec645049b146c0fbc4b90f1203b43a7899483130f1c53a4185824a01dc0c141638db24a241af412f87d20bda091c6df05f90456116947281bb026c08c404f8cb614ec31988050756495c3d783d907be0874a61926c8057178440b4007800e04bc015883713da081408a402b81ba045410289f2800f045492480dd024621fc0b18b0f10f22464406804f000e04bc30e868108be119433c8b21107e225c4cc930100562afc3ca886511961582015cb0f000e04bc30e802b0b4a232c3c5939a82c7001c097861d0366119423187ff0c8a17d2091c1152492048c10289d28247037400390bb02462afc1af902f0c6e2be42738a8f0e5a2c82091c115024608144f24123800e04bc30e846308ca19140d987ff10fa240485d81152492117c9a981630cce048c0c284d50e0a0d7c10289b6830b27244328ab082c74d4c003812f0c3a118c232864503661ffc43e891508be15843c582a902c608144e44163800e139c10289b0822b03740278007025e18740d9846508c62ba43ff8645106e045443e8ae510ea058c56d818915b20e240c288410f7e2b020c4c0070c664e341438ad109ce29ea0c2c007025e18742318465036621f448a887508be20cc85d856102562abc3c589c508360f1ca304163800e04bc30e846308ca06cc43e887502c6001c097861d11d61c1c557812b23d9058e56c89c52176219455740dd809e04bc06e86410c8e190c4588a2d034a28ca06ec189030a013c0fb84e301ba0f4c3fe804f0b0e069445085cb0e7a2b6206ec04f104606140c481f709c61ff441f899712ca04bc06e846102c628b451c9249116a1bdc518802b1451058e097867f0fb221ac1268667110e2164429857502c503760978ad515fa28bc58187d924920372271c007025e18740d9846508c617d444584e3034a0be45168ad508962272271c007036604bc30e846308ca17d4445846110d628b410289a888c32b6c10289d883ef208c0bf94090f9a0bf423081f703f22b6a0fbc007036604bc30e869f12120d043a294090f6e21043338163139e07dc56a44618cfa19e423087fd107e266c4a986e922990bf692e92a100ea09420c4c185009e2b840d28b1303121edc1268a3703ee2792126c12f0c82119423082fc831304bc0278ae1034a2c4c320818508c2118ca04801b146e1d143ec886b1602199c42d4185809e001c097861d0366119423181890ffa203420684e30fa2407c6ad9327030a180c31f874510fa17d434f8875111624240e480b510ce13dc5708a3716021e240b1851b154e146457b80851502093491f44f7a03e18fc30187d1030a4c9c1c184470eb21d5427b4867877a0edc4e244f7800e04bc30e840d08c611943fe81b310fa21d40e4869f124225f449f89150d9e1fc43c5881509ee085c3ce8867160a42ec55b44f78e0a1e2c05a8007025e187422f84650d7a1fdc27b85c30cd215842678af090cf1194230882702ae16842e187f68d9f13443f844e3809e2b0410289bc831304bc0c48ac1159a2b2c0d29249116a2b145618aad0b8a00aa0c4c46108c61f4480f8d5b264e18fc3a284e30d9e2c7c581827515521e240768188908f214c28b46cf8fa206141c1812f000e119436a866316262b8455d912524921e2c58585c50485198e3e8901f0c0218540c293270eb21d541809121042d185618e928c89c728b49278a38809f04bc41e883b09c610ac2138615009e28e46ad8acc8c2b109c21583d30c2a198c5658d5b146d198e21384290856198c51583e71525198e6ad87d104ea211a30ac007025e18740d9845f08ca118c5908acf0c2a2c5c44b86410c6624449c6887d050e1c1457c890110ce2a3a30ac7bb13e5138e097883b000e20f430e86150cc61b3c2718b2113e6219455f90bb10f224642d2878b20aa29ba432c5d71f8a0d7c3d383c70602) (ReplayFast.packedGroup 6 0x4e6419a812b016a0d548bb82c4939f270c17143298a36242a171c64705c507de0fb8be71046033c2a480cf03f207dc41b8d1d019e3d0480387b706523662126c875217507de067824d03f219143308bf3278207dc5ad424d819e093441185498ba61522126c9cf0c8a20dc4118bf5049a24524edc4370ffe4b324ecc7050d55268e982924919110f4e4839217036a12e4288848b0b6e16f4299815710fa0f4c0f148cd8e52233218ec39d073e0fac18d831d04b609641f789a293af1b740a249d3821e46e24b0c4150f4e0d7c38a832d07820f8c4b045b98b7216da4a5ccd109ce30a22a4d2490a5e26ac01d8725239615242ac894b091127465fb8ba70f122d7a4e7c1f9019d265e0dd91ea903b1ff440e40a58d7602921c7c001071d06b632081ac927b146c4cb434b913e24f219fc34b067d241634889048dd710ec375494f92a24aaa48fc3fb129d1df620f891e8c2b1f2c30a46a785120da2339c2730ce51a96204877c83bf0e9c0ef422787fa089a0d6c6170d4901b60d6806c80e7176c03944f986ae13e2023c417008d1256214842d0856339213dc42908563382138c4270d4d033e138883b019e12543658beb019e146413d449584e2033c28c851b139e20ec41e8f771ef609ee2e9865b0f9e1a0c3f787f70706227c3aa804d127a0f3c022809f092a12dc8d5827a939f033c28d82711076174c3658bf70aa622d444f87cf07062fb45d783570fde1fdc5e0830b166e1e2c1d290aa9397272c0cc49c789ce37aa132c41b04ca125a138c271019d266e785891d8a363c5a138cbcf0a362f42067c271123a20f45d2891d107609c40678ba6923b2e5c138c99b138e20ec41e891d04e23d7c69f8f7b12a21e24076888710a6265c4e1c745007509c648e883d0cb62d745f487cf04e22fd248ec83b13862d7c41d8c130aa624744e785c317d62fdc3c480ed1106221c43b88530a26122c4e885070a5e01124e8c83b13722d0c2738b90939f191c334893f242e1e245fb49c393860be41ec83d50f9e191c1c1865b139e227c45a83571912274433489d317c209c45f649d38b86274c5e08baf166e2756910822e93a71e241388883166a45bc5d649d1927e250490b88770f122fb45d790bb166d273e3e7865b17ce09c45f949c38cc2270c5ad49cd9e3620dc78c49cb913e1d5449e49c79336271a4e4c4e71bed033e4cd865b07061f3c17c83d923aa141ca3b80cf15de1e8c3cc806b12aa00c406b846b8ba611aa4e3cbcf169e27243f68bdd0cb61f3c4e349c9969e2f3c4e48bdd05fa2f424e4cb4f23aa141ca3b86b717b2196c3328555138f09c45e8447381ae14fa238c47308e21a124e2c5ef0415270e44f8357041526fe32186471a0926f630c861717c126ee17d8b8c934f4e1c635499b933620f441d89a7133605fc41d8ba7133620ec0bf8beb133605fc0f7883b13722fdc30c842916862e4460986ab05060bec05f85530e0a12ec600835f1776053c493813304920cbc0879070937320ec4d68c12936f2dec2738b2c936b396441b8e5a93673c9441b8f2293631aac4d7c52f219d266e0f7899b02fe26763f68bdc93372ccc5e78bd1172e05fc5ee87ff0e9e2f644cd855317a5266e4d68b8109ce267443a8bbd120e266c19749ad8e5a26ae2978778935320ec41e89a782fe30524d2c0d32459268e06982c493430d7c3d387250e3214b42e987ee933b10bc141808117560d7c3d387250e3214b43f883c516d1020620481b3061602024cdc0e5132d01367e287ab042d0126122804d009205923e9c9910391099e03482668dcb124c3e986e4932f190ca2349958d6e0d624c5c5c30af5260621c882a88d716f42db93370a7611aa038c07124cd25e62fb936492ef4a1c13e4975859648b23eec7dd042d22662a089748b734fd42dc44a3894622624bac7dd043109ee13d93d124d1249624689250fe501162568045096925763fb895d0ff10116022937e8c1b0a24209944b2499182e306860a912b06ec44a496fa85e068a4b5c61b0c322fa24b3c77708f61daa4b2cbcb106e2f324b1cba7106e2e924afcb79106e2dda4aec6bf0a591e1e29687f6857f0b1435d82be8e4745ec391460b8c161e1c1fb495b8d1a42ea4a7c407080a321226ac4b90c32239c4a784d492b33c3441b8f0e92af3a6c41b8e9892ab227c3328216927b134449e4271897203b4138495192a220ec41e8f9e92a7131ca4849519e6e20dc79a494f816a48d24a4c7a71292044a4a6c4ad1297011425a4949a1164af24a1c7ab0ff11cce399835e8dbf1b7c25a493d8b9a1f3c3f746d3884e10a472045138c8612e428d85128ae71b4c2b9493b8a761734a6449378c36187464249358c3a185c63e40df890e037c27949339d923e2c85d8cb292631cb4488492f8376408a1c2c41f0f460e1237ec3a70df924b60c987f6925720f47ad47358bf2473a391c7350e46085a09dc4bf02750d461ac87e906a10d263f783490fed0cfe000833e925310b421b91ba924f2f341d38bba88d717e42a1846a924b1f243994151803a150ca18400d801a05440b2408f878608b404794a6923f1cb4918491d8c2e24722e0c48b0b81247630c8f4a9237344441b8d0e922f12e4a4a84d486cf1d741b3491596be20dc5ae4913982620dc608490d8f6e09d2233c46704e9005e00b800b02a1241613187590035)) (q (ReplayFast.packedGroup 6 0x45ec0694a2396662f4c0998baa94432f4459b8bc1045e2fb250acb97165a2e545c9822f173926560fc8b58847708ec605479384022cf211dc209142a302c6088bd9047607ec5ad423b97ce08ec5c6870d171a11dc3c994a1174620b450f479397923014435888310ee080c505423b88ee2f245f3862508021ff41018b3f04762e8c51081b5084e220c90b887711ba07240e380b502561e4c22b8b7512de2edc18590bb09562ff40ab81610dea30123c9cb75074e25bc5db423b84062cfc23b8bc90cae112c14494a129261d7c2e38c0504c61edc43585fb11062edc43b841704761e4a4b7c417045a48b46a2896f07d62652510c78917e5287e1018b3e943b2ea44358bb280cb1f3c0324a1b83f62d7250cc1fb169d285e0fd8b50942b304c408cbd910723042132c8dd0ed10036a3b87250bde18ec3328421036e201c223826510220032509ce670ed23802495c92b1e1528461e282351cb90996332826504ef1a1c3ac8276941b20ec78545ff851e009a143c665050e0aa446b88e90bee17fa087c251021e1de242bc8570b21281e90c876987fa10a43b449fb8d563daa374c6e91e55275e99380c913ae04224e3c9c718f52766a0487c706821d641f789aa89a7104c7f5400d84ee1d6438084d3060219f48f0800d052926a626889a8937313443e389a98bbe1fba4b0c75d0075051e28d814688cf19943ae84670e4a1dc2012c8330049240e29784a387761ddc3bc847b0e4a0efc3f8879903ae43ba23ac7a706be0ecc3928719075111a648885df08d10ea61df87f082b3493c924805b0f4e0f0423a896123561fe4251815886a7105c0dc844507660c54a30908b06a629f4481833f077e0ea24c9c6791e5524064448993208123be3d690ea90231994233872524ad1aa6226818504a117fe3cc86830b7f1d6410b44fd8eba13f49938a8c8ab721ac6ef4145a8ee18ec89286b7120a0d5a012c3b70f721f44993835b0dba09d402c81450fe252a404f80248597146c64a4239882e201c3d3835f11ae1c842ff41ab900e112c5228289082e06aca2880f70b7e034c11c855a84b3104c3544139851e27ea045c0d7076208b491682cb051604e4045825928c514ae3558f6e875314ac40840038776094c021800306d20ea4880410d8f4e0432465c51b18a1230617e8f128f3723bc1f444699042033e3928719077d024606780910f362f3c41d94a117d50fd64d589f908f61c94180852d0f321fba023c46907ea011a3f4c427085633da3cdc79b01222f9a3cdc091019e0d9c5f5843d106e2fa40108b6a8c872eb485d8be081e3146c48e883b1ef1024604880f10c8605fc3becc1310762f62366c6ab17ed19160bf894e809f18cca65804e8c8707e404845a98b6a16a43f7437986f237dc41e8e2686f320ec41b8df481e3024406781ef03f20d9c1bc8b4317ba20f40788c1486f3033c048837903f220ec36687ec86f3112407e8ffb02f205cc0fc836706f22e445ee89b913510de641d87ed06f22e02306c3e9007508ce119827e8afb190c3228f1a89ab027c08c437981a61df2048c0cf01220de45a7883b16be0d9c5ad43798122033c0d2843d122a00845a24091819e528426a8c13019e02445ee883d182a03c44fb8b4281e3033c4768b91135627645fb4091819e186421e8201168602445c880bf09ce21ec46a80f100422de2078cb91182a1c3426c8bf6812310f41008b43051223b40428413182a0e941db83c9078210345e68bbb08620c2c4608c010b9a0c8405a81070392024481b8875048e4eec03b88c501e20de2190c3c107920edc209843d07e249fc926860d11960adc007879b06411356067883b09aa244c5ec8415225e2dd226ac83b019e13542be87ed17021b3606786cd13ee2cca366c9ab0c1727645e8457d819e20dc21e857d0a362fd40108b6c8afb033c30c8647106e10f4100857d0cd2170c305890100421b34441887709ce2ca2366c41524e610f401082012102055c366870516521aac5b646cda90e1b343f48734920320dc067843d0c1608045a089b117e9182e5c7802116c115f621e894110ee016c2be84e716820084594457d971e2cac5be9249140d135626a88ed0fd9135614488370c8e186421e8201010a104c4768b4117ea016c89588330a362ee43058a0d0cd2170c5078875120242ec46891ed09aa2ffc05a812b08de232c306857d0fd24cdc39a4a0f8872485c4c490810666055c072930b01221d149dd80f11055283621e8289127e250490b88770666234407280b5206e002c3064a0b971a139c59f45418a824a32504c51b17ed281e85d8b86940b389441d8df29407272441e8cb294031d6c82549fb88864bca4fcc75b0eed27de1ab89f58eb600ea4f9c51b1a4509861ab875b04c227c617a810f0eed27be22181b7083a0a2406b9231057e19f41f783e9150527b607b80fb004d27ae1dd8253283d279e686883b1a79246e48d883b107a34fa4e4cc85106e321a023c3b3008d258e4e48c868a93146c9be41f781a60afa067c0cf034a07dc5d180cf0a9207dc4b149e18ffa4b320fbc0cf034a27840fb8c1293c3033c0d280cf0a9227840fb80cf034a2faa4f0c0cf034a278448949e589ce02fc51249e388161c343fe84e7017e21d443d8fb7119e229ca1c49e1819e06944f081f91229278606781f7034a273c5fb49df881a) (q (ReplayFast.packedGroup 6 0x147418880eb01ce02f43598843112608a205dcb8103822d3a011c00703f6001c035802317b62e3c5d28be90a62080c5a090cf1059008e0ee820300462f3c5c18b9916a22fac17d81f280474f240118b4f168e2d7c5938b491696125414182fb03d1008e3178101279214c401189b7173e21d490b886b172a128c5b14023a792008c5dd8bab16fa0bec00f8bae8047070c3178101279214c41b984a30ef21c1405d82fb00462e445c487bf0bf502ee513882d01761b5c5bf437386e60bec5b0437396c210d4141837304921ffc5bc43739686007c59b41dd8c5e0772140d2e517a907ce00f8bde83d31ffc12441c39702070659984e710ea485c0afc78917a1051643a92170f122fd205dcbd5171220b45cf400780d62f940e18145000e23b4606862506e607e45ac8201167a09646078833178e104c93983a5225e10e45f88651081a07cc18590c317f61734507832110ea2a7a003c1c303f22e845ac843517ca070460686250386051420989dd03d22ed40ae8bc7078208041a2832d167a303c1f183e5081a194c5f884b90f121d3c07690071106221c43b897f10a607240e389df0a2e02ec05c815f000d07a65d08b59086a1894209883304022cf40f48c0f0ca607cc1408bf109721e243a788830cee21dc4bf88d1099e476a140cb590f161e445fd85cd17e2401c3db87ee83e72d643298bc70616101c0da87fd180625c443587bf2732220c1bd887712fe211419888d123b60a04a1f41e980be2dca0e0cba1038601ac0a281f916b2070438a8bb4838307a45fd81c1167a42ec1c28874828b070c0a281f306e7016c5da42cf88e2135a0f9c06b038605145f281f303f22d645c58c0d0e1a080459e80bf09ce52047db887517f61e2c4c48bf10ca200ec2ef87ef0e8a1d743db8981181d07ce0a281c3082a07ca0a2c1c3132a2e2c5d0828303862f9403581b5086a05145da8411078208040ae832d1fd62cf45e383e3181e02fc27384090ffe194c43a887b242e262446788a721020ccc1c48373181a20ac38682d713c905160da84350506051420e8c0c828b10d41419249059e2fec5e38145181e1ffc0408792828b49245fd81a5028a300c9728b3c883b278c3c942cf882a44645b94261817e3fbc27341c380d62f5c0e1826111da13f48138c0c84c309845e381c317ae2f940358b8b083a0f9c6078465176a0b3c3ff8aef11d62cf45fd81b309ce21fc5f8864f06ca14d44d08c0288cb0f9c60782cf06160e9c1f38c0f0ffe0ff421381ef167a06cc27384bb10ea0abc4c488cf17f60a042a9806724b2300a20ecb8b04c22f5c5f2806b16b210746078839181a11945da8aef06be40bc59e87250e3217e42fb84e710ea485c840815712e214b42e985ba88cb09845eb8b8b083a303c0e18be500d611944fb8b3c88cb2f1c18583a70ffe2d6421384e7097621d4157921717f642042a98970883b070c4b0806a84c3070c130800316e5098603581c328ea303c5eb826111da0b3e41c8c0c84c301ac0e19475181e2f5c41c8c0d17162d640e18be500d651d46078261167a139c43a921721020ccc0ab80e50f5e2dca0e1cbd717ca01ac5d081c3181a0b3c20e8b8b13b2409a20ec70d105a131a167cbd7174211942778b8b059e2ed45b983c5013e1dea167d027178e0c2c1d384ef17162d640da84010c4a1ff421482cf17e22cf43c490c3242e2fec46e84570956055c37a8970859f10745e3830b074e2d640da842901ae2fc425c86510f1203b44418887242e2114426885311ba0a042998457058a0afc25582cf0e3a055c4b8851704c6196c2e044ef978e2d640da87fd17e21e240768889044d0bfe21483a706160bfc3b4446596b218943fe8bd71742409c0da932707061f4480f87590eaa300c5f8863f09721e24441884d0a6a26a45fd41c397ae2f9403581c309de2f1c2f7842905f628bc60787ff145a0bec14183fd08520e9c18582490ed22cf446f94770a0e229445e8464945f2a8c45a8b3d0a0a2ed2277cbd7135a198c60787ff085211d45c58bb505060bec26382498c4e02fc12484ba838701ac5eb8be516b213bc5e381c30bdf2e2c38a85ef12620aa45da8b3d138b1a3c5fd41c3836a271460781c3145b2ed4577835f09ee2cf20e1c2fb074e0c2c0e149c5916a2fc45da8789074e281a277c06b16b22f5c4e28663181e2e2c17d801f17e1131e0f78b3c870b485c3c48bf084771a3427341f3a25e2dca035c06b1815058e1a0940903721ec4263816280d708240354073a5ca2d6a035c23b070a2f9c5ec8b8d00e64f2423b8bb71792109c1d3806b167e282c25d887505f6485c5d181fb29422d6c4358c0480d711dc5e493c9176e2e3421081f328ee13bc5ad803100d62e8c6028a2b85f61b5a039cb8d17b22f9c60987ff085a4f245db8203167e282c9d2862710ea21dc46f807317460a0c17d82490ed101ce90b93c9176e10b43ff81fb16b64204199815701ca28ac5ba80730f5e2f22039d3c9176e21ac1d3830b180a0abc0398bfc9457189c25d8249074e0a045e4836916e928a617d801e944f2cbc5988b270dae2cea11bc23717ed287e3139350870b0e145ba456583f62d7a1c2c23b083e18bc5ec93c9070a51643d28bb724ae1e2c5fe8721143e42ec1178879179224641df83bb0fee170c2e885650a6a3012512c78917bd0956144825505da) (ReplayFast.packedGroup 6 0x17441408bd284530c2c0ee90c317aa0f845e941458886094c1dd83bf230101960328839028907ce93b8b668383055c413414580ca1b9c5bc81fb0dce2d7c1018b430a6207a4a2981450eee11ec5e6875b07d202f45dd89270616430c33785db09a20f843f7883118110196a29806516ed0406480886a80cb514c1018b4103f62d743738c150a6207a43bb847b02020fa45e580bd17720e9c03240bd8512105c916825514e501960ee8c070ba214b40e04057800e01ac0118057179e2f7c50b945317d2019405e41e98e521de2032c47728a62fa41018b350c5206cc298840117321e244418877038e2dac3bb806508f608a45f1834b0c8501965df8161110625fca298be908021ff45cc84290ef21ddc3828229102a2eb4198832b03d1015e003806b0046015c50c806517ba514c5ed8203166610343128b970ca62f4425c874f200e1e2433b87b7110621dc4bf83350b56133c8b941c38f22090a032ca1928a62f6c1018b33081a14c45cb806517a21de438287290e3a0fbc13181c307c6501a0a2c77908f61ca40a24057800e01ac011805703e6514c167c83916ed07ce02b853103e615943bc872904ba2d120f9c057040614c41678b7903e606d403287790e521c741f782f504c62e545cd94070ca20f8c86983030f3a3f144b48b9f0a6621ac188c88b10390c0e1e790e714290bd603281f308021c14394871d07de098ca0383e303862db2167c47716f107cea298b7680af080c298805703e620e4a298a1a83e720e43bc871d0e521ddca298b4102022f2c1148bb9074e077460385d1094a07061f087ef0d1e2ffa080d45307760efc3fb87f10b8617442ed878b180e2ffc29a8243177229cc3ce83ac80af14c43bc871d0e521ddc101945300ae04040a282290382159438e872900ca097413183ef169a2d2c98e940706160f8c86190d316a907065a1825d164d040660a825d16b9015e29887790e3a1ca43bb820300ae04040a2822903822e9c5ca8b9300ca098c18583a707de501c86183e321a62e720e0c4010382249c0f94229878a29cc6e2877a83e710ac20087fd036a076ca2981c1179a2eec18590c30cde0f844e88c0902c207a625586d683831c743948705100e195c032826326760fbc1f190d3038607045d741c38c4a1ff40da84b90ca21e24441897f109a2054299878b0e0507065f68791144105161dd83bf0bca1fda080c5310ef21c7439482031686019413183ef280e0f8c1ec83e521a6179404f80bb9f9e12da02bd453182a514c1018b41174a015c0ed865728a62e945fa8789110621dca298203168214c404f85d902322ffc85d8bb9245a23d4145830280af02d40a28a1e8047001c03580230dce015c5e78beb0176015c5e781fb16a218bc9e48203175a2cd40808be303822f842ed846910421a5c5df41c1a7922eb49728bbf08be2daa02bc1fb0a621b9c02b8b81169e06d40e08bdb0c4a1c341018b3309ce02fc43d887f1f6e23540e18bd083831b9c5ee81fb169e194c0da87ff0c5e080c599810109ce2f5443a887f242e21ac5de846917a227f45e940578dce015c5c881c110722e3a0e0c05704062cac0fd8b470c5e4f240808b7d171207045c385db08d2208434b8b7e83831b9c5c881fb168e194c0da87ff0a6a42ec43f83651709015e10181c100ae20e421687ff03f62d044f48b5d0366189c27380bf0ca621d443d887f242e262446a90810666055c02e81e90bf217dc3158bff17ea0d9425c80e90a6a14e429b8c070ba216ec3db882b0e961d1c28482ce83d303940fd8b5d0ca62d0431381b30ffe14c43738101180e2fd425c85f50a6a16642cb858d0cde20ac2ed87450a1248149ea82f480af080c0e081fb0a6218bc0808057164e2d5c2738875168a262422f877724b22d3202bc42d0ffe194c0f484e710ea21fc90b898900ae06d45b881f310d611a45b341f396e22db44fe8b6e80af18bc19980e50c4e194c0da93c90ffe14c422f87770ef2280450e8745060220ac3cc87b7092e1fbc02b85db0a6617d425c8bed17de4b945e041e9a79207ec0f9845503d2289a0f9cb3b27922cbc0ee8b3103d3117c59441dd86161d8a0e0c1fb0a621b9c5a18b5f0366189c27380bf10f621fc46a898703823054386851d17ee070e3c584b90ca2136c40e846f0aa219bc2ed93aa83831b9c5a184e710ea485c0fd8b5f0c5e0404604886b179a117c5bc40bb90722fa2032c75909c5008e003806b0046019405d8bcf017b20e45f540bb80d6001c01181fb00ca02f403280bb08161c3414181c1169e2f740da84350ca6080c59984e7017e27944f188751f6e2eac90b89890f162da419983c505ae3e9a0e0c70d105a20e41018b42817b2e5c41c8ba681772e0441c8b9080cb07ec3fe8065179e2e0c5cc8b51144a11dc5df81b51112089c0768bde80cb080c23b806516f626dc5a48b2d172a1c3443a80bf242e3edc435878b0b262e7a032c203017611dc1018657017a2d1c5958b7f03822e2403285d10f9e04043a28b850bf212e4328878901da16dc443848b108d07060da8401085220343fe85310c9a21ac0b09399025607045b0877908f61d0457684550aea2df20e0c5310dae2df45b0877915da11ec3a040bd8e1a20b44cf8b27166202f43c48b36817b1ff40da82ff0e1a0bec14184010852220c44488a512fe211411390932136)))) (q (q (ReplayFast.packedGroup 6 0x1c1c6d144e382ae51cc1e6847188d2175c4ae91bd0d120912234c5e90cfd119e027802f000e07f4618809b28e60f348cc82570bd21fe449c86bf06020f42158c1db07f616c47108efb06160e9c0fe8cad071236dc2738f9128e621e42a9821f117e3e1409983368437199413a94970bee086a0e5c02f009e001c23381f503fa49ac0678475012e30c431381cb1d863acc6ec87ff017e287c43a8ead09720a043dd8eb6839707f406780971862189c0fa926b08ce072c7108e0f0ffe42ec43a8e0709720a043dd8e14839707f406780971862119c0fa8db70ffe32f46d186531b3a030c3dd8daa812f026ca6a404f805e001c02781cb0562025c38d8e34812f391c6e581fd18ae0ff418583a7012e154c7379437026621e445f8337043e51cc6b040979c8e0e9c1858e811cea1efc1bd8096856307dc23a8e3483ef0c8c4818d608397001c0fb81cb043b1c6c6ec41cb800e00bc10e81f7099a0ffc31381b3009e11a43ff842905f60a0c05f8471078e0d7c38282b1114622a418488550396044a238c4cd05060bec0df842908e113360fe871b18cd11a67108ec303fa32b4166c4f706bd07de10e8007005e013c0fb8e211bca07f462181b3074e0c2c3ff83fb085207d466781dd1c2a154c70790bb10ea21dc90b88cf11be0ccc166845683ef0c8c10e8429000e00bc02782fb050611a40fb42498e9e10ca0fbc2490ffe07d40fe926b03fa07da124c1fd19590876003802f009e087412484cd08ea3762266c4cd08ea136e0fa8cee899b08ec23a8eac8493092426780cf0999092621482fb05060ffc1308249043e1ffca398db6843b001c10e81fd09af07d4613421d800e00bc027821d03fa310a10ec1fd0439033e1de8911019e42e210eccad05f6007c649404f8cc608746e5804f116a38d2027c1fd18ae391c04b83a706160ff4273887510f2358490b88bf10d639d40278e6f02660cdc232c21f28e50876331821d1bca07f46218465099f07d4667446588ca22d46ec446588ca385402784cd9c1e42ec43a92172209013e332804e88cb17ec97287b70abe383a10ec66311e207f4232404f809e255410e85550f3e207a263c09b2331119614182fb08ca22d4238c46918cd11960fa828305f60c8c2348465184d11a61fe84bb04c2087c0ca446598ea0e9c3b488dd242e1e2464943f1940e1e221b7c8db1f6650da0fbc2ff18e90656a3992b4812f07d466f402f805e3d52047c95b1e7900be0178823129e3cbc6d9800703fa07d4017836f07e2025c69a8ca91dee0f3404781f71d7d023e3d3808f032a03cc00e813487e3026c21681f503fa49ac3ff8717079a387469a8ca9017e194c313938b10ea485c84081e502ae03948808ef702c23e342eb81af02560a6410a8ebe8533189c05f938b10f222fc42a83a706160cdc14c84ba86df001c04d81f5005e34d473e8f710ca21e243a784b901da221c33b88530a32145c245904683ef23cc7c0841f25ca08bc7c6878b03ed0ce61d38338812f094c19286a70772025a0fbc5d703ed025e07d80f7012e009a0fbc7df124906561448470832316f439a855924ad04fe6ad93270f0634d209ac135027e009a0c4d21706dd00be0178f2e8113178c2c04047a64e1f441de85e3091e1fca017c02f000e07d40fe926b1952189c0448f9b1a6a3e647b8842b0ffa12e432881f71cfa0a240238ef729423e34435816111064e6443b884d0256287c29a80b51f020fc40c88ebf03120d844a9419190d62214464888710a60584225865108560e9c18585fb06ee1edc2ca8247254a1ea4178404783ea34d42158f99264e1f441de80470ec21d7c9648ebf0322055c0ca93990fe604cc2688f8083ef3dc432884b91f321ff421583ff0c4e1e244418877109a287c0fb8ef708ca3e346d9845f8f9e175c1e687f683ef1e24441897f0ca212e422382f9264e1f441de8f8d0e8a14d433b8f81099e178c86341918fa2112c1448827073a12441ed831b03ed0226313873f20c23e6c22f844b1c3a34d47cc8f7109ce10ac3fe84b90ca221d490b887d05f2078c7c6886b0b321a6c3e88190805f001c0448f9b000e07d42348d351ee223cc24a8f811d7e42ec43a92170f1239f401794a11dee4b947c64495883e0d7c11c87a7078e1c841f1835511d206843f944778896143c2fb94910b8e1d7c4744471811e2692234c00703ea387469a8f7109ce21d490b87891cfa528410891ae809f173c29d804e866336cc15fc3b922010a162489490811307f4654402f8512107c2258089020e03ec01782bf246219f424884cd0ea5084680f87d1264e0ef430085f70ec21d7c30a82170f464b1c1d5412d881a1ff4185812d0f1a0cc43c7884506ee0a1410844659f321ff41ff864d10d60584441939910ee04ac50f80b51b6625bc75f86d706160e9c255445f9c3a20b473e441d8bae3f143d383c70fbe1cca1f0c22d078625d21c4cd391df638841c2d2df09cd0dce09a8026860737c405f8c8085eb2fd46038b5d174a06c45e542818c92526a12ac9bb17b108a633288e92811030e0d994370a6a030a05ecbc10f7e2fba011cbcb0f7e301a003c0230412001a035c28313c50196141842f13c5015e141843513c5008e003806b0046015c0328b690a6207a41018b3303f62d3c3738bdd28a62f6c3bb847b07d202f45d58145177a08a41d289390bb6) (q (ReplayFast.packedGroup 6 0x58c41d8bba89b720ec5d38ba3116a20f45d244d7813a411a267d02f12a1100e41d883d1d0d0e4617d932282c70e442018163080622d420d87a7091a0d048158870880707d420144cd8c7a151a201c40308e320f4608444385f6311207cc52301f203d40d388a0880707d4a04883d1ab609745088b7687a314a412e87270ef10e461c881f508a220ec181877c872307d441e883b182908d61e2823520090e2e3c5856087130ca42734337907a3a0a199c7cb21ad0c3e41d883d1d910c3641e8ec4860722d4577871502aa0d7c5d38b91168613dc5f5425f8a521cbc3bc411b8a52036c397825f0f0103ee129844307761f4408d9499234603dc07d81250086009a14dc1b508621ff4435888310ee211414d833485af356c4a740e78ca61ffc21a82830806139c43a92171312233c840833306120c3c1868157073a1edc415874d0e920b5c07342c5886a5132154c52907761de422c87f0853b1f4499387f10eaa1d6426842498a5e41da118c52f208d07de318838a83cf058482788ae830f13cc94a8485109d003e007800b030d023604a808d004d058e38a816282271ec439682a90f420f42017c6d9042d007e20f8805089a197ca0488e90e420a341c881070589004600889ad00220a940038205005d004600f801108362a74008871b000d013e1e38d408023007c3fd8337040a00446f8804f1bf9004600f80110ff60cdc1028e95009e3a8a008c33703ea0042047c40305060922008c011003e0cdc2f188210f6e2444382938d0b9611c41ea83dd07b2033c2a981fd040a49ac0478d0b1e123c9c769830b0226395433f92b506061d1447b4113861610e43ff84030506276c219823111060b5c457408f866e08140278d191e9a17ec76f4011866e07d400f87fb08060cdc102808f00223c7c7848ed306160e246409437026621e445f8d8b28e6087c19e80978f164152008c08f02261ffc2018337040a013c3f48edf1e8a0e9c18583891916188c16c82af0021023e08987ff066e08140478f1f1a163c24329833703fa081464087bb1e4e030c78a408f866e08140278f451a32023c0fb80971b29023e19b81fd040a013c0478c8a8227007c19b820503ce18dc161872b07561e2c14e84a3195a044c79944a38c6e1cac1d58799153a0f64398866504c63f8c10b429d803e079c2948663094636da0f3c01f066e081423885b10cc60a7478f8d0b1e1239547698f15086a19440768389190250dc43a9217115e079c79381570bae1f3c17c889f0e6a0f8c1ec830124ad0a762018337040a013c3f48edf1e8a34647318f3d074e0c2c0da82fb0712322c0998789053a220a238c337040a3ccc0278f5888d303dca5d422191060c9c8f240eb863604dca2740e78506100c4f2826106661c2c11080eb01ce1a12233c40913c90ebe46f8768871307f419b41f783ee007a19bc01f066e4d4c0034337976a2f5c1c48337003e001c59e8bc70c6e1cac9c689c507550c0638c8725060214b42a04389803e0b0c003421b8eba086c13a86e113e10da631b872b0a521cc442583aa866f0cdc5b9433b85f6358219bc903003d0cc628084f2803f007c797820518150c666b8830b1af50c0e21c81610f7e4c1c82042319be2320418181b31145076e0b08fa310d507160a2821680930f0421d83150091068604f8523023104fe21e83ae8093105401085fc803f04fc00f8ef703423e6c0ed8f550c6e387460581fd19520cec0da842d0ffe0ff41d3830b03ba3e342eb87310092115c1578db31f020f343d289110fe61c7c296404991ba237c467887721763e04383812b038a0a6c14e401f8342007c02483191b6501260ed8f550c6e40bc69a81db1eaa012400f81a11f363afc0fe8ca9055a3e0485d8875242e0ccc84080e502ae0cc2024c23103b63d5431b902f003e01246d98253077609e20d0c1db1eaa087400fcc0b03b63d5470e8e7d003e3bdc0d081f51a69068631b8337074e0cea00fc01f027f34d40fa8c0a803f387473e81a1027e007c7cd433ba05e3afa19bc97b0ed104fe73e81a11c3a0a0c09f8f70863303f41298369023603fc148923c85631cc42f187a512221c7c13187ee855b0ef439888fa855718dc38f920f075611bc2b3429d917a21dc0e381c5066e0cec2f682ab053a0ab2145c64d0b4908762258731043a12841ed828b09221ac410b428b8f324a8a10ec6910ec2238a0edc451098600ba00fc01f1ee1072e2fb81ec8093108431d947b0091068617d8e1c832b1844145813482273bec1178f84809f00bc003804f0396065410e81db0562026c1e6919904ae136c3d3835f0ff21fc418087850342044a158c4db078e1e9c1af86050e4a0f8c1f5831906020fa47ed82f285330f8c10ac3eb06321b1a0edc4cd09ce21d490b85b103b60a6484082151ae235ec43291b0842b16c410a84e285333b0c1c488651f2106560e5804f005e001c14c8195099e37941d385b11c420c8c0ee8e150aa6383c85d8875242e42042718d4c832b013c0178007032a0ac40fa8cbc856316c4a3983cd0562175c4ae89390d121c641e842b1864611a214cc00703fa310c26b8195800e00bc02781cb05621ffc19185b108ce189c05f938b10ea485c840815705320e940ca847125690a6631380bf271621d490b85b1227606d41fd83230976138c6bd830b053221ac157812b1b56) (ReplayFast.packedGroup 6 0x161c99c8bff0c2e14d42ce857b17ea03b427d884d2072427408593af1f8105261d081ff00da058c3308b4f086a164c5ed87ed17ba021c2c084e311060524239820a829322943d687fd169e10d40da866117020a0c20588450612082c2058419045614fc0a48bcf016a0d6438682b28b27353c38a8aef08ea2f3c5c08b332142138a2c0cbd30a6a185c2c38661016e2d3c0da8641116a021c5ed8bbd09c61ff40b08883110a21342bd88510b3a13ec5e844e3969e21ac5de43a1874211c62388bd88743058c33083a084cf05845e441ff83fe08140ff826709c605641a2854f8d02301a271c1ff04ce0814602426784ce08140ff426783fe099c27144f797ee20dc5fa44e38122069419bc1551225099e04883c10ac107fe0368163066e07fc13384e30a9e13dc2c085930b2a045441e8dae8b2b164c9788595107a38622cac283107a0bec6528261043e51cc6d7459388361e9c38a88b5091a1c142c9883b1c35164e416883b194d16060fe84f78b262cec2c0841b0f4e1c5424684f71711164e5778581907a301a2a7c16300da0cdc0ff826709c6153c41e8f508a9f22d441d8f5289c734247838349939e3c4a133c1ff066e01b40b186610122175c432858109c6099c41e883b123607f450183490a8f0de4287c11506c50d2611d8f7a84cf138c04885d70b022194a57891b036a07f428789c913660d2408a8267139a0b8c25c82fd0f121d1479c88830eee21dc36189d30a9e3f1a1a4c3491399138e04885d70b022194271883d10763d7a287c3c70f5a050c04e852f0056248c2da935489c702442eb858110ca2562227c1cf0b710d2617e87892706258a0ffc33700da164c0ff852902aa0d2441e8f6d0f12220c43b84e3194a4844095844f180d138e0aa81fd180d0d260aa8f2b0cf214a47898789110621dc1a48c7f1f8e04ac5ea844f878e0f5e2f4809d06e3411c3fb92a1035d0d2629480d9010e36241e2809f051a04620ffc593066e01b40b181ff04be0d220ffc1ff1a9e3f1433085a1139a097c4e4837913220a0c2948371106e2f741e385d706c6151c3fc43718f12221c456888901da10d40da8bdb1e7216543ff90070e9e3b5c1eb837105c90a364bb877683ff0a340ff8349907620f47e28d4f086a0d3c1bc8f7b05060bec0768789047a221c3a288ad05be091c29086e505821dba0ffc5a10692170c0ff883703fa2f720ffcd4f17b60f1c0ff43499a9e403c2d089cd0f12485c49f888312fe0de414193410c7210640db84350c8e06d433086690a32063c06c83490ffa102c42285d30612113c1d9914a889f102c6a7844f09c6143c8bb84f486933ce480385d30f6e0d222d0cfc5113e166616092b28b270cdc0b18d4f0b26342441e8d308b27353c48d834f8ba61602146c0d90832063c3979441119a068c14688910ba60d3c29687f4866f01b40b1859310de3ca441e8f9302aa0d7c5778f4f0e0a328c4168e17066e0f1c60245938b3202442c985a112a224ac0cc87450b4a20f42d5c2e31eed16961718f168b43166404885d7078e1e9c3fc4593878e279c2c985968b33133c0aa87cf0b4220f42cc8c108b43133c3e78bd90b330f1c2eb87f68b2f343441e8d3a8b271e9c16842cb859632322c6c7891e2d136e30e861719350c7668682fb19a101b626d806d063a0814715431d82c601b466a864709b610ac41e883b1c7238ec71b85cb0946198c71893471c5e38b4714851b063a38cc114c5c504510c761438dbf094638b471785d703321f3c44f865b0e8a0d5c1e986ef18910c4e06d852902360f3404d84c706264a7408c92870fae05bc11283db0639100e3df807e80db01b410284da875b10c4114c1610af501b626d816300da08a2084c0e501b901b630d87fd078e20f441b8cd71cae396c43085971ca2394c0848403084a10c44a28e3d062a1f44064932713ae1fdc036875510c60eb2201c5350b8a191c0da81e30af6220c442884d10a216342d0410982ae05840848e3c866f1e9c1af88d70e42098c3f8422989b6218426d81630b261c6c72c8e73066e100c2cb8e790452021c725422990d6058444288510b3a122c1144597878e227c16881990eaa01322cac3c70bae1f5c0b7806901363eeca3942d18bae0b4219bc3371cb1164e66b8ce31076339445a8ce089b72e4c26d841107822e8c0ac8ba5106e3fac5d3415982aa056226dc4db172d163627d8e4e8b031f3c44f81990eaa01343f7451788fa27fc8bb86f082c707d40fc851702c62eaa2bacec7106e3b12021c27900864ada2b3cbbb106e2ee22b2c5d30f0d15862e981fe8a2f07d428b455f824646dc41a45178a2e058c0fc8bd904ba356ca048a1116d1155608b907c8aa3282c5f3451783ea145a267c9510c6e133a2a3c4c70ef2075c3bb4533848e131c6bb451da5fe248228bc1630a2e07e40f78b328a2f058c0d9861d0a2e23ac0fc902f06be18dc3828091179e1df4a598bd517ba2f4c38a85350ffe2e0405f8bd10a361c2228bc1f91339143e3fc83c506c513be12382e489c7183c47f43538f5a0d4a0f9c5c51801058e0fa81f302c62e4a0f9c1f503e5135e63285c518c508a629784d683e7058c27184ef107a2ee45d68bb71ab607bc59783ff281210a41148b7d05f60a0c25d8261074a07cc10f8e5c89df138c0b184ef09462eda277c4e302c620f41e88ec489c7))) (q (ReplayFast.packedGroup 6 0x2ccca1b8b808d672e6428d8b9a8d532cd428d8b368d4f008c0b18b4a8d2f3c842e28f288d1f11ec3ac826384c626a2344cf8902663b1a342cf8702663b12189c12b1f0e36e409983e11d8901d604e80db0e5e08c408c877300ea46dc2c381ff06251a0639687788cff027454d454b8a96239a33ec5e90b4519de78985c51e2119be6a081ab813a09240ad81aa83ef24a472d842f1db106f625289a882db178c403865b0a761bd40b4816d037a07da020c5cb008110260488be283cf10c40f342d9880a0b62130c40904c1177631585dc8ccb11c4605433987f60ce20a2c68b0289197e36580068caf26f4003428b8c8e0a2a13bc69104ed15063e485408ca725ac003464f8d0e2412321c06d1c69008e191802281470c8c05141ff864607fa255c42f095505460dd81508bbb17744124565882a1cc440c871f0ac9084e32382128c7f32742e28ca48c4f30942e28c228c4b0274124461b813a092428094731ad1136626c948d0589183e68e851b1a4918163a2823e82cf01b485d8e5081d7059c0754475836a3a3c7268ecb086a1e241858475110517fe185900b10d517f621a87890616479a2fcc50128e517d666184e719d112162c68e56837b06f424245ef9162394a2f6ceff13d636ea2ecc4ed02310c7618e8ce086230c446f690bb1b9d0c4627383111e0a04cc747458189ce397a2adc4e719950e8e22383a289e7307c85d8d06897f269c7654487938e3c0a242c6310c2612fc0fb4141890a1242044c141090e0222020c34100821be448844759bd2479472641a98bc602740d4408f8366023a221c5e3013a11f429184b68837232c627401588863162007c00f002a49d407143258136534a07bc3c3062a094c1928fd32502009c07b885e87db37b42e28dee826b34a42e28d2e821b0f1c20d8805026a04321ebc4910d7629dc3fc42678ab637ba0d5c52f07ad04e678385c51e0904d618a8fd3026a06f409c41138c0217dc2bf40a38046028c02d82670356044c2ca42678efa11c411cc44b0471028e05183230046099c279809108ea525c300805b0b62021c4b585930482173c2c085d9107a2fa45fa8bcb0a3621ac0b0857b1106170c43b83ed0b7117662c084f30122099c191802300b611d42d885cf010e028c2c9824112d6525c3008bdb179e2e045de8bd10e1a058428d86ab0af62ccc2e183ec8b0313cc04882670646008c02d84750b62173c04380a30b26090413a87b70b0220f499c8bff00fe2f2a2e7c73d180d164e5ae883d169d11d613384f30122028c191802300b6165457784750b7a17042c9883b17d62e445e6838516851706604883b17a916f65af883b169d16e65f48b8f09ce2d022dbc51b178116865df8b3109ce2dfa2aac1f31811142e5aa85c516ad13ce13381550646008c02d84730b2912364d9883d0b410d9e78083671de911ce3ae85290eed099e1338471060708041814351887210c45e643038646008c051805b23a9099e20d87a702aa1234283870517ce2e3459f86ab17e509062158431177908ce5a88b2709ce2d1a10ac181027902ce14780f7097e033405941ed8a464ae20e5c641112d035629180d5012a13cc2ac84b081470c8c01180a300b6072c1f388ed0b29072e19180230146016c224877d047211c2051c3230046028c47581f903960f9c2ca41cb83f2028c475847081470c8c011844901fa07e4051809104660f9c2ca841b15de1e9c23a849706be17dc39281ed042a09041e281ca846707e407e81ef01221124238877d08360d7c6ad8251068250244a2849106061aec40792bd06a1028e191802301fa099c11980a30646008c330826707ce05540fc8362846714a407e8fc504661ddc06a875b02320b042aa426783de05540fc80fd0892198416b84cf0c8a09441a089450a16124440792bd15da03f412881ef101e4af41338449207611cc97545b5940620ec4e445a190763e2a2cac7ed17ba20f460a455f939a20f441d8f7a8a7f187430c8b348a4311f429184ac8a171eac28541cb95de25240e5902e8a1712441a0425784ae09f2051c3c50a52027c13e94d901461de21d0c79d074113ee2fc945a88e7148c28584b10222179a119c0fd08923fec0bc81730096069c1154093812608ca120c80f0da209041ac40a38a46027c05181a0883311240dc82890e6e105c3cd80a6874314844fc8598868b17fc81b429185220bda19bcb2916d6139c5b04311881218740e3430387d60c54354418587d6061217ad3d5056746dc07f426780f2157a115c28f12d903ce18882c4804707fc036816301e60acc0ae802280932ffc41b8c00804701240ac8303086a0f04208858704020cb41f180230b8600ec9b087f6804725940b0864100461eb41aa812b045620dc9cc8b428457161c17a8c14804725944359217127e08ac3208669110a21444418161036a008c41b8c010a6a1b0c2ce84fb17ed008e2c38c1517fe008c7eb404992260124489924904ce0c262e28bfc84cf244c181833715de268c21a82670d9615ea181c91502b22d6a159c34501e5012641980488457186c30e8b4082931ddc4b386dd283d03ce0ff858700da058c1d08149085220f441d830316ba30540438181179621ac0b08883110a21dc428822b0f5a0acc5c784731682484409580f316ed0ace0438bcb10d6485c46e8769074a23ba115c1b50c82) (q (ReplayFast.packedGroup 6 0x4b9490b8e6904ca380a114cc3d18a231bc5158c60836f1904334857b1282058443b8e8918de42ec77141ad885605ac28d81ad0cde0f346b58d7925ca364a0d6c41b18be31b45158c3a82d7322432086690af624fc4a08161242e21dc3c48e3f00da312c72194371b8104e66448587035a05ac2e281390cee0fb463e823b1ca105ae320866f079a08a2019c039094600342e58c890cc60a1c2d888b50c8205ac0fa81b7006619a4120866f184233246898cd90da60e9434e40338b0e17143138d1519f2332c675803319b5090628d866f079a32ea0dbc941128e21dc47281b7242217d4099855b1a2906de60b8c19183a306c1d3876882d700e42518587013a08c433783cd1972048e091940880cb21ac90b88dd110e22b4444816108560bec1418769044e0b7c2f990f106d6199c1bf403980ca14a42398075036e20f412083bd088e169c80f87d104ee17dc30187f104ce05ac2cd84f109ea0b044a280390bf209a2133d207104e1ed416086bd12f10906120842b08e61904133888510a202740d482310916073c2638d7f1b4e05842ce42c38a061672120c47303ea02742f482310b46073c2638cc0836f01942398241013a17a40d482310b46122c0e784c71aee361c0b081b710d5093e04d828d01b901d6239852900e90906032847303ea02742f482310b46073c2638cb880df20742c4851280cb2584037818d00de169c0328241085620f400686410cde0e941e68c3504ce485c12788dd1425099e43581e51c9603b4775424f910621dc2738d5084830034032806f0b4e0274118866f09160f34617824f0482360a127c86b1aed0906441888710ee214c24384e70a2603b46e142298cd2360c28d8d84835b24fc4a0921710ee21ac25f406f8b0e01bc0c7c52f013a17a4118803b096e07a48b391b680df0194006806f107a02742f482310b46073c26386410b0e063c2e2863f26ee384c7a4823b1ecd063e6cc8da1028e3592037c065001a02742f482310b46073c263807d185e363c6b48d830b0e0c8c1888875242e21ac13394811d9d01964b0806500de0636297803b03d21a3a037c00d03ea4c14320858700de20f4615936d1a56183c334894110ee42ec06a807d878e19ba037c00d260a190460f8d031a1e341c68281b30b8a14d428d84b90d864df2032c00d03ea01f42d3886101aa01bc60f8d031a1e335c67a8cc50366019203ec1f500fa025e1de866e80fb003403e806d012e20f46158d1d031a334a04bcc1f1a06343c66280bf0e1a0a0c2338fb7012e32d20c6c28305f6098410f947319810356673883d19e501f600b806f907a30ac68e8cd31a02338c019c2fb0f81005e60f8d031a1e341ca408cc4801b080400681fd0efa01bc2108017031e04ac01981fd00460034283878b17b203540c6807d0d5d06362598bb681ab2a8c5ad407d8842063ca5694770a0e1adc3cc82a5100a111c9938701049e4a4406a401780de2a8c01981fd00460034a3b85070d6e1e2c210863b0b0e52b43cc818d176e2d6c03e92d70a4e026406b83cb0256005c25993190d5e0e8c1cf83eb07761f6a03ecaa316b6008c5db827b295a51dc38285070f16161c99381810d5e0e9c1858161096621ac2fd812b110a1edc0b288c910a220bc34180b5020e04441bb83e30c02091c09480d100fa122c2ce8f651e8e1364738418d801a266c0378aa303fa0034283878b0c7619042c38661295a4d2405b8669127e485c271932725ae0f2c09581ad1e410036100806f058600cc3208587001a06340fe822910762e9c5f594ad0aaa051c5fb422980de00cc0fe818d058600345ee8b97179e2f4430c821b0d89063600681fd03de16f2006c06f295a01bc16180330c8207f40068023094e09041d68229031a2ec45d78591175908a632b86b3172a08a45ce418d801a0b0c283878b0c3e12cc095818d06ae1b863ac87768c3f19045df8bc10b222f0a1d6c5870cae19845e880b7177a086c1d644a780de0b0c55181fd0a0e1e2c5aa8b5116a6146c1ab87590c3e129c0d645918b8a051a259c591215a21aa037c06f03fa0804238413b82763ce472c89db1dad04ee3fe88371cb64b3476c406f83fa01bc100859480df12cc0f78201006607f412f806f107a04ec99387450ca7164c290cba517ea08fc5c7413b907a008c2c98bcb174a2ee45158b8e80df12cc01981fd004607bc29480d9040201bc329901f15021c142c98bd1172e2f6c5d58bd30f12220440b406f8a52036433d847d0bbe4ae4290806f027625ca329c033040212cc0f781fd0b26097c5de8bdb0ffa06d4011843110d6220c304cb9717564b345c044f98f9a3f8a0a3c619028d12ce100803303fa07bc2c984b3107a2e945f4803b0e8a0b8c5fa44b383fa07bc10085930ca600cc5cb8bdb179e1ff45e881b50c8203b425c84b3177a4c9c3e882770e8a1d5449e89a91212497c5e944b381da22bc4438853138624f210dc51b179d06de956859c80671b84304821d043651dc28386b70842112c40381b715de1ab423b879909f212cc96b92a5264e505c0b281070065086e210821a8c13080437281fd08e107b60f6847d0bbe12f426886088dcb2584370c2010dc207f42ca46e193ee08040fe877c8da3133c74b403d8a4600f22fec1b5165a2cdc59585fd1661168643585a08d97028c5db8bc9167e4b945fe46bf97a6) (ReplayFast.packedGroup 6 0x7cc1db843b019e031c102800d009e24542b3805703c60aa43bc847b0eee1e2c87784590dba1b3c3fb80490b861e5a0f1c033040a031c4af40e7886a1ff40d981e304424e6202bc1b3016e015c41b8ba513d2039c5c74057836630545c88057174d07ce0638033040a257c087c3c90ef21ddc02186dd021d045e05b804f12ca2454435888310ee16e427388371721033e0fc8032818f033c30e811704be00cc3308587033e096402f81f9040a07cc0c680c683e719045a281c3242e24fc33486b316d6051c5b641ad975e146c5d6411792c2033c30e85870066067c3278205001a19040d683c9200a07e408787790a3214a408b827d035249a4334800b0b8643e20d6c52f019e161c019819f0c9e081400681f9035a06cc5a281c3110621dc4bf81f308622d8c5b08b7713c22d92114c2c10ef107ce30e8bcb175210347e38335217604ac05a85171785070e4358bc10f122e520d6c1a9035a070c0f9886b0437220c43b833683e716dc5df41c38c3a19042c386690b8626ac459847b25cd06b65a38b5116a603bc5ae41a9927e250490b88770b4208ca067c033040a00344b080cf00be2ca2067c5870066067c102800d03f2033a0cfc20503f20092067cb410ffa033a087d0050086474c122800b24d1033e59785fd164d02de5f5883717d1015624088b2809f2d0441b8b428067043c01987a7009e028a019c0b71076043c019800d00aa4e3449889110e0a033c5f58b430d9a2e42067c52f00aa043c31989110f4a1c942f188210e3202746a086df033e085a02ac0b71076043c019800d00aa14bc5a186810ff618740f9864117d630045dd8b91286e21dc4a08a090cd10156297810f0ff600cc0878681001a02dc41d80cf0c3a027483b846f235651cc02a85c51b510156a398d9b1aa636a402a8d74819f14bc64f8617035a0f3461b40b7819e003408780b7271a2ccc5e789311702182c48840b7819e043c019800d0a5e1a0405b818b8e561de205bc5870cc202dc49a8641179e2ccc5ee8bab17a6288c35f81b30ffe14d40d440cf821e062c31980330b0e1e942f180cf104214bc04e8d410dbe1f940cfc53d033e15fa0c5c10f0ff6062a0d4c87510f221dc43e8919128217ac334418b801a24d4087852f013a1a0483b846f2356062c1888879123206a42e2853510ba186a0d4d4731b0d062ea398c2e80ab14d40998055286d030e3ff80c282470c3c4ab410f8066165408783c70fce1984019810f0a1e00cc246810f078e048c41e883b001a16d430e837903163d7c29481ac831700cc08783c7001a16d40c584e6821f00cc091883d10763b240d4810f03ea246c297809d007626ac823847b0db60fbc4d487b70f9617ec78041a9824620ec019883d1d9200342da861d091a24cc2e28535026621e448c856308de1892091c1a9078e1f9c01981a9078e048c294800d0b6a187424681ad8a6a171404e85e91a82411c3fb90770f16122c3db846f0a3a167a0d4c123006606b40d4848c835b00cc4ab800d0b6a07d448d85c50a6a4b94121878b0f223b5c1de8d40824700cc00685b50cc2256409183c710c212340c584e70a8d062e43b894110f22464019800d0b6a187432085c50a6a19a428c809d1a820e2c83b4123806600342da866112ae048c246852f013a00ec823847b0db6134482a8362824718740d986410b8a14d485d8133048621d443c88770f2224644a08f390ac619a43ff91dc821f00cc330852f013a41dc280947306c500fe4358161036a0fec36b83a7061612aa019c033007e00348eb403f8066003401f810f024504e643b83ae821f190445a85b1050e128c2e586630d4e04e40878b4d263a2d1c5a88b49084e1a72087c8b50b96053c33184a3050e16c42c3940904ba1edc392810f02ae22dc40780e3031606b45e0418b83162e645ce836f16f506b65df8b7f178602fc06181331ff9062e3e288db05f6231c8b78b8682731a9c1fd853f0c822cb459c86a9166e2cc459a8b270b8a0e9c185940906821edc3a2818b0cd1048e01981ad007e0034019883d0272008c0918b410c3a035448f86410b0e2fa42c98ba528120d0412e8d5b0f6e1d145fa8bcb0a360e9c185818b0cd2170c29781c2831710a449f8947120e2314472893d196e0b4c22b4123806604e401180d5007e20f400686410b0e4ce45a081ad25f62fa45ff90bb06522fd201fc033001a2ccc01f880d104619042c388b50b620a1c25185cb107e2f3c0a78bd1133227045a78bd30d4e2e04091825d0266030c3518801100641e483686c9111900fe0198587027200fc0c585c30b2614bca04825d038712043ca418b8066062c0d6c3d10b25062e0068033166604e4011803f0c3a06cc3208b970b262f6c6ad87fd17a22ef410d842f0cd225040c6860882730f9c2c9403f8066003401f8b3281ab058c06a403f8b0e198405b8bdb17a61a9c01cc535038500ce01c800d116a16c414384a30b96198c0198139007e199c2e281ad031639a47718ea91456380a0c5c5c5031601b46ea823b1d3d062e0db8de31b8e37ec0b085fb01da12e42c7818a836f06dc76e823b1c8506de43586d711060bec43b8580835b17142c384d718e230fc5158c52807f10ac64481ad036e08a401f806d1d3a374c17d88130cdd00fe1208edb1bc239047719437105a14d40998879099600fa120c86b074e))))) (q (q (q (ReplayFast.packedGroup 6 0xcc5d18065006211040208033001a030c924802117922ca402b8b448187161c0208065030200c4019800d16ea017c8c28bc906160fe43208b3f171a30445ad829b02c2039c96c406583f200c2020c205006300c40328033001a030c59f877d0082356c99387451746051c1528b5b04aa2e3411e8bf2828f2d6c5f982e317cd010602088f323aa058c13884e517462f2412a8b8d0a0a2f9a020c041027f1b2c5ad40418c3a19040b1940906821f345fe85c52176010443b878b128219a494483ab0c6e197a061c03100662f62018c0650066030c41d80311d0a051c09f416b8a6a1714972816127620dfc3d383c70f6e248a0a3c00d107600cc65888eb11e624449d88a050e0a0bec4168f5d055a3bfc36b81f513cd04fe0188033018620ec7bc800d19623a143208f890b8a07d44f38789028e220c7ae8877099e42ec9d841359d4a3a341c28dda806319f40184131847e376a084cf65047e3842020c5c50f2d005662c8c9518520b8c64682a5002a08f4622403181860194019800d0c82042431988eb056223cc3d2891107aa178c020803107b209ec944926d105e18043db857f20aa04ac096921110ea485c65f886b03ca1a84774412d8ae230a42fd8c688213030c0328033001a19042c384db03ea0424098812d092a0a9406281351d4a3abc2c88eb4826b190409a85c525ca3ba40a38ee0826b3bbc7b28f470dae0e9c18580ed05c60b540f340c59a5204d468d8cf113e60312098cce11c9201b49728e70825b09ec26d812d02aa04c409f8ee904823aba09fc7891106221443b8851027e3a346ed8eb502c20bec11e85c5058615ea09fd0bb1dde28ac708413187fe09ec67f8d29063a33c41d39162825b09ec3208587022e04b40988eaf1c120b3479f41318c821e244428851026217140a3816b1dc237fc0b082fb058608f2098ce1104763d1a096c12d04823ba2096c789110621dc85d81b71c21045e26d81351a3627cc485894a821319042b88c59192a326c61485c5028e32341528155002a1b5c63440cf9e6e1ffc30e81b30c82161c79086970a6a42ec1098797026621d443c887702ae1e2c43e89191282158c3348519098a283431b87310556125c1df83db2711030e01981091e6e033c76a8e57001a320c0328f1703ea343417e8789141a220c15680c30da104260198e57001a320c03286410b0e07d468680c70b19033e019800d190606cc72b80650c82161c21781f51a1a21ac0b08883110a21440638f370ffe1efc1ba8f2111d623cc74b92cd1be5031e90b893f110621dc30e80c713363c2c33484e70d2e23cc6f940c78562055479090bb1d2d030e43b90bb1e4101be16e838080cb00cc23880330cc2253c03282d7264e165c3a2806f1d063ddc171892b0186171406740c3818e00cc00680490cc2019416b859700de3ddc7418789110621dc908812b242e24fc30e86410cd2030c33540c7822e01be0198661129e0194993874505ae165c1de883d1cae3c5c3c482e31106221490b892b10a224fc03785c5018d01be019800d009221dc7e3812b0c3a1904334810502ae19fa032c033001a012433081f50b2e013c435888310ee01942e1806f242204ac04e866b079a06bc44e827c80df045c032803303ea165c027886b110e214c445800d009206cc2c3883d1cae1a5c221892b1e2e1904076806e80cb00cc0fa8597009e21ac441887700ca0034024861d0cc2042408b921126a23a0c09580b50cd60c4c1e683e10bc63b1401f83a72229045e0198f34821300cc0fa8597009e058400680490c3a10c42bd886b110a2144441810580660034024883d0ffa18740d986411e2e266c0638535020a1672032c03300ca198433e894e80cb00cc05b800d03ea165c024804f10d6220c43b84e71256045c00680330cc207d42cb80490c3a013c435888310ee1f4c05a8161086202dc0d9857b0a3204b479a8e8300ca0424335412d806620f400681f5009e165c43588830ffa10c402481b3132202dc72b8283108a0c2c74b83c702c218742bd851910ee071c09587d3016a161c04e867f278e046208bc5c5018e033e2218f86818f20f42218f208187146404d83cd0bd20dc205cc51b123a20f47bb40b79be620f4711404f8d363bf2024cc83107a32ba019c033040a0c0c02489ad001a00cc02493531346493c92481f9040a190402780b7027e0e9406380cf01862ec40d685c50171030e08b8bcd16fe2efc5e180c31781045e97281dd1801033e2c38b510a162d4c28d80b8818f2d0c5938b3103ba2cba05bc52f016d02e632081a90cd102de0068033040a01240fc924f009e49240878b29016e01b43538ba917762ec421781610f7e1bb205bcb4516ce015e9728b6e809f4d4c20a85b1230a2d1410d81c2809300cc102800d018e015c41981f904be4c1405b804f0ace259448a840502c24b944358049110621dc0e480b5019e14bc05c40cf840a07e448a883312ca10c404284f70642146c4c540b9816e159c2028965122a21ac4418877039202e48f68131110a23244bf8161086206cc3bc87770e0a1d140808c15174e04b440a40578a5e00cc02b80c7040a033c66383b707ba216c4af40cf80660814063856700ae07e448a800d009e045c4b2835110d60584972830b110a0124464895f079244bc3bc877707b61c9c02183e9048e0c1486940578066) (ReplayFast.packedGroup 6 0x3b43c482e3110e3a9c456807507223772020c1990eaa0d2c97d874507061f3c32d85d700da191c74c8c5d1d2201643c48e8f110614a443b8335016a35a41e6824e80633a4c41e8eba802f00340ff81f503fa005c14384a30b96198c64480230062238443381cb00ca02dc061887510f6485c46a80b91cc237247358e451cda010405f822f0aae239a05cc7890171030e85d88d11c1a02fc7a140b99e7638144398ee4816f31546208c9118e60bec461406590ce33ec68b8cdd199a21cc612403183fe342463f85ef27060c42011c89f05f20f8c1ec854106024a0c4aa401783fa07d400b883d0046196c3e7838303321d143aa834b006201d403280b71c96316c739830b074e0b6410f94731ac902de05b80b91c163bac01a8f6681731e244418877217608fc70940b7988e08fc64b40659a0234ac6698ce3185600d61d38139217500c641e92fb0bae00d432380650062316c7338e730a360f4c12640658bae325c77589d51ecd00d66808d2b13aa30aa018c78905c6220c647916f1e91008e00b883d03ea00346988e7900463d4403a8e191eda0bec3c4823d242e1d1446e93270ed20e9c77a4023907a00344e78f6c802f07f448f81f5001a008c1c1819905f21d143aa84250696005c03a8031006a321472c8f1912b63c8a01ac1b50ffa00cc6268e3d1ca2059c6e1830b02661e4443a887910fe233c45f8987067a0a7c40b4033836a00cc63d8ecd1bd63c44185828310da42ea019c1b501da1e24441888710ee22b4019828323ca0b941858532806730e485d8dec8063247c66b8d0f198a33d460f84f30ffa00d200bc00d03ea07f401181990eaa0d2c17c842507ca0f643a289bf07061f3c32d85d7126e07fc00b80310066016463c8e4d12b63c12019c0331e31016628d82e307a6313443a8166806706643aa834b05f20f941ec83830f9e175c63d8ecd1e22260c1d287f68063343c67a8d07183e260c1d2866e802f005c0198031189a394472c94811b8500ce7868f030ffa11d2018c1b505c631ec78c806b1bd5008e6848f2b18fe394c0da84350ffa008c78380751bde17bc441887723ca42ec1858f1d0b4e3b42011c3491ca500360118059087a0cb41028033176e0034019805903f2081401880652492244a032cb3f00ca493c489406597fa2d6c9728bc880b300cc018877d006200cc4a8802300b2019408688eb001a00cc018804712a207d44f380b7107610ac7c4816b1dfd02de2c38f370d2e3c8476a8439080501969d88e9680b301642218033006201644a888f312221c14502800d008e019441d8f5d00e71aac7bc4065806600c402c895111e624443828a05001a011c78586ab1e2d016600680330062011c4a880230c8207d44f38059107610ac7c4821302d642ec0ab8eff10ea485c0f280e5057e36ea02cc9511e6e3c8421c92e51daa0ef40674047996220ec6414031804600c42258033008e08141968bb6808f00c4011803300b201cc0fa8065008e021403f8cf1043a11dc09a408588960b246a3894506c21b04142407381462eda032c0590062008c2258033001a19042c381f500ca087423b8211022e04d4817835f0f4e25141e385f707ae5242032c031004600cc02b85c50a6a019403993270fa20ef43af807f093e1fc203fc30d1d2d019601181f50066165c02c861d0d5a00c4225886b0862058444188850af60dfc42887b7020a4a94762875f128a0f1c2f48a41042d01660188023089600cc0068c690092320c81788eb0daa17dc64d85710b8e2cfc2e284270f6e07d403f8c28808318741c44031804600cc0068031008202dc0fc80592492493c09f405983f21ab41918587010a0edc993901f0fa220cc07d8cc706b618042fb83db00b21d0c05c8065091e434c0a0858280cb01946d240b997ce2fcc60880ef171902165ad8bc9080a18740d9830b25ca21ac6088bfd110621dc0e480b503da21ac44288c9110621dc4458bf302c210c43208be70cbe154440e857b010a162c91440b7808200c430e80230066003432080b7043a11dc5f3865f171a15445f986ab10ee1c144a08911061219a205bc041006611c2039ced5107a3bf2020c205004607d4018861d064600cc3208587008208741088477016e031403985c521764b9443b8ee90a923b8205bc477042208743d289110bc61c1405b87ef0f6e02e46f38ee90d563b8205cc6410b0e21ac2fd80c6816f334469186ab1a3501ce30e86410b0e3bbc0628e11070a3d1a020c023006600c4020804f0fa20ef4023805700cb1714873879680af3c8441e8f86808307d401985970062187419192e510d6220c43b91ed0082015c221892a80af21ac44288c9110e214c441887711160584218830b0c3a06cc01180330c8202e4273857b016e015c41e85fb1eee1edc2c784b9068e4a9202bcf171e6a12e440e858b0b120e0428882470e8a1752020cf21107a1a12018c3230066003459f8023006600340fa820518523254320804919060874108812d0856323416585710f6e186425c886b02c24a94443857b0e8a214ca3440238082008c0198bb70062015c927803100ae4924006803300822cfc0188bc917fa07e403940578066015c020891280af00cc018804100ae20cc99387451ab62d6c5d18b8d17e60a0c21a878901da221c3dc88ad09dd015e02b8041004600cc5db40578082)) (q (ReplayFast.packedGroup 6 0xc40ab8015006a084c7a38e7105c63d9201ac3d519fe27546944033802e00d401180331d2e2bbc64181b3003e1b443be841d140a3c2c2be804e806b00cc00f8017001a52840ff8e96806700d400b877d002e00d4011804903fa320c00f81f513ce015c01980598e621e9448883d50e0e02241ed83d907ba04dc4f685410d8d00ce00b803503ea279c79b84391e2e2b7c011804903fa320c02b857d0c3a007c7908033026642ec0ab887510f221dc90b8989120e24644a081e501d20164334852300ca1ac4155805d0e8a17c429b882b0ae61442032c7310a5a3efc24984a1042e0f6c2a0405d861642ec43c891910ea262409986b105561d142a684611055016602e90bb10ea26240ab87ff0afa18740d982a5140a1cc427f850910fa20ac29b85390f6e3efc24984a107b60f642a08225042e3b54379830b0f7a0db411182d880af06cc1528a051e6e395c242888310ee276c85d8ed5055a3c82024c035002e008c02b88f31e42107c0fe8c8303663c2c30c80f10afa016485d887510f621dc43f88d5128219a42be86191e6e3c5c02487ff016a48d448b4059806a005c78581f513ce3cdc72b82fd1e2d015e00b803503fa320c7858023140a07d44f394af036a013e2738877128221ec46a887f017e186407886691e2e012435587131e41012679b8f170ffe01d201ac323003e008ca508199070605fc32d87cf05f20f641ea80350122128436d8041126a2ccc51191ed10ea485c5a7815f172d010606c846a806b007c01185d70062055c17c83d907aa10940bf801703fa320c019cd0d04263c82018c2f907c615041ec87cf0332064439a87a3092d007e0118017001a21bc00f8eb903fe2bbc1af81550472328c3828f4f13f6385a00fc00d002e21bc0118031003e3d3c60282a51c2e3dac10e8e7703fa0ac46518f7f217621d443b921711be1e243b48d2f074e356c779401f980a07f4651801f1cee11dc0fa82111ed6385c08e8ef30d560c2c1d387050976244415182d91efd007e0fe8ca3064600cc70b801f11e634bc7b5895b1efd00ce0fa8d2f04763daa018c00d002e3ca2011c017001a19844a78023294200c40ff807e8063005c23880330cc2005c4a7800d004600c41c1804f02da07f402b8049045e1e2c16883cd0cd500ce3308017129e003401194a1006220f474186450b2e06643a285ab125500c600b84710062005c330894f001a008ca508e570c8a165c0b68f2103fa012485d8875242e1632018c0170cc2253c00680232942395c322859703321d142d2892a80471ba441e8f92802f00c40118369008200cc00b803100460da44768035107600342e08ebd1ea6386c0fe835f194e1c1429540338062008c1b48033008302e404840338646005c018802311da00d441d800d0b8236c4a39809b0a020922011c0170b2a003400b8023006a20f441d80310bae00cc7648fc5008100ce00b800d0046175c0198035107620f40068031002e008c2af8f5f03fa16d402c848d00ca0de429789ab13ea11ec0de40658bae1984355932b0e0a0f34a3987710eae257202cc035002e07f42da8031001a008c3dd855f107a20ec7af8367074e0c2c2eb805913620de2020c3c71286183201ac031001a01941b480350062019402080b98bae14bc1fa4041808202de263809b01034f5411840758a960d92032c0170b2a005c00689930bae0194019c52900660f34a39847b12b9019600b800d1326175c01983cd03561fe202cd0ab0f1626ac25287ee806b02445ea4033802e0162018c033002e00c4048852903161652019c0310f7600cc263809b039e08c2019c033002e26b402c4033806620ec00b80310f76175c00681ff00ea35d400b8033107600c43dd800d03fe175c03a8d67002e00c42eb87bb006600340ff80751076354c00b8033107600c43dd800d03fe175c03a81fd00b2154c6c08c37006a36a202cc66106c500ce02c89ad00621eec2eb800d03fe01d46b4800d03fe005c01887bb00b207f40328a9d03ea0fe42eb80750aa607dc6ab80171b2232e46c287ff0e9e00ca032c017001a07fc0fa806500da3a6c6738e8f05fa3a42032c00d03fe00c42eb87bb00ea355c00681ff0062175c3dd80751a86360c00b80310f7601640fe855303ee019203ac4c7079a51cc3fb87f9261e002ca5440659aee0a0c6c88d87185e1ffc0404059802e01640fa891b0abe097c00b8959139e26d202cc01700621eec4da800d03fe048c0fb837903fa16d40fa81b3123604ec44187890abd00c600680310a52005c0c58022808300346c44031801a005c01185c1006220ec73d8f5303fa329c0208e1b11e6063a020c2fb050609842328db08063005c0068f2d1ca63c1c01888c11a1100c6006801703ea1702011c6790bc1005e4b0800d03fe005c01882870946198c0118bd50dee10245f78bc517122e7c02083a71765010617d87690976237459d921715461e245ab4031802e00340ff804101aa00c4048819904be1d145d5883d0a41010600b8041012205fc1c1819905f214a412f87450eaa10941a58059107a194a02ccb4f036a2f445c08bdb0ffa2e5c3c4888312fe47941858ecf219e205a020c017001a173a00bc00d03fe005c036816303fa010414384a30046375c7508eab18ca08ec6764041801a07fc00b81fd00da0354018843503321d14020883d1d62) (q (ReplayFast.packedGroup 6 0xd429a818d1e3d0056004801b19023a540088f2703ea342c72a8f331e621ff42028f2f007e017476987bf086a005c00a810080bb0ef412f866e807f002400d8f3303ea342c72a843500223cc474a8c81080a06cc7938df1050600fc769830b02c21efc4ed80410866231c037403f8012006c7978c8103ea002474a80111a16395421a83bd1be23cc4314840503663c543c4806b11063c244bf852907bd006e00482070022017400d8ec11f1e32ac7cc81f51a6e01b401f8f7280db002421580111d82012477c830b02c221ac44288c906ee091c2638db4807f00242d394751f06256c73f401b8012017410381f5003632a47c68d3500123afc01f806d1ded00fe004864d08561ff40b086fd007e17ec9cc8f811cfa1edc09585e308964a942e3848f022501b603685e30b4501b60048ebf1f0201963c8853500c9006e004820703ea49ac3fe805d00da319c0048cef1d6e3ab403985e30b4e3a2c435888310ee06340048dd909ce3a8c239864300360fc2039c0091d5a3adc75980731bb2097c0c74073801214d432680731d1621ac444888b06ca3a8c239864301da089a039d475264e1814321406d8012017410381f524d61ff40368ca1184e01cc64c85a718ea002401f85fb121a315a039c0090c421ff46498073191612e4140897d135e205a039c009085610043fe84730a52097c62b8c4301da0bec141804118ea0ef43e8844704ee092c11481c1058901b600481f5040e017403985a70bc649ac3fe806d1de201fc7a68075031a385203ac0090e1a02fc7db80751b5501fe004847304be39d417f8e1480db07d4103805d00e6169c2f1806d00fe063400484010ffa0204185803f0dae17ec14d87b704ea372a040c0091bca1c3405f8fb700ea35ea03fc0090bc601fc0c68cce80ff002438680bf1f6e32f403ac78b008d01b600485a70bc649ac20087fd00ea01b476f830b007e1b5c14d8e6309fa37f2036c00908021ff4239825f003601b4185803f0dae0a6c6e5406d801201b200dc009074a006c95a40758012346467e847304be337c17f8cce80e70024103807300ea3df4693808100fe3bb2040c00908021ff4185803f0dae0a6c73784fd1c1d01fe261809680eb00249358009290201fc6968f691c2a13f403a407f80121e44099853500fe020414592e521763b9c43f881c810300246908cfd0c92215c40e407f8f220192039c009040e01cc6968f691e9a3df42398075a1761a3473a407380121ff40398d271ec63d14239825f1cde383c01f823f160e3bb2039c00902661e4429a80731a3212cc1218edf0b86168a039c79108e614a412f806500e6026c1e694730ef20a3410680dc80e7002495a86fd19fa01b67238ee707e23792032c5a30b86090a02ec009040e004402e8f990012004405b8db480bb00249948009013620e47cd8081098d0166004901280af22ec65b404f8012362a024c00922d5011e1e687f8808306d420387fd0616402c4574035801219340b080231e2900ce0048f74806349748234023836a03ca010c25b0faa0e7a00fc3bb075100361d3800c80371fe43fb90ef1cba37349fa90e5035d005616d8014802f06d42ff4015861610c40ed400d87f6416a004c0150012081400680910792159400a8205003e006c4894009803e003400d80150012005c0488021014615942ba4021802a002400f83c11ae5002600680150012005c0488565002a002420a8cc7001a005c0488637092e1e2c1009249003e0e946198bc9061642ac5fe4009803e006c004401f802a00341028091003e0f242b0401f802a0034102809100364d4c4af400d801a007c00b8c04803f006c00a800d040a007c9a981f92492493c699815916ae2fe46048be317660d441008b3b217621d4297803b1356262434087450e0a2e2441586ab0179007e00a8205003600342a7401b8036005c00a81a5001a301200dc017002a006c22081a5001a14a4239832d033e097c0878b70803700540d2800d002e301400b8015088206940068be3003600845b8401b802a0694220832d033e00345e28bb317de080459d8c0703f22d5c00d8b9f09fa03bc5c4401b88621ff4185840503662fbc035878905c62e2444188850e8a134c42288c900360e943db87c2802f081400ac0170046007c019883b002a00c49d88aef099e0d7c051841d008e3d743828073140900c600b80150efa008c0188015006620ec00f801703fa07d402389e71ef200d47c4870700b204ac742868d242100d621586370426055c03286910e3e12841d583db07b21e2c112822f1dfd00c60198017002a1df441d802300621e9482a8dba806300cc41d8017002a008c7ae877d03ea279c7bc81fd008e00c47428f89217621e445f83230d1236ec82a88fd0bd900c641d87890476220c502887711e642ec7c440158066007c0118017001a52840cc817f03fe1d1400a806d19e23abc1718ea5054a04c200ac023003e0be41ec83d503321d140bf8383294200cc00b8031054a18dc24b878b006a00545ad8041217608bc43a86951dd101060848e70802b00d400b80230066007c0bf803103320be41ec84a10db61d1400694a103fe1f3c32d83830082005201ac023003e00c40cc82f907b2128436d87cf0bae24b47df40318046007c17c83d907aa00cc00b94a102fe09ec0cc87450f9e0e0c04881fd0bae) (ReplayFast.packedGroup 6 0xbac08382e70eee0fdc21181a303c21ae439c93090df624ba064c1fb00e30e1c05e84b5022a00b42d785b3096e01dc0619269014e01c423f93a103c203240b9839b08f208aa064c387022a01dc9c8926924ce4994064863902ca076422d81a1250e0352064c0c9034104560dc933708a5039e26086ff052101c601680bd096a16cc25b80c3070e01dc93480a700e207bc933817d00220804073811903a624bc40d84e101a9039e94382eb05ce0fdc0ea892f02a21bec06a4071817a12d4061838700ee49a4073811901fa01c4064c2e70191039e008802d017a12d42d785b3096e030c1c3807724d200dc073826d02e603f41cd80d3010a52ec05687570c2618f424087410ef1039e1c3807724ce05f400e80e30512032206ac773129d0326105845b26660fda061c0bd20be00b205ec02d070e09cc33993c5017a1c4432a89f9010902f60cb838700ee049c0be802d0a7609cc9e286870ce60d0c4a68675073602cc24440a7832600b41c3817f0cb601dc0be81272942113a016d3d5005a12d2033c777010900b61c38077032e09cc0168fa50ce6060481981bb024e029c0fd84ad00220214033877307e6223c0f581e0817314bc26a40b7a17648dc40b40578802102c09a4031802202dc09d80850092044c02b83c30136234c12b852f0cde1584018405783fa062c0f281f501220ffc0f981cb084e044c04d83c300ae039405c813905060bec0c4887509ce079c294828c81730f0c3bd4057839607cc08981b301ba1e24076888900ae045409c405785f6410c1134049802202dc05c813b0352072c0af818b0092175c089804786160f342639473008e091c10f87f70f161edc02b83388173004405b818b0276161c12c40b78022081409d40a38e8a1dda042c141010a0f3407340858192028c102816d084e055c0b180c304aa07b40fe81f50172063c04280b7294206ac0b0844b128a039c04d886309224a943db8fd70b8621a4445853503660354328813127aa207405e8523096904c604d827c818708140b681fd0172066c0fa80e7031e055c0b1823d04ce032405180c3036607b420087fd1f8e0cd409580b507c204c414180d5047203b4107423d840a05b40f6819b03ea063c20080c90146109c22b826511b9066e0fa80e704aa0904225823d040a063c0ab81630192028c0b684270136095c43189452942124425781ab254a0bcc0b088690f6e066a120c20502ae058c0b680c301ce0bec08a8130847b081422a816c82af08140ab824083bf10043fe82fb1091055e0b680c901460e9c185832303da10043fe8255036606fc00d81f5031e08f405b86f502ae528406181df095608e212ac20504c109060fe80b8819300440648269129d03261348383019209040b6801b0281032612a8315002209a40b6894f1ab64c9c80f8807088e03243e880d5031e1d1436e860724462514098823f0186243c2484269840a0502133c87504cb485c11c42618022253a12cc1fd003509561dd80e6849f0824102812d076a094c21e845d07ba216200bc01720a502fe12780bf086e0222127c42d085201ca126c7ff0ffa01d202cc0590269041608281e4849707d40c64249802207d409d42438caa17443874213842602fc21a8190817b001c10380bc848307f40a041ed802207b2006c3a706160b6431182af0d4a003211ec4510dfa1a6a11dc011027104360868207165508b619f86b4821f019430940cb8a4a1de2030c3a51fd6104410484d3000e14a40968473021d00fe0fb80ed042100d601f822d006a0184065861106e508e6061878901a904160848839020908ce370859884631f1c3ce87f084531a2c114416382c6081c5db400980120c62117c009067500460048010844b00244b8422380124b6a110c00924d50876004913a843700249174213801223e2108c00916b107fe0048b8a83ef00245d041f3801239fa0f6c0091f31079e0048f5683cb002465541e38012391a0eec00918e9076e0048ed28397002477c41c380122fea0e0c0091e3d06f60048d2c836f002465041ad80123c9a0d5c0091f1906a60048f8e833f00246134195801233f20c8c0091a15063e0048d34831b00245eb418b80123cc20b6c0091e5d05ae0048bb482cf002474a416380123afa0afc0091d8105660048c0282ab00245e341478012303a0a0c009181504fe0048b3c8277002460641398012387a09ac0091be104c60048e1c825b00245b941238012358208ec0091a99045e0048cbc822700246da410d8012310a084c009190104160048cac81f7002464540f38012319a078c009193103be0048db681d3002461840e7801236ca06ec0091ee503560048f70819f002464940c780123672062c00918ad030e0048e7c817f002472a40bd80123d5205cc009195102de0048f808147002477b409780122fc2048c0091a6d02260048f328103002469c407f80123d6203ac0091f3901ce0048e8080df0024710406d80123cc41038bda80d70fa425782f680cb20244058216800f0024003405d8012147c1038006807f08b420b922d032a489201ac3c322bd005e15082a3054e46b200ac009003607d468580111e621ff474a8c81080a3c9c72a8435002a00d46f88283007e005c769403f80123cbc00480111e62169c0328f1e806b002472a8f271a1619f47698f2f00120044798825f1e12)))) (q (q (ReplayFast.packedGroup 6 0x4a2c192402789121264229849d0232073c24d807b27aa14ec197802b004e034405680a904164c24309402b82ea04f200cc00100a2114c24c80130dc6127408c800f039e01ec06c80db034e13b427585010096478437580190a86497200cc6e300f64e8400c8036803b000402884530932004c36086e3093a046400781cf0936001403d8217003a00ac06c80db019a069c2758501052a151430986eb003200dc276804a806f1574974806324b900ae13780510d82122401b8501237e477c9fa83950056534c03540378d820144244853d00020ad41c782b9043214340ad802a803b1264009849d0232137c2b7400f80260144229849909360014137849d00f6094c01b807700ce1be417482ed0d820144244802d0232007410682bd03fa0c940a187410cda003a033c6c100a2000424c8013006e01dc244800504a609bc24e807b005a046410682bd0532025403381fd042a0342033c49908a6127408c802d0912094c24d807b001e038ca69813d0156019ca1d80190415025624c8119005a126c229807b09c2025407180ab08d250ec1ec80a9263e15a41aa40a98b660064a69820a812b03440e9813d0b6624ba03bc49d0bb1007608c806b00a21b04244801d005501ae02886c100020cfc0e6824502960ae444a4037806e12641038779010900de0098499093a046400380770d820144229801300d60bb417486e300f611f41168095006e180400c8129010a0c7c097403789be13ac01b409580f6069a03bc0010d820144229800504a601ac2ae8077012a4e842d788d8812b004c24c849d023101de360805108a60014009825300d60bb41748499093a01ec00ec001005a0464933817d07ee007415c81d080d7126424d877300d60212025c4df0095019e01381a702fa02b4244931f0055004e24c801305de019c3b980850d82014424d849900d74c2403540678dc64f9403391ab00260b9c175800100a2114c36086e3015227b403b824505761c8a03bc317067e5222009c0af00ce46ac04a801300ee0014000805108a646ac26e85ad04de0302057c6e327c9025636080672356004c03b849909361b8c9f281cf0dc6041c27d8a8109ea16ec25e87dc80ef073c24c849b0dc618b427493e50e6a1f8c03b87790ecd01de3b980848027073c371801302ea4f92009c05108a6019c0e7807700260e349fa91ab0002126424d800504de1b8c03d8027015e143404a8501069a1fd2054c5af0b66078204ac0a901c20adc209826b0c5a03e4945820a8027014436080010242004c057850d067e504c1224067812a014423e806713da04dc00340678dc601ec000805108a602cc04a856b24ba15e424c849b000a09bc36081cf1132085c058810303f61974a62806681631b8c03d925d016216b43fa409588fa126c002826f093a02540d78006812b001413780510dc601ec05e8095039e27b40b4925c817b11f400340b380020144229847d000a09bc371807b0c5618d42bb80b313da0bac173802d24ba00ac0b4812504160fdc20984110a0100ae01580068167001413786e308fa15dc0e78007012b00ac0b793e480ef0bac1c981ce80d719c400cc6e300f60062025c773010a497432a892e806f265c92e402d80ee03f42248ffb02e605e40fd832f010a14bc2e980950222034c01b84b520be012c1a292a1051e0bc401687f504fe01aca5440958a5e02e408c8095068901de0fd80850a5e01da035c7ab0f3a01aa03bc0fd00ee09440fa81f903f6028600880a0814b004408240a1827602360c68839028d01e6050804e80ef01dc0fd808500f203f4224808d08d20a3c3ab875b05e20e1c1cb86ce811b01dc0b880790992023424185df096d01de0fa88b700f207ac0fd8085002203f422480a500ee4f540c18127016640ec9c8903305124a3c3b9847d111d02ce0fd808501fa11240dc8a01013e12d4258856d08fa1204073810e814f010c3bc40a583f602142248765051207d440788b700f207bc07e80a5013e02e433d80e2814b07ec224876507e60f740fa80fd030a01e40fc8011014e0f3c0528121023e405c20740a783f6021407f875b0eae1344875407983ea07ec042844900f2203c053811101661d94144812d04fa14541e292b7135502ce9ea80bd096101e60bb82f500f207d40b884b1011a02cc003407983f6021403c80fd0952046405ec8b9135501e60538111096a4f5403c82b2814f07d40fd808501fa02e409640a5837211241fb828f03d607bc042841903ea03f440780a701ce02f44d580a506b102f63d684cc814f14bc05381190bce0e841ac40a78a5e27d44d584ed02a61ecc45940a1907203ba038c3c52399019638e87550ee9011639780ca80170044298877700160042014c13f02d604cc0e1400b80ca179403887250e56002c3cc87a50ab20112005c0650bca002c08580a10c5e125c3f787f907b20f7436c819d05e2259a005c0710e4a019431785e50ce218041219453279212d425b91b727aa1564280800b0f3224e430a8585266200a42ee83ce80e31de4032c531002100b60c980bd096e030c03880650d7a00b42d484b480e30e1c05e84b5022a00b42d785b3096e01dc061939124d2029c03880c9266e499c932817d0406082400e826f078a035408c93a101c604c41be877901ce49844979239261104c645c84e10ad2486a06ac243250e) (q (ReplayFast.packedGroup 6 0x1d4018800301220374007823b145207cc010801101ee044a010c00300a5003e008813b002200c401581128007000c018800f03f207d4046401b84460874001c1f9000607bc00d400383f2021400580210496000c012802d00b20bec024402d82720bec0f94025810a002c01c8075004a24ec0d4864b0042000c0f9824b005a02fc22281ef001604e414183fd03ce01d412680230366139c25d846710ea0e943829111006900e6001802d04960084042800b03de008c02c883900e6118c03f4003810a002c0018362805b0084042800b004a0ccc29483630eee1de41dd82a90e4e02643d690ee804307d404280250042001a013c08500160d8a010c353066614a4318872f01b6046c06f826b030e0eec2648020804b02140fc81ef004e092401281c102ce008c4d780b6804b07d4124802510720112013c025049207e403c852f004a00b4222802707620e6412d8966804f0ec418a8d5d03de07d40bd8171012603d40a68aed0a5e027ca0f80b904b6069c244925d096100962978013935600940438013004a009c11882330cdd009e0098025046204b400ac7e10eee11ec8e985be802700941e283b307820f1c1d287e1001e084c00a803900ae004c0274025802e07f401340178012003c00b803d040a00a40a783c9004900f60118009001e006c105801d0079005e007804b0416012c0048016804b0094112818100c24702025c009003a0814027403d83b606440e081ad25ca059a00ac015004f208c0134015801207f410284fd002a097c03e40398012003c01c803108a2006c00881fd027500e6008803103160c1c1028024801f07d4007402f8d0e015200dc0110036062c00481ad005e008c04285a30b4e021c2e181c10072059a00dc009005e0214043801a805f356c1054023805e01440118087010900be09f803d021200743dd802383ba012c0cf8011005e043401e8085020a00240db816104be00240db802f021a13f406280cf0096067c00881e501f6008c297803b0a6a07a4032875904c603c2025c011005e043401e808513b20412017c03d014a021401781dd0096021c079404b805e077401e8109064601441c1804a80a300f4052402f86ba00bc018404d898e51cc000c4b5000212da017c03d005e20340048104805f01340cf8221010a1ff401e8109036e014401780f306160e9c1bd82ff0f6e09d4062402f809a00f41058085078e14bc2f4847b128600ba028c80d007a0412026c03d005a0214406835d020a0d04004825d0eb20134079823501d1013601e81090646012e00e813e807b081409f401784120016042800502aa005c0ff809702b200f40fb80270362084421f81f1065a04fc047816a807b00140aa843d065a05ac1858159004e1efc00b81ff007a04ec20580970c92080401682210422089401d8745242a10cc4c780e52265001601e813b002e025c025808502ba001c100852903f2084421a813f0c5206cc0ff828302d6102c3fe80070f12220c43b897f108a07240e380b5064e0cac40a812d0e0a0ed4002404b849e07da01ec00726a60212007c823007d0036025803f0ffe01445ec8b5b08562fcc042800710220a94026800f171a058c101803d167e2ff4514800d174627ac5e4405184120212025c1fb010900fe02280270a3e001a013c04b008a01440ff805d03ee0a0c108800902b2004409d805f08820cb40b58097007e009c0aa80250109017e0c6805f02d607dc008813b050608440048159012e00fc01381550c0a4c9a02fc1f705f6004409d840b0ffa0a0c1088009036a0214043809703020554112803f058a083c038812c80bb001c239808480a3011400382a504be04b402f8664809701140fd8007089a021412e84f90a5208a2022c04516be07ec0a34045800e012c5c88147008a304a025cb79182601440258ba700c62f72025c04b028e001c23685db0d3d012e02e805117ba012c5d3806385f60a0c0a380070a4a1ddc3a28236809730040a380070a4a30543bb877904061be43ad87050e4e2d0c0e280b717760f14025405d8016304a028c209028d01360058b748097002c37385e50ea221044fc87d90eae0b1c49c804d09a243f2024c83900e500be3fc87f7005e1dda023c20508260cb41f29441000d01063a885e510821f6437c802f0fed00de206840b021900d64c488ab05c2233a017c77f005d00ae1dc8034804f10c402040238ca2008a00ec4510035006634c8144801f4f24008400980ba52840048019003a02142eb800f0f9e097c22f819905f21fbc1ec83e5013a429c394876d017500764e580848033002400bc08504be001a004c1a50012005c22f818c802f00640ff8019002e05fc0cc8745042208fc04b401988be002200bc00f0012190c1c1821b03c607dc2eb80468013048c00b81a502fe04b40348213001e066402487450012045c08e80c7036a03b40ef4017834a013a007c34f001d004e009845711ba485c08b81f70f12031a009c22f0239003e02e8084800b0a5c198801680030144360800100f61b8c2298005093a09bc24c8013001e073c08c80190912007415a838f01ae0ae4069850d01d60c6c1ce933304da082c2e4925c803b006400e800100a2114c24c8013093a046400781cf0a02009c10086eb0526038a013c00f039e140436080510032122400980010dc6126c002807b004e) (ReplayFast.packedGroup 4 0xc10080470106104402d832d004600dc8e9877708f60f8c314874500321e2c40a8211012e226c0fb40198fe20d54296812b1f8e21dc4c68883000608940a39081032a41040de4005802e00c44d587050002006c1e482010046103431480190fe21fdc3c58815130a21547e380290b9a001200cc52f0eee26ac00086d900320b0400340198f92000400240178002009400b818d077626ac297824f1066010c3bb847b04b6075c3f887d10ed5005e012801f0a5e1a4c00c8333002e259a012c0250002007c0018411041500960008cc70319007e100801b80020632007c02b004a00cc0078073010a14bc0778253077600643bc82790eee1aec1f4400f8006020400784010f120214441897f01de006c037852f004a003c3bc81e904be1c1438e807f0e76007a00dc789110e22b4042852f01da006c17d80a3264500ae41c800e804b021401080a1002200049954021810a008404481ad000606440ed89c302010006297809b098e0004a3940218142175c042804f013614bc02640018bd20002007c021001e008c00880dd00ea000c048806d0062044c045823b145227ac0f940218062004401080850a5e044c1dd81488043003c011801102260eec12980850a5e27bc053400f800606fc105801100da00c40df800f0f760072007c01100da))) (q (ReplayFast.packedGroup 3 0x560808bca800320a4000401380820002008c46d0001003e42080008013081c00040058cb20002001c209000302140078003000a0004297801310c204b2002c001001e00441b18001001e013c4118009002a07f40024015803a00fa007c205000b00040964003804e00060018451001e00041dd852f053a004a000c00308a226ac000852f0142004c00486e108f613440028015042e005c3f5802e802f00040018451014214bc23d86e11352004a00ac52f0002000c22880a108f6004c37089b8800b00543e387f0800726ac2978017000a0f140018021002600543e391be800700141e28017006226ac38280010a5e) (q (ReplayFast.packedGroup 1 0xfc1678b68800b0edc001c9ab001e1adc00940018012001c008800100120014005800300761d1401f801710722d7400a8c06802f2d3c5ea81011779) (ReplayFast.packedGroup 0 0x800900190006000800307760004002800b0012)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok37579 : (runProg 6 (evenMask 217) (s37579,get4 s37579 0) p37579).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H2_R1_H3_R1_H1_R1.H1 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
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
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z266 := (m.upC 5 0 [1, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z325 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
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
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z741 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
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
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1062 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1088 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1109 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1112 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1120 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1153 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1174 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1260 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1261 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1266 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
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
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1319 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1326 := (m.upC 25 0 [29, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1332 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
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
  have Z1363 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1364 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1366 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1367 := (m.upC 26 0 [27, 30, 58] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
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
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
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
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1438 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1439 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1441 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1443 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1447 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1448 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1449 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1453 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1454 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1455 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1457 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1458 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1459 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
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
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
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
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1624 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1941 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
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
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1980 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1982 := (m.upC 38 0 [39, 34, 46] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1985 := (m.upC 38 0 [39, 46, 54] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2090 := (m.upC 40 0 [41, 44, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2139 := (m.upC 41 0 [40, 43, 57] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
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
  have Z2192 := (m.upC 42 0 [43, 40, 58] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2304 := (m.upC 44 0 [46, 60] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2307 := (m.upC 44 0 [40, 60] (by decide))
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
  have Z2441 := (m.upC 47 0 [46, 43, 63] (by decide))
  have Z2447 := (m.upC 47 0 [45, 43, 63] (by decide))
  have Z2452 := (m.upC 47 0 [43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
  have Z2494 := (m.upC 48 0 [49, 16] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
  have Z2500 := (m.upC 48 0 [52, 32] (by decide))
  have Z2502 := (m.upC 48 0 [56, 32] (by decide))
  have Z2503 := (m.upC 48 0 [56, 16] (by decide))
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
  have Z2612 := (m.upC 50 1 [48, 54, 58] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2615 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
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
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2753 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2758 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2760 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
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
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2804 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2808 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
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
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2964 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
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
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3017 := (m.upC 58 0 [62, 50, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3020 := (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))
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
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3081 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3125 := (m.upC 60 0 [52, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3169 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3171 := (m.upC 61 0 [63, 57, 29] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3216 := (m.upC 62 0 [63, 58, 54] (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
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
  have Z3286 := (m.lowC 63 0 [62, 61, 59, 55, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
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
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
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
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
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
  have Z3637 := (m.bitC 33 3 (by decide))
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
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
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
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3887 := (m.bitC 63 0 (by decide))
  have Z3888 := (m.bitC 63 1 (by decide))
  have Z3889 := (m.bitC 63 2 (by decide))
  have Z3911 := (m.poolC true [19] [16, 32] 1 0 (by decide))
  have Z4049 := (m.poolC true [11, 13] [16] 0 0 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4051 := (m.poolC true [11, 13] [32] 0 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
  have Z4055 := (m.poolC true [11, 14] [32] 0 0 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4058 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4063 := (m.poolC true [11, 21] [32] 0 0 (by decide))
  have Z4067 := (m.poolC true [11, 22] [32] 0 0 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4071 := (m.poolC true [11, 25] [32] 0 0 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4075 := (m.poolC true [11, 26] [32] 0 0 (by decide))
  have Z4076 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4077 := (m.poolC true [11, 31] [16] 0 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4079 := (m.poolC true [11, 31] [32] 0 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4087 := (m.poolC true [11, 37] [32] 0 0 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4090 := (m.poolC true [11, 38] [16] 1 0 (by decide))
  have Z4091 := (m.poolC true [11, 38] [32] 0 0 (by decide))
  have Z4094 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4095 := (m.poolC true [11, 41] [32] 0 0 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4099 := (m.poolC true [11, 42] [32] 0 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4101 := (m.poolC true [11, 47] [16] 0 0 (by decide))
  have Z4103 := (m.poolC true [11, 47] [32] 0 0 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4106 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4107 := (m.poolC true [11, 55] [32] 0 0 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4113 := (m.poolC true [11, 61] [16] 0 0 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4115 := (m.poolC true [11, 61] [32] 0 0 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4118 := (m.poolC true [11, 62] [16] 1 0 (by decide))
  have Z4119 := (m.poolC true [11, 62] [32] 0 0 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4131 := (m.poolC true [13, 21] [32] 0 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4133 := (m.poolC true [13, 22] [16] 0 0 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4135 := (m.poolC true [13, 22] [32] 0 0 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4143 := (m.poolC true [13, 26] [32] 0 0 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4159 := (m.poolC true [13, 38] [32] 0 0 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4163 := (m.poolC true [13, 41] [32] 0 0 (by decide))
  have Z4167 := (m.poolC true [13, 42] [32] 0 0 (by decide))
  have Z4171 := (m.poolC true [13, 47] [32] 0 0 (by decide))
  have Z4175 := (m.poolC true [13, 55] [32] 0 0 (by decide))
  have Z4183 := (m.poolC true [13, 61] [32] 0 0 (by decide))
  have Z4187 := (m.poolC true [13, 62] [32] 0 0 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4197 := (m.poolC true [14, 22] [16] 0 0 (by decide))
  have Z4199 := (m.poolC true [14, 22] [32] 0 0 (by decide))
  have Z4203 := (m.poolC true [14, 25] [32] 0 0 (by decide))
  have Z4207 := (m.poolC true [14, 26] [32] 0 0 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4223 := (m.poolC true [14, 38] [32] 0 0 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4235 := (m.poolC true [14, 47] [32] 0 0 (by decide))
  have Z4239 := (m.poolC true [14, 55] [32] 0 0 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4265 := (m.poolC true [19, 26] [16] 0 0 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4272 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4278 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4280 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4281 := (m.poolC true [19, 38] [16] 0 0 (by decide))
  have Z4282 := (m.poolC true [19, 38] [16] 1 0 (by decide))
  have Z4284 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4291 := (m.poolC true [19, 42] [32] 0 0 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4295 := (m.poolC true [19, 47] [32] 0 0 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4297 := (m.poolC true [19, 55] [16] 0 0 (by decide))
  have Z4298 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4299 := (m.poolC true [19, 55] [32] 0 0 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4307 := (m.poolC true [19, 61] [32] 0 0 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [19, 62] [16] 1 0 (by decide))
  have Z4311 := (m.poolC true [19, 62] [32] 0 0 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4313 := (m.poolC true [21, 22] [16] 0 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4319 := (m.poolC true [21, 25] [32] 0 0 (by decide))
  have Z4327 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4338 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4340 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4343 := (m.poolC true [21, 41] [32] 0 0 (by decide))
  have Z4347 := (m.poolC true [21, 42] [32] 0 0 (by decide))
  have Z4351 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4355 := (m.poolC true [21, 55] [32] 0 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4367 := (m.poolC true [21, 62] [32] 0 0 (by decide))
  have Z4371 := (m.poolC true [22, 25] [32] 0 0 (by decide))
  have Z4375 := (m.poolC true [22, 26] [32] 0 0 (by decide))
  have Z4379 := (m.poolC true [22, 31] [32] 0 0 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4388 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4390 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4392 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4395 := (m.poolC true [22, 41] [32] 0 0 (by decide))
  have Z4401 := (m.poolC true [22, 47] [16] 0 0 (by decide))
  have Z4403 := (m.poolC true [22, 47] [32] 0 0 (by decide))
  have Z4407 := (m.poolC true [22, 55] [32] 0 0 (by decide))
  have Z4415 := (m.poolC true [22, 61] [32] 0 0 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4423 := (m.poolC true [25, 26] [32] 0 0 (by decide))
  have Z4427 := (m.poolC true [25, 31] [32] 0 0 (by decide))
  have Z4435 := (m.poolC true [25, 37] [32] 0 0 (by decide))
  have Z4439 := (m.poolC true [25, 38] [32] 0 0 (by decide))
  have Z4443 := (m.poolC true [25, 41] [32] 0 0 (by decide))
  have Z4447 := (m.poolC true [25, 42] [32] 0 0 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4455 := (m.poolC true [25, 55] [32] 0 0 (by decide))
  have Z4463 := (m.poolC true [25, 61] [32] 0 0 (by decide))
  have Z4467 := (m.poolC true [25, 62] [32] 0 0 (by decide))
  have Z4471 := (m.poolC true [26, 31] [32] 0 0 (by decide))
  have Z4487 := (m.poolC true [26, 41] [32] 0 0 (by decide))
  have Z4491 := (m.poolC true [26, 42] [32] 0 0 (by decide))
  have Z4495 := (m.poolC true [26, 47] [32] 0 0 (by decide))
  have Z4497 := (m.poolC true [26, 55] [16] 0 0 (by decide))
  have Z4499 := (m.poolC true [26, 55] [32] 0 0 (by decide))
  have Z4507 := (m.poolC true [26, 61] [32] 0 0 (by decide))
  have Z4511 := (m.poolC true [26, 62] [32] 0 0 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4523 := (m.poolC true [31, 38] [32] 0 0 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4537 := (m.poolC true [31, 55] [16] 0 0 (by decide))
  have Z4539 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4540 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4547 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4551 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4590 := (m.poolC true [37, 38] [16] 1 0 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4599 := (m.poolC true [37, 42] [32] 0 0 (by decide))
  have Z4603 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4607 := (m.poolC true [37, 55] [32] 0 0 (by decide))
  have Z4619 := (m.poolC true [37, 62] [32] 0 0 (by decide))
  have Z4623 := (m.poolC true [38, 41] [32] 0 0 (by decide))
  have Z4627 := (m.poolC true [38, 42] [32] 0 0 (by decide))
  have Z4631 := (m.poolC true [38, 47] [32] 0 0 (by decide))
  have Z4635 := (m.poolC true [38, 55] [32] 0 0 (by decide))
  have Z4643 := (m.poolC true [38, 61] [32] 0 0 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4655 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4659 := (m.poolC true [41, 55] [32] 0 0 (by decide))
  have Z4667 := (m.poolC true [41, 61] [32] 0 0 (by decide))
  have Z4671 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4675 := (m.poolC true [42, 47] [32] 0 0 (by decide))
  have Z4679 := (m.poolC true [42, 55] [32] 0 0 (by decide))
  have Z4687 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4691 := (m.poolC true [42, 62] [32] 0 0 (by decide))
  have Z4695 := (m.poolC true [47, 55] [32] 0 0 (by decide))
  have Z4703 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4707 := (m.poolC true [47, 62] [32] 0 0 (by decide))
  have Z4715 := (m.poolC true [55, 61] [32] 0 0 (by decide))
  have Z4719 := (m.poolC true [55, 62] [32] 0 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4731 := (m.poolC true [61, 62] [32] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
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
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 62] [] 0 0 (by decide))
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
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [19, 25, 38] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5874 := (m.poolC false [3] [12, 60] 0 1 (by decide))
  have Z5875 := (m.poolC false [3] [12, 60] 1 0 (by decide))
  have Z5879 := (m.poolC false [5] [12, 60] 1 0 (by decide))
  have Z5907 := (m.poolC false [23] [12, 60] 1 0 (by decide))
  have Z5922 := (m.poolC false [39] [12, 60] 0 1 (by decide))
  have Z5931 := (m.poolC false [51] [12, 60] 1 0 (by decide))
  have Z5935 := (m.poolC false [53] [12, 60] 1 0 (by decide))
  have Z5938 := (m.poolC false [54] [12, 60] 0 1 (by decide))
  have Z5942 := (m.poolC false [57] [12, 60] 0 1 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [60] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 10] [12] 1 0 (by decide))
  have Z5967 := (m.poolC false [3, 10] [60] 0 0 (by decide))
  have Z5968 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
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
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 6] [60] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6035 := (m.poolC false [5, 9] [60] 0 0 (by decide))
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
  have Z6106 := (m.poolC false [6, 10] [12] 1 0 (by decide))
  have Z6107 := (m.poolC false [6, 10] [60] 0 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6123 := (m.poolC false [6, 23] [60] 0 0 (by decide))
  have Z6124 := (m.poolC false [6, 23] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 39] [60] 0 1 (by decide))
  have Z6142 := (m.poolC false [6, 43] [12] 1 0 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 57] [12] 1 0 (by decide))
  have Z6162 := (m.poolC false [6, 58] [12] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6186 := (m.poolC false [9, 23] [12] 1 0 (by decide))
  have Z6188 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6196 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6199 := (m.poolC false [9, 34] [60] 0 0 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6203 := (m.poolC false [9, 39] [60] 0 0 (by decide))
  have Z6204 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6211 := (m.poolC false [9, 51] [60] 0 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [9, 53] [12] 1 0 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6218 := (m.poolC false [9, 54] [12] 1 0 (by decide))
  have Z6220 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 58] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6246 := (m.poolC false [10, 23] [12] 1 0 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6258 := (m.poolC false [10, 34] [12] 1 0 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6262 := (m.poolC false [10, 39] [12] 1 0 (by decide))
  have Z6264 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6271 := (m.poolC false [10, 51] [60] 0 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6274 := (m.poolC false [10, 53] [12] 1 0 (by decide))
  have Z6276 := (m.poolC false [10, 53] [60] 0 1 (by decide))
  have Z6278 := (m.poolC false [10, 54] [12] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6369 := (m.poolC false [17, 39] [12] 0 0 (by decide))
  have Z6370 := (m.poolC false [17, 39] [12] 1 0 (by decide))
  have Z6371 := (m.poolC false [17, 39] [60] 0 0 (by decide))
  have Z6372 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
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
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 58] [12] 1 0 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6450 := (m.poolC false [23, 27] [12] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 33] [12] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 34] [12] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6462 := (m.poolC false [23, 39] [12] 1 0 (by decide))
  have Z6463 := (m.poolC false [23, 39] [60] 0 0 (by decide))
  have Z6464 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6466 := (m.poolC false [23, 43] [12] 1 0 (by decide))
  have Z6468 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6470 := (m.poolC false [23, 51] [12] 1 0 (by decide))
  have Z6472 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6474 := (m.poolC false [23, 53] [12] 1 0 (by decide))
  have Z6476 := (m.poolC false [23, 53] [60] 0 1 (by decide))
  have Z6478 := (m.poolC false [23, 54] [12] 1 0 (by decide))
  have Z6480 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6482 := (m.poolC false [23, 57] [12] 1 0 (by decide))
  have Z6484 := (m.poolC false [23, 57] [60] 0 1 (by decide))
  have Z6486 := (m.poolC false [23, 58] [12] 1 0 (by decide))
  have Z6488 := (m.poolC false [23, 58] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [27, 39] [12] 1 0 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6507 := (m.poolC false [27, 43] [60] 0 0 (by decide))
  have Z6508 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6510 := (m.poolC false [27, 51] [12] 1 0 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [27, 53] [12] 1 0 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [27, 54] [12] 1 0 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [60] 0 0 (by decide))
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
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 58] [12] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 39] [12] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6579 := (m.poolC false [34, 51] [60] 0 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 53] [12] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 54] [12] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 58] [12] 1 0 (by decide))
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
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [43, 53] [12] 1 0 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [43, 54] [12] 1 0 (by decide))
  have Z6640 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [43, 57] [60] 0 1 (by decide))
  have Z6646 := (m.poolC false [43, 58] [12] 1 0 (by decide))
  have Z6648 := (m.poolC false [43, 58] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [51, 53] [12] 1 0 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6662 := (m.poolC false [51, 57] [12] 1 0 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [51, 58] [12] 1 0 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [53, 54] [12] 1 0 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6678 := (m.poolC false [53, 57] [12] 1 0 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6682 := (m.poolC false [53, 58] [12] 1 0 (by decide))
  have Z6684 := (m.poolC false [53, 58] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [54, 58] [12] 1 0 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 43] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 43, 54] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 58] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 53, 58] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 53, 58] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [43, 53, 58] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  intro h12 h20 h56 h64 h72 h80 h88 h100 h103 h116 h124
  have u12 := negOk (f:=f) (i:=12) (fun eq => h12 ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mp eq))
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u72 := posOk (f:=f) (i:=72) ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mpr h72)
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u1 := Z1
  have u65 := Z2
  have u8 := (R u72 Z353 72)
  have u16 := (R u80 Z777 80)
  have u29 := Z1466
  have u93 := Z1467
  have u36 := (R u100 Z1818 100)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u60 := (R u124 Z3052 124)
  have u128 := (R u64 Z3264 64)
  have good : Claims4 f s37579 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R u45 (R u29 Z3124 29) 45),Z6038,(R u1 Z3 1)⟩,⟨(R u80 (R u72 Z817 72) 80),Z4134,Z7739,(R u80 (R u72 Z817 72) 80)⟩,⟨(R u29 Z1504 29),(R Z5041 u12 12),(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R u109 Z2318 109),Z5479,(R u109 Z2318 109),(R u109 Z2318 109)⟩⟩,⟨⟨(R (R (R Z163 u8 8) u12 12) u36 36),Z3460,Z6218,(R (R (R Z163 u8 8) u12 12) u36 36)⟩,⟨Z1042,(R Z4338 u103 103),Z1042,Z1042⟩,⟨(R u100 Z1752 100),Z5143,(R u100 Z1752 100),(R u100 Z1752 100)⟩,⟨(R u49 Z2502 49),Z5580,(R u49 Z2502 49),(R u49 Z2502 49)⟩⟩,⟨⟨Z343,Z3671,(R Z6478 u88 88),Z343⟩,⟨(R (R (R Z1224 u8 8) u20 20) u56 56),(R (R Z4635 u56 56) u103 103),(R (R (R Z1224 u8 8) u20 20) u56 56),(R (R (R Z1224 u8 8) u20 20) u56 56)⟩,⟨Z1982,Z5256,Z1982,Z1982⟩,⟨(R u113 Z2720 113),Z5707,(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨Z561,Z3875,Z6646,Z561⟩,⟨Z1386,(R Z4955 u12 12),Z1386,Z1386⟩,⟨Z2186,(R Z5362 u20 20),Z2186,Z2186⟩,⟨(R u113 Z2927 113),(R Z5843 u56 56),(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3209,Z6076,(R u65 Z30 65)⟩,⟨Z900,Z4194,Z900,Z900⟩,⟨(R u93 Z1536 93),(R Z5065 u103 103),(R u93 Z1536 93),(R u93 Z1536 93)⟩,⟨(R u45 Z2335 45),Z5502,(R u45 Z2335 45),(R u45 Z2335 45)⟩⟩,⟨⟨(R u100 Z187 100),Z3506,Z6274,(R u100 Z187 100)⟩,⟨Z1107,Z4395,Z1107,Z1107⟩,⟨(R u100 Z1851 100),Z5178,(R u100 Z1851 100),(R u100 Z1851 100)⟩,⟨(R u113 Z2521 113),Z5619,(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨(R u65 Z434 65),Z3718,Z6518,(R u65 Z434 65)⟩,⟨Z1304,(R Z4719 u56 56),Z1304,Z1304⟩,⟨(R u100 Z2068 100),(R Z5287 u103 103),(R u100 Z2068 100),(R u100 Z2068 100)⟩,⟨Z2769,(R Z5734 u56 56),Z2769,Z2769⟩⟩,⟨⟨(R u80 Z604 80),(R Z4050 u12 12),Z6692,(R u80 Z604 80)⟩,⟨Z1411,(R Z4974 u12 12),Z1411,Z1411⟩,⟨Z2211,(R (R Z5395 u20 20) u103 103),Z2211,Z2211⟩,⟨Z2979,Z5874,Z2979,Z2979⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3317,(R Z6122 u88 88),(R u65 Z63 65)⟩,⟨Z932,(R Z4260 u20 20),Z932,Z932⟩,⟨(R u93 Z1583 93),Z5096,(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨(R u45 Z2383 45),(R Z5524 u103 103),(R u45 Z2383 45),(R u45 Z2383 45)⟩⟩,⟨⟨(R Z268 u8 8),Z3569,(R Z6404 u88 88),(R Z268 u8 8)⟩,⟨(R Z1143 u88 88),Z4471,(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨(R Z1920 u103 103),(R Z5206 u20 20),(R Z1920 u103 103),(R Z1920 u103 103)⟩,⟨(R u113 Z2558 113),Z5645,(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨Z500,Z3759,Z6562,Z500⟩,⟨Z1343,(R Z4919 u12 12),Z1343,Z1343⟩,⟨(R u109 Z2121 109),(R Z5313 u20 20),(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨Z2785,(R Z5794 u103 103),Z2785,Z2785⟩⟩,⟨⟨Z688,(R Z4077 u12 12),Z7177,Z688⟩,⟨(R u124 Z1452 124),(R (R Z4994 u12 12) u103 103),(R u124 Z1452 124),(R u124 Z1452 124)⟩,⟨Z2241,Z5419,Z2241,Z2241⟩,⟨(R Z3020 u60 60),Z5967,(R Z3020 u60 60),(R Z3020 u60 60)⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3359,Z6162,(R u1 Z101 1)⟩,⟨Z980,(R (R Z4298 u20 20) u56 56),Z980,Z980⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z5119 u103 103),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨Z2435,Z5553,Z2435,Z2435⟩⟩,⟨⟨Z293,Z3616,Z6442,Z293⟩,⟨Z1170,(R Z4539 u56 56),Z1170,Z1170⟩,⟨Z1960,(R Z5231 u56 56),Z1960,Z1960⟩,⟨(R u113 Z2616 113),(R Z5676 u56 56),(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨Z531,Z3813,(R Z6608 u116 116),Z531⟩,⟨Z1363,(R (R Z4937 u12 12) u20 20),Z1363,Z1363⟩,⟨Z2157,(R Z5335 u20 20),Z2157,Z2157⟩,⟨Z2831,(R Z5817 u103 103),Z2831,Z2831⟩⟩,⟨⟨(R Z746 u16 16),(R Z4104 u12 12),(R Z7540 u116 116),(R Z746 u16 16)⟩,⟨(R u93 Z1488 93),(R Z5022 u12 12),(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u100 Z2283 100),(R Z5446 u103 103),(R u100 Z2283 100),(R u100 Z2283 100)⟩,⟨Z3043,Z6004,Z3043,Z3043⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R u109 (R u93 Z3150 93) 109),Z6052,(R u1 Z18 1)⟩,⟨(R u80 (R u72 Z823 72) 80),Z4147,Z7810,(R u80 (R u72 Z823 72) 80)⟩,⟨(R u29 Z1508 29),(R Z5046 u12 12),(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u109 Z2322 109),(R (R Z5484 u56 56) u103 103),(R u109 Z2322 109),(R u109 Z2322 109)⟩⟩,⟨⟨(R (R (R (R Z167 u8 8) u12 12) u20 20) u36 36),Z3465,Z6238,(R (R (R (R Z167 u8 8) u12 12) u20 20) u36 36)⟩,⟨(R u93 Z1070 93),Z4351,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1763,Z5158,Z1763,Z1763⟩,⟨(R u113 Z2507 113),(R Z5590 u103 103),(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨(R u72 Z383 72),Z3682,(R Z6486 u88 88),(R u72 Z383 72)⟩,⟨Z1254,Z4655,Z1254,Z1254⟩,⟨Z1987,Z5262,Z1987,Z1987⟩,⟨Z2743,Z5720,Z2743,Z2743⟩⟩,⟨⟨(R u80 Z592 80),Z3880,(R Z6658 u116 116),(R u80 Z592 80)⟩,⟨Z1395,(R Z4960 u12 12),Z1395,Z1395⟩,⟨Z2191,(R Z5367 u20 20),Z2191,Z2191⟩,⟨Z2942,(R Z5849 u56 56),Z2942,Z2942⟩⟩⟩,⟨⟨⟨Z35,Z3229,Z6084,Z35⟩,⟨(R Z907 u20 20),Z4203,(R Z907 u20 20),(R Z907 u20 20)⟩,⟨(R u29 Z1555 29),(R Z5069 u56 56),(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u45 Z2339 45),Z5509,(R u45 Z2339 45),(R u45 Z2339 45)⟩⟩,⟨⟨(R u65 Z221 65),Z3533,(R Z6354 u88 88),(R u65 Z221 65)⟩,⟨Z1112,Z4415,Z1112,Z1112⟩,⟨(R u100 Z1859 100),(R Z5183 u56 56),(R u100 Z1859 100),(R u100 Z1859 100)⟩,⟨(R u49 Z2525 49),(R Z5625 u103 103),(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨Z455,Z3726,Z6536,Z455⟩,⟨Z1316,(R (R Z4905 u12 12) u20 20),Z1316,Z1316⟩,⟨(R u72 Z2072 72),(R Z5294 u56 56),(R u72 Z2072 72),(R u72 Z2072 72)⟩,⟨Z2773,(R Z5739 u56 56),Z2773,Z2773⟩⟩,⟨⟨(R u80 Z608 80),(R Z4055 u12 12),Z6798,(R u80 Z608 80)⟩,⟨(R (R (R Z1437 u12 12) u20 20) u60 60),(R Z4979 u12 12),(R (R (R Z1437 u12 12) u20 20) u60 60),(R (R (R Z1437 u12 12) u20 20) u60 60)⟩,⟨Z2224,(R Z5402 u20 20),Z2224,Z2224⟩,⟨(R u124 Z2986 124),Z5922,(R u124 Z2986 124),(R u124 Z2986 124)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3323,Z6132,(R u65 Z67 65)⟩,⟨Z953,(R Z4270 u20 20),Z953,Z953⟩,⟨(R u93 Z1593 93),Z5102,(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u45 Z2393 45),(R Z5528 u56 56),(R u45 Z2393 45),(R u45 Z2393 45)⟩⟩,⟨⟨(R u72 Z275 72),Z3575,Z6416,(R u72 Z275 72)⟩,⟨Z1148,(R Z4497 u56 56),Z1148,Z1148⟩,⟨Z1931,(R Z5214 u103 103),Z1931,Z1931⟩,⟨(R u49 Z2578 49),Z5652,(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨Z504,Z3765,Z6576,Z504⟩,⟨Z1349,(R Z4923 u12 12),Z1349,Z1349⟩,⟨Z2136,(R Z5320 u20 20),Z2136,Z2136⟩,⟨Z2802,Z5800,Z2802,Z2802⟩⟩,⟨⟨(R Z695 u16 16),(R Z4087 u12 12),Z7265,(R Z695 u16 16)⟩,⟨(R u124 Z1457 124),(R (R Z4998 u12 12) u56 56),(R u124 Z1457 124),(R u124 Z1457 124)⟩,⟨Z2269,Z5425,Z2269,Z2269⟩,⟨(R u124 Z3028 124),Z5980,(R u124 Z3028 124),(R u124 Z3028 124)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3382,Z6192,(R u65 Z115 65)⟩,⟨Z985,(R Z4307 u20 20),Z985,Z985⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z5123 u56 56),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R Z2457 u16 16),(R Z5559 u103 103),(R Z2457 u16 16),(R Z2457 u16 16)⟩⟩,⟨⟨Z315,Z3632,(R Z6456 u88 88),Z315⟩,⟨Z1187,Z4551,Z1187,Z1187⟩,⟨Z1967,Z5238,Z1967,Z1967⟩,⟨(R (R (R Z2650 u20 20) u56 56) u60 60),(R (R Z5683 u56 56) u103 103),(R (R (R Z2650 u20 20) u56 56) u60 60),(R (R (R Z2650 u20 20) u56 56) u60 60)⟩⟩,⟨⟨Z542,Z3830,Z6616,Z542⟩,⟨Z1368,(R (R Z4941 u12 12) u20 20),Z1368,Z1368⟩,⟨Z2170,(R Z5341 u20 20),Z2170,Z2170⟩,⟨(R Z2838 u103 103),(R Z5823 u103 103),(R Z2838 u103 103),(R Z2838 u103 103)⟩⟩,⟨⟨(R u80 Z755 80),(R Z4113 u12 12),Z7544,(R u80 Z755 80)⟩,⟨(R u93 Z1492 93),(R Z5027 u12 12),(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u124 (R u100 Z2288 100) 124),Z5455,(R u124 (R u100 Z2288 100) 124),(R u124 (R u100 Z2288 100) 124)⟩,⟨(R u124 Z3082 124),Z6012,(R u124 Z3082 124),(R u124 Z3082 124)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R u64 Z3171 64),Z6060,(R u65 Z22 65)⟩,⟨(R u49 (R u1 Z846 1) 49),(R Z4160 u103 103),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u93 Z1527 93),(R (R Z5052 u12 12) u56 56),(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u109 Z2326 109),(R Z5490 u56 56),(R u109 Z2326 109),(R u109 Z2326 109)⟩⟩,⟨⟨(R u100 Z176 100),Z3491,Z6256,(R u100 Z176 100)⟩,⟨(R u93 Z1083 93),Z4371,(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨(R Z1789 u36 36),(R Z5166 u103 103),(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨(R u113 Z2511 113),(R Z5600 u103 103),(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨(R u80 (R u72 Z390 72) 80),Z3690,Z6502,(R u80 (R u72 Z390 72) 80)⟩,⟨(R u29 Z1266 29),Z4675,(R u29 Z1266 29),(R u29 Z1266 29)⟩,⟨Z1998,Z5267,Z1998,Z1998⟩,⟨(R Z2756 u56 56),(R Z5725 u103 103),(R Z2756 u56 56),(R Z2756 u56 56)⟩⟩,⟨⟨(R u80 Z596 80),Z3884,(R Z6666 u116 116),(R u80 Z596 80)⟩,⟨Z1402,(R Z4965 u12 12),Z1402,Z1402⟩,⟨Z2198,(R Z5372 u20 20),Z2198,Z2198⟩,⟨Z2965,Z5856,Z2965,Z2965⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z3260 u128 128),Z6092,(R u1 Z39 1)⟩,⟨Z922,Z4227,Z922,Z922⟩,⟨(R u29 Z1565 29),(R Z5083 u20 20),(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u109 Z2360 109),Z5514,(R u109 Z2360 109),(R u109 Z2360 109)⟩⟩,⟨⟨(R u65 Z233 65),Z3545,Z6369,(R u65 Z233 65)⟩,⟨Z1119,Z4435,Z1119,Z1119⟩,⟨(R (R u100 Z1867 100) u116 116),(R Z5189 u56 56),(R (R u100 Z1867 100) u116 116),(R (R u100 Z1867 100) u116 116)⟩,⟨(R u49 Z2530 49),(R Z5630 u103 103),(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨Z476,Z3733,Z6544,Z476⟩,⟨Z1323,(R Z4909 u12 12),Z1323,Z1323⟩,⟨(R u72 Z2076 72),Z5301,(R u72 Z2076 72),(R u72 Z2076 72)⟩,⟨Z2777,Z5745,Z2777,Z2777⟩⟩,⟨⟨Z618,(R Z4063 u12 12),(R Z6971 u88 88),Z618⟩,⟨Z1441,(R Z4984 u12 12),Z1441,Z1441⟩,⟨Z2232,(R Z5407 u20 20),Z2232,Z2232⟩,⟨Z2990,Z5942,Z2990,Z2990⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3333,Z6140,(R u65 Z71 65)⟩,⟨(R Z960 u20 20),(R (R Z4281 u20 20) u103 103),(R Z960 u20 20),(R Z960 u20 20)⟩,⟨Z1606,(R Z5107 u103 103),Z1606,Z1606⟩,⟨(R u45 Z2397 45),Z5535,(R u45 Z2397 45),(R u45 Z2397 45)⟩⟩,⟨⟨(R u72 Z284 72),Z3591,Z6424,(R u72 Z284 72)⟩,⟨Z1153,Z4519,Z1153,Z1153⟩,⟨Z1941,(R Z5218 u56 56),Z1941,Z1941⟩,⟨(R u49 Z2588 49),Z5657,(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨Z509,Z3794,Z6582,Z509⟩,⟨Z1354,(R Z4928 u12 12),Z1354,Z1354⟩,⟨Z2144,(R Z5325 u20 20),Z2144,Z2144⟩,⟨(R Z2808 u56 56),Z5805,(R Z2808 u56 56),(R Z2808 u56 56)⟩⟩,⟨⟨(R u80 Z711 80),(R Z4094 u12 12),Z7493,(R u80 Z711 80)⟩,⟨(R u29 Z1473 29),(R (R Z5004 u12 12) u103 103),(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u124 Z2274 124),Z5434,(R u124 Z2274 124),(R u124 Z2274 124)⟩,⟨(R u124 Z3032 124),Z5988,(R u124 Z3032 124),(R u124 Z3032 124)⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3427,Z6203,(R u65 Z125 65)⟩,⟨Z1018,(R Z4312 u20 20),Z1018,Z1018⟩,⟨Z1729,Z5131,Z1729,Z1729⟩,⟨(R Z2482 u128 128),(R Z5568 u56 56),(R Z2482 u128 128),(R Z2482 u128 128)⟩⟩,⟨⟨(R Z323 u8 8),Z3639,(R Z6463 u88 88),(R Z323 u8 8)⟩,⟨(R Z1195 u88 88),Z4595,(R Z1195 u88 88),(R Z1195 u88 88)⟩,⟨Z1972,(R Z5243 u56 56),Z1972,Z1972⟩,⟨(R (R (R (R Z2654 u20 20) u36 36) u56 56) u60 60),Z5693,(R (R (R (R Z2654 u20 20) u36 36) u56 56) u60 60),(R (R (R (R Z2654 u20 20) u36 36) u56 56) u60 60)⟩⟩,⟨⟨Z550,Z3855,Z6624,Z550⟩,⟨Z1375,(R (R Z4946 u12 12) u20 20),Z1375,Z1375⟩,⟨Z2177,(R Z5347 u20 20),Z2177,Z2177⟩,⟨(R (R (R Z2888 u88 88) u116 116) u128 128),(R (R Z5828 u56 56) u103 103),(R (R (R Z2888 u88 88) u116 116) u128 128),(R (R (R Z2888 u88 88) u116 116) u128 128)⟩⟩,⟨⟨(R u80 Z806 80),(R Z4118 u12 12),Z7614,(R u80 Z806 80)⟩,⟨(R u93 Z1496 93),(R (R Z5031 u12 12) u103 103),(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u45 Z2306 45),Z5459,(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨(R (R u124 (R Z3100 u116 116) 124) u128 128),Z6020,(R (R u124 (R Z3100 u116 116) 124) u128 128),(R (R u124 (R Z3100 u116 116) 124) u128 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z3205 u128 128),Z6068,(R u65 Z26 65)⟩,⟨(R u113 (R u65 Z872 65) 113),(R Z4175 u56 56),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u93 Z1532 93),Z5059,(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u45 Z2331 45),Z5497,(R u45 Z2331 45),(R u45 Z2331 45)⟩⟩,⟨⟨(R u100 Z183 100),Z3500,Z6264,(R u100 Z183 100)⟩,⟨Z1096,Z4386,Z1096,Z1096⟩,⟨(R u100 Z1845 100),Z5173,(R u100 Z1845 100),(R u100 Z1845 100)⟩,⟨(R u113 Z2515 113),Z5606,(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨(R (R u72 Z402 72) u88 88),Z3710,(R Z6510 u116 116),(R (R u72 Z402 72) u88 88)⟩,⟨(R u93 Z1287 93),(R Z4695 u56 56),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z2030,Z5280,Z2030,Z2030⟩,⟨Z2762,(R Z5730 u103 103),Z2762,Z2762⟩⟩,⟨⟨Z600,Z3888,Z6678,Z600⟩,⟨Z1407,(R Z4970 u12 12),Z1407,Z1407⟩,⟨Z2205,(R Z5388 u20 20),Z2205,Z2205⟩,⟨(R u124 Z2973 124),(R Z5864 u56 56),(R u124 Z2973 124),(R u124 Z2973 124)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R u64 Z3268 64),Z6107,(R u1 Z43 1)⟩,⟨Z926,Z4247,Z926,Z926⟩,⟨(R u29 Z1569 29),Z5091,(R u29 Z1569 29),(R u29 Z1569 29)⟩,⟨(R u109 Z2364 109),Z5519,(R u109 Z2364 109),(R u109 Z2364 109)⟩⟩,⟨⟨Z256,Z3553,(R Z6378 u116 116),Z256⟩,⟨Z1138,Z4451,Z1138,Z1138⟩,⟨(R u45 Z1873 45),(R Z5197 u20 20),(R u45 Z1873 45),(R u45 Z1873 45)⟩,⟨(R u113 Z2554 113),(R Z5639 u56 56),(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨Z491,Z3739,Z6552,Z491⟩,⟨Z1329,(R Z4914 u12 12),Z1329,Z1329⟩,⟨(R u45 Z2090 45),Z5306,(R u45 Z2090 45),(R u45 Z2090 45)⟩,⟨Z2781,Z5752,Z2781,Z2781⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),(R Z4072 u12 12),Z7100,(R u109 (R u93 Z660 93) 109)⟩,⟨Z1447,(R Z4989 u12 12),Z1447,Z1447⟩,⟨Z2237,(R (R Z5413 u20 20) u56 56),Z2237,Z2237⟩,⟨Z3011,Z5960,Z3011,Z3011⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3351,Z6150,(R u1 Z91 1)⟩,⟨Z970,(R Z4294 u20 20),Z970,Z970⟩,⟨(R u80 Z1638 80),(R Z5111 u56 56),(R u80 Z1638 80),(R u80 Z1638 80)⟩,⟨(R u109 Z2412 109),Z5540,(R u109 Z2412 109),(R u109 Z2412 109)⟩⟩,⟨⟨(R u72 Z288 72),Z3601,Z6432,(R u72 Z288 72)⟩,⟨Z1160,Z4527,Z1160,Z1160⟩,⟨Z1948,(R Z5227 u103 103),Z1948,Z1948⟩,⟨(R u113 Z2612 113),Z5662,(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨Z524,Z3800,Z6592,Z524⟩,⟨Z1358,(R Z4932 u12 12),Z1358,Z1358⟩,⟨Z2151,(R Z5331 u20 20),Z2151,Z2151⟩,⟨Z2818,Z5810,Z2818,Z2818⟩⟩,⟨⟨Z722,(R Z4099 u12 12),Z7517,Z722⟩,⟨(R u93 Z1484 93),(R (R Z5008 u12 12) u56 56),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u100 Z2279 100),Z5438,(R u100 Z2279 100),(R u100 Z2279 100)⟩,⟨Z3037,Z5996,Z3037,Z3037⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3454,(R Z6211 u116 116),(R u65 Z129 65)⟩,⟨(R (R Z1037 u88 88) u116 116),Z4319,(R (R Z1037 u88 88) u116 116),(R (R Z1037 u88 88) u116 116)⟩,⟨(R Z1735 u36 36),Z5139,(R Z1735 u36 36),(R Z1735 u36 36)⟩,⟨(R u49 Z2493 49),Z5575,(R u49 Z2493 49),(R u49 Z2493 49)⟩⟩,⟨⟨(R u72 Z331 72),Z3645,(R (R Z6470 u88 88) u116 116),(R u72 Z331 72)⟩,⟨(R Z1199 u88 88),Z4619,(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨Z1976,Z5251,Z1976,Z1976⟩,⟨(R u113 Z2708 113),Z5700,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨Z556,Z3866,Z6636,Z556⟩,⟨Z1382,(R (R Z4951 u12 12) u20 20),Z1382,Z1382⟩,⟨Z2182,(R Z5354 u20 20),Z2182,Z2182⟩,⟨(R (R (R Z2892 u88 88) u116 116) u128 128),(R (R Z5834 u56 56) u103 103),(R (R (R Z2892 u88 88) u116 116) u128 128),(R (R (R Z2892 u88 88) u116 116) u128 128)⟩⟩,⟨⟨(R u80 (R u72 Z811 72) 80),(R Z4126 u20 20),(R Z7680 u88 88),(R u80 (R u72 Z811 72) 80)⟩,⟨Z1500,(R Z5036 u12 12),Z1500,Z1500⟩,⟨(R u109 Z2314 109),(R Z5473 u103 103),(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨(R (R u124 (R Z3104 u116 116) 124) u128 128),Z6032,(R (R u124 (R Z3104 u116 116) 124) u128 128),(R (R u124 (R Z3104 u116 116) 124) u128 128)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R u45 (R u29 Z3125 29) 45),Z6040,(R u1 Z5 1)⟩,⟨(R u80 (R u72 Z818 72) 80),Z4135,Z7761,(R u80 (R u72 Z818 72) 80)⟩,⟨(R u29 Z1505 29),(R Z5042 u12 12),(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u109 Z2319 109),(R Z5481 u103 103),(R u109 Z2319 109),(R u109 Z2319 109)⟩⟩,⟨⟨(R (R (R Z164 u8 8) u20 20) u36 36),Z3462,Z6220,(R (R (R Z164 u8 8) u20 20) u36 36)⟩,⟨(R u29 Z1044 29),(R Z4340 u103 103),(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨(R u100 Z1753 100),(R Z5144 u56 56),(R u100 Z1753 100),(R u100 Z1753 100)⟩,⟨(R u49 Z2503 49),(R Z5582 u56 56),(R u49 Z2503 49),(R u49 Z2503 49)⟩⟩,⟨⟨(R Z352 u103 103),Z3672,(R Z6480 u88 88),(R Z352 u103 103)⟩,⟨(R (R Z1225 u8 8) u56 56),(R Z4643 u103 103),(R (R Z1225 u8 8) u56 56),(R (R Z1225 u8 8) u56 56)⟩,⟨Z1983,Z5259,Z1983,Z1983⟩,⟨Z2731,(R Z5717 u103 103),Z2731,Z2731⟩⟩,⟨⟨Z562,Z3876,Z6648,Z562⟩,⟨Z1388,(R Z4957 u12 12),Z1388,Z1388⟩,⟨Z2187,(R Z5364 u20 20),Z2187,Z2187⟩,⟨(R u113 Z2933 113),Z5845,(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3211,(R Z6078 u116 116),(R u65 Z31 65)⟩,⟨Z901,Z4196,Z901,Z901⟩,⟨Z1552,Z5066,Z1552,Z1552⟩,⟨(R u45 Z2336 45),(R Z5504 u56 56),(R u45 Z2336 45),(R u45 Z2336 45)⟩⟩,⟨⟨(R u1 Z195 1),Z3527,Z6276,(R u1 Z195 1)⟩,⟨Z1108,Z4401,Z1108,Z1108⟩,⟨(R u100 Z1853 100),(R Z5179 u56 56),(R u100 Z1853 100),(R u100 Z1853 100)⟩,⟨Z2522,Z5620,Z2522,Z2522⟩⟩,⟨⟨(R u65 Z440 65),Z3719,Z6524,(R u65 Z440 65)⟩,⟨Z1307,(R Z4720 u56 56),Z1307,Z1307⟩,⟨(R u100 (R u72 Z2069 72) 100),(R (R Z5288 u56 56) u103 103),(R u100 (R u72 Z2069 72) 100),(R u100 (R u72 Z2069 72) 100)⟩,⟨Z2770,Z5736,Z2770,Z2770⟩⟩,⟨⟨Z605,(R Z4051 u12 12),Z6694,Z605⟩,⟨Z1412,(R (R Z4975 u12 12) u56 56),Z1412,Z1412⟩,⟨Z2212,(R Z5398 u20 20),Z2212,Z2212⟩,⟨(R u124 Z2983 124),Z5875,(R u124 Z2983 124),(R u124 Z2983 124)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3318,(R Z6123 u88 88),(R u65 Z64 65)⟩,⟨Z933,(R Z4262 u20 20),Z933,Z933⟩,⟨(R u93 Z1590 93),Z5097,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u45 Z2384 45),Z5525,(R u45 Z2384 45),(R u45 Z2384 45)⟩⟩,⟨⟨(R Z269 u8 8),Z3570,Z6410,(R Z269 u8 8)⟩,⟨(R Z1144 u88 88),Z4487,(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨Z1924,Z5209,Z1924,Z1924⟩,⟨Z2575,Z5646,Z2575,Z2575⟩⟩,⟨⟨Z501,Z3761,Z6564,Z501⟩,⟨Z1345,(R Z4920 u12 12),Z1345,Z1345⟩,⟨(R u109 Z2122 109),(R Z5316 u20 20),(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨Z2786,Z5796,Z2786,Z2786⟩⟩,⟨⟨Z689,(R Z4078 u12 12),Z7207,Z689⟩,⟨Z1453,(R Z4995 u12 12),Z1453,Z1453⟩,⟨Z2242,Z5420,Z2242,Z2242⟩,⟨(R Z3021 u60 60),Z5968,(R Z3021 u60 60),(R Z3021 u60 60)⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3372,Z6184,(R u1 Z102 1)⟩,⟨Z981,(R (R Z4299 u20 20) u56 56),Z981,Z981⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5120,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u64 Z2441 64),Z5554,(R u64 Z2441 64),(R u64 Z2441 64)⟩⟩,⟨⟨Z298,Z3618,Z6444,Z298⟩,⟨Z1172,(R Z4540 u56 56),Z1172,Z1172⟩,⟨Z1962,Z5233,Z1962,Z1962⟩,⟨(R u113 Z2617 113),(R Z5680 u103 103),(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨(R Z533 u12 12),Z3816,Z6610,(R Z533 u12 12)⟩,⟨Z1364,(R (R Z4938 u12 12) u20 20),Z1364,Z1364⟩,⟨Z2158,(R (R Z5336 u20 20) u56 56),Z2158,Z2158⟩,⟨(R Z2834 u103 103),(R Z5818 u103 103),(R Z2834 u103 103),(R Z2834 u103 103)⟩⟩,⟨⟨(R Z747 u16 16),(R (R Z4106 u12 12) u56 56),Z7541,(R Z747 u16 16)⟩,⟨(R u93 Z1489 93),(R Z5023 u12 12),(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u124 Z2284 124),Z5447,(R u124 Z2284 124),(R u124 Z2284 124)⟩,⟨Z3044,(R Z6006 u116 116),Z3044,Z3044⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R u109 (R u93 Z3151 93) 109),(R Z6054 u88 88),(R u65 Z19 65)⟩,⟨(R u80 Z826 80),Z4155,Z7825,(R u80 Z826 80)⟩,⟨(R u29 Z1509 29),(R (R Z5047 u12 12) u56 56),(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u109 Z2323 109),(R Z5486 u103 103),(R u109 Z2323 109),(R u109 Z2323 109)⟩⟩,⟨⟨(R u72 Z173 72),Z3467,Z6242,(R u72 Z173 72)⟩,⟨(R u93 Z1076 93),(R Z4355 u56 56),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1765,Z5160,Z1765,Z1765⟩,⟨(R u113 Z2508 113),Z5593,(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨(R u80 (R u72 Z384 72) 80),Z3684,(R Z6488 u88 88),(R u80 (R u72 Z384 72) 80)⟩,⟨(R u29 Z1255 29),(R Z4659 u56 56),(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z1990,Z5263,Z1990,Z1990⟩,⟨Z2753,(R Z5721 u56 56),Z2753,Z2753⟩⟩,⟨⟨Z593,Z3881,(R Z6660 u116 116),Z593⟩,⟨Z1396,(R Z4961 u12 12),Z1396,Z1396⟩,⟨Z2192,(R Z5368 u20 20),Z2192,Z2192⟩,⟨Z2946,Z5852,Z2946,Z2946⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3237,Z6086,(R u1 Z36 1)⟩,⟨Z908,Z4207,Z908,Z908⟩,⟨(R u29 Z1556 29),Z5071,(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u109 Z2356 109),Z5510,(R u109 Z2356 109),(R u109 Z2356 109)⟩⟩,⟨⟨(R u65 Z226 65),Z3536,Z6362,(R u65 Z226 65)⟩,⟨Z1114,Z4416,Z1114,Z1114⟩,⟨(R u100 Z1862 100),Z5185,(R u100 Z1862 100),(R u100 Z1862 100)⟩,⟨(R u49 Z2526 49),(R Z5626 u103 103),(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨Z459,Z3729,Z6538,Z459⟩,⟨Z1317,(R Z4906 u12 12),Z1317,Z1317⟩,⟨(R u100 Z2073 100),Z5296,(R u100 Z2073 100),(R u100 Z2073 100)⟩,⟨Z2774,Z5741,Z2774,Z2774⟩⟩,⟨⟨(R u80 Z610 80),(R Z4056 u12 12),Z6876,(R u80 Z610 80)⟩,⟨(R (R (R Z1438 u12 12) u20 20) u60 60),(R Z4980 u12 12),(R (R (R Z1438 u12 12) u20 20) u60 60),(R (R (R Z1438 u12 12) u20 20) u60 60)⟩,⟨Z2225,(R Z5403 u20 20),Z2225,Z2225⟩,⟨(R u124 Z2987 124),(R Z5931 u116 116),(R u124 Z2987 124),(R u124 Z2987 124)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3324,Z6134,(R u65 Z68 65)⟩,⟨Z954,(R Z4272 u20 20),Z954,Z954⟩,⟨(R u93 Z1594 93),Z5103,(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R u45 Z2394 45),Z5530,(R u45 Z2394 45),(R u45 Z2394 45)⟩⟩,⟨⟨(R u72 Z276 72),Z3581,Z6418,(R u72 Z276 72)⟩,⟨Z1149,(R Z4499 u56 56),Z1149,Z1149⟩,⟨Z1936,Z5215,Z1936,Z1936⟩,⟨(R u49 Z2579 49),Z5654,(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨Z506,Z3767,(R Z6578 u116 116),Z506⟩,⟨Z1350,(R Z4924 u12 12),Z1350,Z1350⟩,⟨Z2138,(R Z5321 u20 20),Z2138,Z2138⟩,⟨Z2804,Z5801,Z2804,Z2804⟩⟩,⟨⟨Z696,(R Z4088 u12 12),Z7312,Z696⟩,⟨(R u124 Z1458 124),(R Z5000 u12 12),(R u124 Z1458 124),(R u124 Z1458 124)⟩,⟨(R u100 Z2270 100),Z5426,(R u100 Z2270 100),(R u100 Z2270 100)⟩,⟨(R u124 Z3029 124),(R Z5982 u88 88),(R u124 Z3029 124),(R u124 Z3029 124)⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3384,Z6196,(R u65 Z116 65)⟩,⟨Z986,(R Z4308 u20 20),Z986,Z986⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5127,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u80 Z2468 80),(R Z5560 u103 103),(R u80 Z2468 80),(R u80 Z2468 80)⟩⟩,⟨⟨Z317,Z3633,(R Z6458 u88 88),Z317⟩,⟨Z1191,Z4552,Z1191,Z1191⟩,⟨Z1968,Z5240,Z1968,Z1968⟩,⟨(R (R (R Z2651 u20 20) u36 36) u56 56),(R Z5685 u103 103),(R (R (R Z2651 u20 20) u36 36) u56 56),(R (R (R Z2651 u20 20) u36 36) u56 56)⟩⟩,⟨⟨Z546,Z3843,Z6618,Z546⟩,⟨Z1369,(R (R Z4943 u12 12) u20 20),Z1369,Z1369⟩,⟨Z2171,(R Z5343 u20 20),Z2171,Z2171⟩,⟨(R Z2839 u103 103),(R (R Z5824 u56 56) u103 103),(R Z2839 u103 103),(R Z2839 u103 103)⟩⟩,⟨⟨(R u80 Z757 80),(R Z4114 u12 12),Z7559,(R u80 Z757 80)⟩,⟨(R u93 Z1493 93),(R Z5028 u12 12),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u45 Z2299 45),(R Z5456 u103 103),(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨(R u124 Z3088 124),Z6014,(R u124 Z3088 124),(R u124 Z3088 124)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3176,Z6062,(R u65 Z23 65)⟩,⟨(R u49 (R u1 Z849 1) 49),Z4163,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R u93 Z1528 93),(R (R Z5053 u12 12) u56 56),(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u109 Z2328 109),Z5492,(R u109 Z2328 109),(R u109 Z2328 109)⟩⟩,⟨⟨(R u72 Z179 72),Z3495,Z6258,(R u72 Z179 72)⟩,⟨(R u93 Z1088 93),Z4375,(R u93 Z1088 93),(R u93 Z1088 93)⟩,⟨(R u100 Z1799 100),(R Z5167 u103 103),(R u100 Z1799 100),(R u100 Z1799 100)⟩,⟨(R u113 Z2512 113),Z5602,(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨(R u72 Z392 72),Z3691,Z6504,(R u72 Z392 72)⟩,⟨Z1278,(R Z4679 u56 56),Z1278,Z1278⟩,⟨Z1999,(R Z5277 u103 103),Z1999,Z1999⟩,⟨(R Z2757 u56 56),(R Z5726 u103 103),(R Z2757 u56 56),(R Z2757 u56 56)⟩⟩,⟨⟨(R u80 Z597 80),Z3885,(R Z6668 u116 116),(R u80 Z597 80)⟩,⟨Z1403,(R Z4966 u12 12),Z1403,Z1403⟩,⟨Z2199,(R Z5383 u20 20),Z2199,Z2199⟩,⟨(R Z2967 u60 60),(R Z5858 u56 56),(R Z2967 u60 60),(R Z2967 u60 60)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z3261 u128 128),Z6094,(R u1 Z40 1)⟩,⟨Z923,Z4231,Z923,Z923⟩,⟨(R u29 Z1566 29),(R (R Z5084 u20 20) u56 56),(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R u109 Z2361 109),Z5515,(R u109 Z2361 109),(R u109 Z2361 109)⟩⟩,⟨⟨Z244,Z3546,Z6370,Z244⟩,⟨Z1120,(R Z4439 u103 103),Z1120,Z1120⟩,⟨(R (R u100 Z1868 100) u116 116),Z5192,(R (R u100 Z1868 100) u116 116),(R (R u100 Z1868 100) u116 116)⟩,⟨(R u49 Z2531 49),Z5633,(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨Z478,Z3735,(R Z6546 u116 116),Z478⟩,⟨Z1326,(R Z4910 u12 12),Z1326,Z1326⟩,⟨Z2083,Z5302,Z2083,Z2083⟩,⟨Z2778,Z5746,Z2778,Z2778⟩⟩,⟨⟨(R u45 (R u29 Z628 29) 45),(R Z4067 u12 12),Z6987,(R u45 (R u29 Z628 29) 45)⟩,⟨(R u124 Z1443 124),(R Z4985 u12 12),(R u124 Z1443 124),(R u124 Z1443 124)⟩,⟨Z2233,(R (R Z5408 u20 20) u56 56),Z2233,Z2233⟩,⟨Z2991,Z5954,Z2991,Z2991⟩⟩⟩,⟨⟨⟨Z88,Z3335,Z6142,Z88⟩,⟨Z967,(R (R Z4282 u20 20) u103 103),Z967,Z967⟩,⟨(R u64 Z1621 64),Z5108,(R u64 Z1621 64),(R u64 Z1621 64)⟩,⟨(R u45 Z2398 45),Z5536,(R u45 Z2398 45),(R u45 Z2398 45)⟩⟩,⟨⟨(R u72 Z285 72),Z3594,(R Z6426 u116 116),(R u72 Z285 72)⟩,⟨Z1154,Z4520,Z1154,Z1154⟩,⟨Z1943,Z5220,Z1943,Z1943⟩,⟨(R u49 Z2589 49),Z5658,(R u49 Z2589 49),(R u49 Z2589 49)⟩⟩,⟨⟨Z510,Z3795,Z6584,Z510⟩,⟨Z1355,(R (R Z4929 u12 12) u103 103),Z1355,Z1355⟩,⟨Z2145,(R Z5326 u20 20),Z2145,Z2145⟩,⟨(R Z2809 u56 56),Z5806,(R Z2809 u56 56),(R Z2809 u56 56)⟩⟩,⟨⟨(R u80 Z712 80),(R Z4095 u12 12),(R Z7501 u88 88),(R u80 Z712 80)⟩,⟨(R u29 Z1476 29),(R Z5005 u12 12),(R u29 Z1476 29),(R u29 Z1476 29)⟩,⟨(R u124 (R u100 Z2276 100) 124),(R Z5435 u103 103),(R u124 (R u100 Z2276 100) 124),(R u124 (R u100 Z2276 100) 124)⟩,⟨(R u124 Z3033 124),Z5990,(R u124 Z3033 124),(R u124 Z3033 124)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3430,Z6204,(R u65 Z126 65)⟩,⟨Z1023,Z4313,Z1023,Z1023⟩,⟨Z1730,Z5132,Z1730,Z1730⟩,⟨(R u49 Z2490 49),Z5570,(R u49 Z2490 49),(R u49 Z2490 49)⟩⟩,⟨⟨(R Z325 u8 8),Z3641,(R Z6464 u88 88),(R Z325 u8 8)⟩,⟨(R Z1196 u88 88),Z4599,(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨Z1973,Z5245,Z1973,Z1973⟩,⟨Z2681,(R Z5694 u56 56),Z2681,Z2681⟩⟩,⟨⟨Z551,Z3856,(R Z6630 u116 116),Z551⟩,⟨Z1376,(R (R Z4947 u12 12) u20 20),Z1376,Z1376⟩,⟨Z2178,(R (R Z5348 u20 20) u56 56),Z2178,Z2178⟩,⟨(R (R Z2889 u88 88) u116 116),(R Z5830 u103 103),(R (R Z2889 u88 88) u116 116),(R (R Z2889 u88 88) u116 116)⟩⟩,⟨⟨(R u80 Z807 80),(R Z4119 u12 12),Z7625,(R u80 Z807 80)⟩,⟨(R u93 Z1497 93),(R (R (R Z5032 u12 12) u56 56) u103 103),(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u45 Z2307 45),(R Z5460 u56 56),(R u45 Z2307 45),(R u45 Z2307 45)⟩,⟨(R (R u124 Z3101 124) u128 128),Z6022,(R (R u124 Z3101 124) u128 128),(R (R u124 Z3101 124) u128 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z3206 u128 128),Z6070,(R u65 Z27 65)⟩,⟨(R u113 (R u65 Z875 65) 113),Z4183,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u93 Z1533 93),Z5060,(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u45 Z2332 45),Z5498,(R u45 Z2332 45),(R u45 Z2332 45)⟩⟩,⟨⟨(R u72 Z184 72),Z3501,(R Z6270 u116 116),(R u72 Z184 72)⟩,⟨Z1098,Z4388,Z1098,Z1098⟩,⟨(R u100 Z1846 100),(R Z5174 u56 56),(R u100 Z1846 100),(R u100 Z1846 100)⟩,⟨(R u113 Z2516 113),Z5607,(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨Z406,Z3712,(R Z6512 u116 116),Z406⟩,⟨(R u93 Z1292 93),Z4703,(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨Z2032,(R Z5281 u56 56),Z2032,Z2032⟩,⟨Z2763,(R Z5731 u103 103),Z2763,Z2763⟩⟩,⟨⟨Z601,Z3889,Z6680,Z601⟩,⟨Z1408,(R (R Z4971 u12 12) u103 103),Z1408,Z1408⟩,⟨Z2206,(R Z5389 u20 20),Z2206,Z2206⟩,⟨(R u124 Z2975 124),(R Z5865 u56 56),(R u124 Z2975 124),(R u124 Z2975 124)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R u64 Z3274 64),Z6114,(R u1 Z44 1)⟩,⟨Z927,(R Z4254 u20 20),Z927,Z927⟩,⟨(R u93 Z1580 93),Z5093,(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u109 Z2365 109),Z5520,(R u109 Z2365 109),(R u109 Z2365 109)⟩⟩,⟨⟨Z265,Z3563,Z6382,Z265⟩,⟨Z1139,(R Z4455 u56 56),Z1139,Z1139⟩,⟨(R u45 Z1886 45),(R Z5199 u20 20),(R u45 Z1886 45),(R u45 Z1886 45)⟩,⟨(R u113 Z2555 113),Z5641,(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨Z492,Z3741,Z6554,Z492⟩,⟨Z1330,(R Z4915 u12 12),Z1330,Z1330⟩,⟨(R u109 Z2110 109),(R Z5308 u56 56),(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨Z2782,(R Z5790 u103 103),Z2782,Z2782⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),(R Z4074 u12 12),(R Z7111 u88 88),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u124 Z1448 124),(R Z4990 u12 12),(R u124 Z1448 124),(R u124 Z1448 124)⟩,⟨Z2238,(R (R Z5414 u20 20) u56 56),Z2238,Z2238⟩,⟨Z3015,Z5962,Z3015,Z3015⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3352,Z6154,(R u1 Z92 1)⟩,⟨Z971,(R Z4295 u20 20),Z971,Z971⟩,⟨(R u80 Z1644 80),Z5113,(R u80 Z1644 80),(R u80 Z1644 80)⟩,⟨(R u109 Z2420 109),Z5541,(R u109 Z2420 109),(R u109 Z2420 109)⟩⟩,⟨⟨(R u72 Z289 72),Z3613,Z6434,(R u72 Z289 72)⟩,⟨Z1161,Z4531,Z1161,Z1161⟩,⟨Z1949,Z5228,Z1949,Z1949⟩,⟨(R u113 Z2613 113),(R Z5672 u103 103),(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨Z525,Z3806,Z6594,Z525⟩,⟨Z1359,(R (R Z4933 u12 12) u56 56),Z1359,Z1359⟩,⟨Z2152,(R (R Z5332 u20 20) u103 103),Z2152,Z2152⟩,⟨Z2820,(R Z5812 u56 56),Z2820,Z2820⟩⟩,⟨⟨Z724,(R Z4100 u12 12),Z7523,Z724⟩,⟨(R u93 Z1485 93),(R Z5010 u12 12),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u124 Z2280 124),(R Z5439 u56 56),(R u124 Z2280 124),(R u124 Z2280 124)⟩,⟨Z3038,Z5998,Z3038,Z3038⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3455,(R Z6212 u116 116),(R u65 Z130 65)⟩,⟨(R (R Z1038 u88 88) u116 116),Z4327,(R (R Z1038 u88 88) u116 116),(R (R Z1038 u88 88) u116 116)⟩,⟨(R Z1736 u36 36),(R Z5140 u103 103),(R Z1736 u36 36),(R Z1736 u36 36)⟩,⟨(R u49 Z2494 49),Z5576,(R u49 Z2494 49),(R u49 Z2494 49)⟩⟩,⟨⟨(R u72 Z332 72),Z3647,(R (R Z6472 u88 88) u116 116),(R u72 Z332 72)⟩,⟨Z1203,(R Z4623 u103 103),Z1203,Z1203⟩,⟨Z1978,Z5252,Z1978,Z1978⟩,⟨(R u113 Z2713 113),Z5701,(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨Z557,Z3868,Z6638,Z557⟩,⟨Z1383,(R Z4952 u12 12),Z1383,Z1383⟩,⟨Z2183,(R Z5358 u20 20),Z2183,Z2183⟩,⟨Z2893,(R Z5837 u103 103),Z2893,Z2893⟩⟩,⟨⟨(R u80 (R u72 Z812 72) 80),Z4131,Z7688,(R u80 (R u72 Z812 72) 80)⟩,⟨(R u29 Z1501 29),(R Z5037 u12 12),(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u109 Z2315 109),Z5474,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z3105,Z6034,Z3105,Z3105⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R u109 (R u93 Z3141 93) 109),Z6046,(R u1 Z6 1)⟩,⟨(R u80 (R u72 Z820 72) 80),Z4136,Z7769,(R u80 (R u72 Z820 72) 80)⟩,⟨(R u29 Z1506 29),(R (R Z5043 u12 12) u56 56),(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u109 Z2320 109),(R Z5482 u103 103),(R u109 Z2320 109),(R u109 Z2320 109)⟩⟩,⟨⟨(R (R (R Z165 u12 12) u20 20) u36 36),Z3463,Z6224,(R (R (R Z165 u12 12) u20 20) u36 36)⟩,⟨(R u29 Z1057 29),Z4343,(R u29 Z1057 29),(R u29 Z1057 29)⟩,⟨Z1755,Z5146,Z1755,Z1755⟩,⟨(R u49 Z2505 49),(R Z5583 u56 56),(R u49 Z2505 49),(R u49 Z2505 49)⟩⟩,⟨⟨(R u72 Z380 72),Z3675,(R Z6482 u88 88),(R u72 Z380 72)⟩,⟨(R (R (R Z1226 u8 8) u20 20) u56 56),Z4651,(R (R (R Z1226 u8 8) u20 20) u56 56),(R (R (R Z1226 u8 8) u20 20) u56 56)⟩,⟨Z1984,(R Z5260 u103 103),Z1984,Z1984⟩,⟨Z2734,Z5718,Z2734,Z2734⟩⟩,⟨⟨Z563,Z3878,(R Z6654 u116 116),Z563⟩,⟨Z1391,(R (R Z4958 u12 12) u103 103),Z1391,Z1391⟩,⟨Z2188,(R (R Z5365 u20 20) u103 103),Z2188,Z2188⟩,⟨(R u113 Z2934 113),Z5846,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R u64 Z3216 64),(R Z6080 u116 116),(R u65 Z32 65)⟩,⟨(R Z904 u20 20),Z4197,(R Z904 u20 20),(R Z904 u20 20)⟩,⟨Z1553,Z5067,Z1553,Z1553⟩,⟨(R u45 Z2337 45),(R Z5505 u56 56),(R u45 Z2337 45),(R u45 Z2337 45)⟩⟩,⟨⟨(R u1 Z200 1),Z3528,Z6278,(R u1 Z200 1)⟩,⟨Z1109,Z4403,Z1109,Z1109⟩,⟨(R u100 Z1855 100),Z5181,(R u100 Z1855 100),(R u100 Z1855 100)⟩,⟨(R u49 Z2523 49),(R Z5621 u56 56),(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨(R u65 Z446 65),Z3724,Z6534,(R u65 Z446 65)⟩,⟨Z1309,Z4731,Z1309,Z1309⟩,⟨Z2070,(R Z5290 u103 103),Z2070,Z2070⟩,⟨Z2771,Z5737,Z2771,Z2771⟩⟩,⟨⟨Z606,(R Z4052 u12 12),Z6696,Z606⟩,⟨Z1413,(R Z4977 u12 12),Z1413,Z1413⟩,⟨Z2215,(R (R Z5399 u20 20) u56 56),Z2215,Z2215⟩,⟨(R u124 Z2984 124),Z5879,(R u124 Z2984 124),(R u124 Z2984 124)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3319,(R Z6124 u88 88),(R u65 Z65 65)⟩,⟨Z934,(R Z4265 u20 20),Z934,Z934⟩,⟨(R u93 Z1591 93),(R Z5098 u56 56),(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u45 Z2385 45),Z5526,(R u45 Z2385 45),(R u45 Z2385 45)⟩⟩,⟨⟨(R Z270 u8 8),Z3572,Z6412,(R Z270 u8 8)⟩,⟨(R Z1145 u88 88),Z4491,(R Z1145 u88 88),(R Z1145 u88 88)⟩,⟨Z1925,Z5211,Z1925,Z1925⟩,⟨(R u49 Z2576 49),(R Z5648 u56 56),(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨Z502,Z3763,Z6570,Z502⟩,⟨Z1347,(R (R Z4921 u12 12) u20 20),Z1347,Z1347⟩,⟨(R u109 Z2128 109),(R Z5318 u20 20),(R u109 Z2128 109),(R u109 Z2128 109)⟩,⟨Z2787,Z5797,Z2787,Z2787⟩⟩,⟨⟨(R Z692 u16 16),(R Z4079 u12 12),Z7257,(R Z692 u16 16)⟩,⟨(R u124 Z1454 124),(R Z4996 u12 12),(R u124 Z1454 124),(R u124 Z1454 124)⟩,⟨Z2243,(R Z5423 u103 103),Z2243,Z2243⟩,⟨(R Z3023 u60 60),Z5974,(R Z3023 u60 60),(R Z3023 u60 60)⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3373,(R Z6186 u88 88),(R u1 Z103 1)⟩,⟨Z983,(R (R Z4300 u20 20) u56 56),Z983,Z983⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5121,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u64 Z2447 64),(R Z5555 u56 56),(R u64 Z2447 64),(R u64 Z2447 64)⟩⟩,⟨⟨Z300,Z3619,(R Z6450 u88 88),Z300⟩,⟨Z1174,Z4547,Z1174,Z1174⟩,⟨Z1963,Z5234,Z1963,Z1963⟩,⟨(R Z2626 u116 116),(R Z5681 u103 103),(R Z2626 u116 116),(R Z2626 u116 116)⟩⟩,⟨⟨(R Z536 u12 12),Z3818,Z6612,(R Z536 u12 12)⟩,⟨Z1366,(R (R Z4939 u12 12) u20 20),Z1366,Z1366⟩,⟨Z2159,(R Z5338 u20 20),Z2159,Z2159⟩,⟨(R Z2836 u103 103),(R (R Z5819 u56 56) u103 103),(R Z2836 u103 103),(R Z2836 u103 103)⟩⟩,⟨⟨(R Z748 u16 16),(R (R Z4107 u12 12) u56 56),Z7542,(R Z748 u16 16)⟩,⟨(R u93 Z1490 93),(R Z5024 u12 12),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u124 (R u100 Z2285 100) 124),Z5449,(R u124 (R u100 Z2285 100) 124),(R u124 (R u100 Z2285 100) 124)⟩,⟨Z3051,(R Z6008 u116 116),Z3051,Z3051⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3158,(R Z6056 u88 88),(R u65 Z20 65)⟩,⟨Z830,Z4156,(R Z7835 u116 116),Z830⟩,⟨(R u29 Z1510 29),(R Z5049 u12 12),(R u29 Z1510 29),(R u29 Z1510 29)⟩,⟨(R u109 Z2324 109),Z5488,(R u109 Z2324 109),(R u109 Z2324 109)⟩⟩,⟨⟨(R u100 (R u72 Z174 72) 100),Z3488,Z6244,(R u100 (R u72 Z174 72) 100)⟩,⟨(R u93 Z1077 93),(R Z4356 u56 56),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨(R Z1786 u36 36),(R Z5161 u56 56),(R Z1786 u36 36),(R Z1786 u36 36)⟩,⟨(R u113 Z2509 113),(R Z5594 u56 56),(R u113 Z2509 113),(R u113 Z2509 113)⟩⟩,⟨⟨(R u72 Z386 72),Z3688,Z6496,(R u72 Z386 72)⟩,⟨(R u29 Z1260 29),Z4667,(R u29 Z1260 29),(R u29 Z1260 29)⟩,⟨Z1995,(R Z5264 u56 56),Z1995,Z1995⟩,⟨Z2754,Z5723,Z2754,Z2754⟩⟩,⟨⟨Z594,Z3882,(R Z6662 u116 116),Z594⟩,⟨Z1400,(R (R Z4962 u12 12) u56 56),Z1400,Z1400⟩,⟨Z2193,(R (R Z5369 u20 20) u56 56),Z2193,Z2193⟩,⟨Z2953,(R Z5853 u56 56),Z2953,Z2953⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z3258 u128 128),Z6088,(R u1 Z37 1)⟩,⟨Z920,Z4211,Z920,Z920⟩,⟨(R u29 Z1557 29),(R Z5074 u20 20),(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R u109 Z2357 109),Z5512,(R u109 Z2357 109),(R u109 Z2357 109)⟩⟩,⟨⟨(R u65 Z227 65),Z3540,Z6366,(R u65 Z227 65)⟩,⟨Z1116,Z4423,Z1116,Z1116⟩,⟨(R (R u100 Z1865 100) u116 116),Z5186,(R (R u100 Z1865 100) u116 116),(R (R u100 Z1865 100) u116 116)⟩,⟨(R u49 Z2528 49),(R Z5627 u103 103),(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨Z465,Z3730,Z6540,Z465⟩,⟨Z1319,(R Z4907 u12 12),Z1319,Z1319⟩,⟨(R u100 (R u72 Z2074 72) 100),Z5298,(R u100 (R u72 Z2074 72) 100),(R u100 (R u72 Z2074 72) 100)⟩,⟨Z2775,Z5742,Z2775,Z2775⟩⟩,⟨⟨Z611,(R (R Z4058 u12 12) u20 20),Z6948,Z611⟩,⟨(R (R (R Z1439 u12 12) u20 20) u60 60),(R Z4982 u12 12),(R (R (R Z1439 u12 12) u20 20) u60 60),(R (R (R Z1439 u12 12) u20 20) u60 60)⟩,⟨Z2229,(R (R Z5404 u20 20) u56 56),Z2229,Z2229⟩,⟨(R u124 Z2988 124),Z5935,(R u124 Z2988 124),(R u124 Z2988 124)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3325,Z6136,(R u65 Z69 65)⟩,⟨(R Z958 u20 20),(R Z4278 u20 20),(R Z958 u20 20),(R Z958 u20 20)⟩,⟨(R u93 Z1595 93),Z5104,(R u93 Z1595 93),(R u93 Z1595 93)⟩,⟨(R u45 Z2395 45),Z5533,(R u45 Z2395 45),(R u45 Z2395 45)⟩⟩,⟨⟨(R u72 Z277 72),Z3585,Z6420,(R u72 Z277 72)⟩,⟨Z1151,Z4507,Z1151,Z1151⟩,⟨Z1937,Z5216,Z1937,Z1937⟩,⟨(R u49 Z2586 49),(R Z5655 u103 103),(R u49 Z2586 49),(R u49 Z2586 49)⟩⟩,⟨⟨Z507,Z3773,(R Z6579 u116 116),Z507⟩,⟨Z1351,(R Z4925 u12 12),Z1351,Z1351⟩,⟨Z2139,(R Z5322 u20 20),Z2139,Z2139⟩,⟨Z2805,Z5802,Z2805,Z2805⟩⟩,⟨⟨(R u80 Z708 80),(R (R Z4090 u12 12) u103 103),(R Z7332 u88 88),(R u80 Z708 80)⟩,⟨(R u124 Z1459 124),(R Z5001 u12 12),(R u124 Z1459 124),(R u124 Z1459 124)⟩,⟨(R u124 Z2271 124),(R Z5427 u56 56),(R u124 Z2271 124),(R u124 Z2271 124)⟩,⟨(R u124 Z3030 124),(R Z5984 u88 88),(R u124 Z3030 124),(R u124 Z3030 124)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3385,Z6199,(R u65 Z117 65)⟩,⟨Z988,(R Z4310 u20 20),Z988,Z988⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5129,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u80 Z2474 80),Z5566,(R u80 Z2474 80),(R u80 Z2474 80)⟩⟩,⟨⟨Z320,Z3635,(R Z6460 u88 88),Z320⟩,⟨Z1192,(R Z4590 u103 103),Z1192,Z1192⟩,⟨Z1969,Z5241,Z1969,Z1969⟩,⟨(R (R (R Z2652 u20 20) u36 36) u60 60),Z5688,(R (R (R Z2652 u20 20) u36 36) u60 60),(R (R (R Z2652 u20 20) u36 36) u60 60)⟩⟩,⟨⟨Z547,Z3850,Z6620,Z547⟩,⟨Z1370,(R (R (R Z4944 u12 12) u20 20) u103 103),Z1370,Z1370⟩,⟨Z2173,(R (R Z5344 u20 20) u103 103),Z2173,Z2173⟩,⟨Z2869,(R Z5826 u103 103),Z2869,Z2869⟩⟩,⟨⟨Z776,(R Z4115 u12 12),(R Z7571 u88 88),Z776⟩,⟨(R u93 Z1494 93),(R (R Z5029 u12 12) u103 103),(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u45 Z2300 45),Z5457,(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨(R u124 Z3094 124),Z6016,(R u124 Z3094 124),(R u124 Z3094 124)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3183,Z6064,(R u65 Z24 65)⟩,⟨(R u49 (R u1 Z850 1) 49),Z4167,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u93 Z1530 93),(R Z5056 u12 12),(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨Z2329,Z5494,Z2329,Z2329⟩⟩,⟨⟨(R u100 (R u72 Z180 72) 100),Z3496,Z6260,(R u100 (R u72 Z180 72) 100)⟩,⟨Z1091,Z4379,Z1091,Z1091⟩,⟨(R u100 Z1800 100),(R (R Z5168 u56 56) u103 103),(R u100 Z1800 100),(R u100 Z1800 100)⟩,⟨(R u113 Z2513 113),Z5603,(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨(R u80 (R u72 Z394 72) 80),Z3707,Z6507,(R u80 (R u72 Z394 72) 80)⟩,⟨(R u93 Z1281 93),Z4687,(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z2001,Z5278,Z2001,Z2001⟩,⟨(R Z2758 u56 56),(R Z5727 u103 103),(R Z2758 u56 56),(R Z2758 u56 56)⟩⟩,⟨⟨(R u80 Z598 80),Z3886,Z6674,(R u80 Z598 80)⟩,⟨Z1404,(R Z4967 u12 12),Z1404,Z1404⟩,⟨Z2203,(R Z5385 u20 20),Z2203,Z2203⟩,⟨(R Z2968 u60 60),(R Z5859 u56 56),(R Z2968 u60 60),(R Z2968 u60 60)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3263,Z6096,(R u1 Z41 1)⟩,⟨Z924,Z4235,Z924,Z924⟩,⟨(R u29 Z1567 29),(R Z5086 u20 20),(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u109 Z2362 109),Z5516,(R u109 Z2362 109),(R u109 Z2362 109)⟩⟩,⟨⟨Z247,Z3547,Z6371,Z247⟩,⟨Z1127,Z4443,Z1127,Z1127⟩,⟨(R (R u100 Z1869 100) u116 116),(R Z5193 u20 20),(R (R u100 Z1869 100) u116 116),(R (R u100 Z1869 100) u116 116)⟩,⟨(R u49 Z2532 49),(R Z5634 u56 56),(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨Z488,Z3737,(R Z6548 u116 116),Z488⟩,⟨Z1327,(R Z4912 u12 12),Z1327,Z1327⟩,⟨(R u45 Z2084 45),(R Z5303 u56 56),(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨Z2779,(R Z5748 u56 56),Z2779,Z2779⟩⟩,⟨⟨(R u45 (R u29 Z634 29) 45),(R Z4070 u12 12),Z7029,(R u45 (R u29 Z634 29) 45)⟩,⟨Z1444,(R Z4986 u12 12),Z1444,Z1444⟩,⟨Z2235,(R Z5410 u20 20),Z2235,Z2235⟩,⟨Z2997,Z5956,Z2997,Z2997⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3337,(R Z6146 u116 116),(R u1 Z89 1)⟩,⟨Z968,(R (R Z4284 u20 20) u103 103),Z968,Z968⟩,⟨(R u64 Z1624 64),Z5109,(R u64 Z1624 64),(R u64 Z1624 64)⟩,⟨(R u109 Z2409 109),Z5537,(R u109 Z2409 109),(R u109 Z2409 109)⟩⟩,⟨⟨(R u72 Z286 72),Z3595,(R Z6428 u116 116),(R u72 Z286 72)⟩,⟨Z1155,(R Z4523 u103 103),Z1155,Z1155⟩,⟨Z1945,Z5222,Z1945,Z1945⟩,⟨(R u49 Z2590 49),(R Z5659 u56 56),(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨Z511,Z3797,Z6586,Z511⟩,⟨Z1356,(R Z4930 u12 12),Z1356,Z1356⟩,⟨Z2146,(R Z5328 u20 20),Z2146,Z2146⟩,⟨Z2815,(R Z5807 u56 56),Z2815,Z2815⟩⟩,⟨⟨(R u80 Z713 80),(R Z4096 u12 12),(R Z7504 u88 88),(R u80 Z713 80)⟩,⟨(R u29 Z1477 29),(R Z5006 u12 12),(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u100 Z2277 100),Z5436,(R u100 Z2277 100),(R u100 Z2277 100)⟩,⟨(R u124 Z3034 124),Z5992,(R u124 Z3034 124),(R u124 Z3034 124)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3451,Z6208,(R u65 Z127 65)⟩,⟨Z1029,Z4314,Z1029,Z1029⟩,⟨(R Z1733 u36 36),Z5133,(R Z1733 u36 36),(R Z1733 u36 36)⟩,⟨(R u49 Z2491 49),Z5572,(R u49 Z2491 49),(R u49 Z2491 49)⟩⟩,⟨⟨(R u72 Z328 72),Z3642,(R Z6466 u88 88),(R u72 Z328 72)⟩,⟨(R Z1197 u88 88),Z4603,(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨Z1974,Z5247,Z1974,Z1974⟩,⟨(R u49 Z2682 49),Z5696,(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨Z554,Z3857,(R Z6632 u116 116),Z554⟩,⟨Z1380,(R (R (R Z4948 u12 12) u20 20) u56 56),Z1380,Z1380⟩,⟨Z2179,(R Z5351 u20 20),Z2179,Z2179⟩,⟨(R (R Z2890 u88 88) u128 128),(R Z5831 u103 103),(R (R Z2890 u88 88) u128 128),(R (R Z2890 u88 88) u128 128)⟩⟩,⟨⟨(R u80 (R u72 Z808 72) 80),(R Z4120 u12 12),(R Z7638 u88 88),(R u80 (R u72 Z808 72) 80)⟩,⟨(R u93 Z1498 93),(R (R Z5034 u12 12) u103 103),(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u45 Z2312 45),Z5462,(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨(R u124 (R Z3102 u116 116) 124),Z6024,(R u124 (R Z3102 u116 116) 124),(R u124 (R Z3102 u116 116) 124)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z3207 u128 128),Z6072,(R u65 Z28 65)⟩,⟨(R u113 (R u65 Z876 65) 113),Z4187,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u93 Z1534 93),Z5061,(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R u45 Z2333 45),(R Z5499 u56 56),(R u45 Z2333 45),(R u45 Z2333 45)⟩⟩,⟨⟨(R u100 (R u72 Z185 72) 100),Z3503,(R Z6271 u116 116),(R u100 (R u72 Z185 72) 100)⟩,⟨Z1101,(R Z4390 u103 103),Z1101,Z1101⟩,⟨(R u100 Z1848 100),Z5176,(R u100 Z1848 100),(R u100 Z1848 100)⟩,⟨(R u113 Z2517 113),(R Z5617 u103 103),(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨(R u1 Z408 1),Z3715,Z6514,(R u1 Z408 1)⟩,⟨(R u93 Z1293 93),Z4707,(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨(R (R (R Z2053 u8 8) u36 36) u56 56),Z5283,(R (R (R Z2053 u8 8) u36 36) u56 56),(R (R (R Z2053 u8 8) u36 36) u56 56)⟩,⟨Z2764,Z5732,Z2764,Z2764⟩⟩,⟨⟨(R u80 Z602 80),(R Z3911 u20 20),Z6682,(R u80 Z602 80)⟩,⟨Z1409,(R Z4972 u12 12),Z1409,Z1409⟩,⟨Z2209,(R (R Z5392 u20 20) u103 103),Z2209,Z2209⟩,⟨(R u124 Z2976 124),Z5868,(R u124 Z2976 124),(R u124 Z2976 124)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R u64 Z3280 64),Z6118,(R u1 Z45 1)⟩,⟨Z928,(R Z4256 u20 20),Z928,Z928⟩,⟨(R u93 Z1581 93),(R Z5094 u103 103),(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨Z2381,Z5521,Z2381,Z2381⟩⟩,⟨⟨Z266,Z3564,Z6386,Z266⟩,⟨Z1140,Z4463,Z1140,Z1140⟩,⟨(R u109 Z1905 109),(R Z5203 u20 20),(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨(R u113 Z2556 113),Z5642,(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨Z495,Z3756,Z6556,Z495⟩,⟨Z1332,(R Z4916 u12 12),Z1332,Z1332⟩,⟨(R u109 Z2115 109),(R Z5309 u56 56),(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨Z2783,(R Z5791 u103 103),Z2783,Z2783⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),(R Z4075 u12 12),Z7154,(R u109 (R u93 Z664 93) 109)⟩,⟨(R u124 Z1449 124),(R Z4991 u12 12),(R u124 Z1449 124),(R u124 Z1449 124)⟩,⟨Z2239,(R Z5417 u20 20),Z2239,Z2239⟩,⟨Z3017,Z5964,Z3017,Z3017⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3353,Z6156,(R u1 Z99 1)⟩,⟨Z972,(R Z4296 u20 20),Z972,Z972⟩,⟨(R (R Z1654 u88 88) u128 128),Z5116,(R (R Z1654 u88 88) u128 128),(R (R Z1654 u88 88) u128 128)⟩,⟨(R u109 Z2421 109),(R Z5551 u103 103),(R u109 Z2421 109),(R u109 Z2421 109)⟩⟩,⟨⟨Z291,Z3614,Z6436,Z291⟩,⟨Z1167,Z4535,Z1167,Z1167⟩,⟨Z1956,Z5229,Z1956,Z1956⟩,⟨(R u113 Z2614 113),Z5673,(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨Z528,Z3809,Z6604,Z528⟩,⟨Z1360,(R Z4935 u12 12),Z1360,Z1360⟩,⟨Z2154,(R Z5333 u20 20),Z2154,Z2154⟩,⟨Z2822,(R Z5813 u56 56),Z2822,Z2822⟩⟩,⟨⟨Z741,(R Z4101 u12 12),Z7531,Z741⟩,⟨(R u93 Z1486 93),(R Z5011 u12 12),(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨Z2281,Z5441,Z2281,Z2281⟩,⟨Z3041,Z6000,Z3041,Z3041⟩⟩⟩,⟨⟨⟨Z139,Z3456,Z6214,Z139⟩,⟨(R (R Z1040 u88 88) u116 116),Z4334,(R (R Z1040 u88 88) u116 116),(R (R Z1040 u88 88) u116 116)⟩,⟨(R u100 Z1749 100),Z5141,(R u100 Z1749 100),(R u100 Z1749 100)⟩,⟨(R u49 Z2497 49),(R Z5577 u56 56),(R u49 Z2497 49),(R u49 Z2497 49)⟩⟩,⟨⟨(R u72 Z334 72),Z3649,(R Z6474 u88 88),(R u72 Z334 72)⟩,⟨(R (R Z1222 u8 8) u20 20),(R Z4627 u103 103),(R (R Z1222 u8 8) u20 20),(R (R Z1222 u8 8) u20 20)⟩,⟨Z1980,Z5253,Z1980,Z1980⟩,⟨(R u113 Z2714 113),(R Z5703 u56 56),(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨Z559,Z3873,Z6640,Z559⟩,⟨Z1384,(R Z4953 u12 12),Z1384,Z1384⟩,⟨Z2184,(R (R Z5359 u20 20) u56 56),Z2184,Z2184⟩,⟨(R u49 Z2895 49),Z5838,(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨(R u80 (R u72 Z814 72) 80),Z4132,Z7733,(R u80 (R u72 Z814 72) 80)⟩,⟨(R u29 Z1502 29),(R (R Z5038 u12 12) u56 56),(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u109 Z2316 109),Z5476,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨(R u45 (R u29 Z3115 29) 45),Z6035,(R u45 (R u29 Z3115 29) 45),(R u45 (R u29 Z3115 29) 45)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),(R u109 (R u93 Z3147 93) 109),Z6050,(R u1 Z11 1)⟩,⟨(R u80 (R u72 Z821 72) 80),Z4143,Z7789,(R u80 (R u72 Z821 72) 80)⟩,⟨(R u29 Z1507 29),(R Z5045 u12 12),(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u109 Z2321 109),(R Z5483 u103 103),(R u109 Z2321 109),(R u109 Z2321 109)⟩⟩,⟨⟨(R (R (R (R Z166 u8 8) u12 12) u20 20) u36 36),Z3464,Z6228,(R (R (R (R Z166 u8 8) u12 12) u20 20) u36 36)⟩,⟨(R u29 Z1062 29),Z4347,(R u29 Z1062 29),(R u29 Z1062 29)⟩,⟨Z1756,Z5147,Z1756,Z1756⟩,⟨(R u113 Z2506 113),Z5586,(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨(R u80 (R u72 Z381 72) 80),Z3680,(R Z6484 u88 88),(R u80 (R u72 Z381 72) 80)⟩,⟨(R (R (R Z1227 u8 8) u20 20) u56 56),Z4652,(R (R (R Z1227 u8 8) u20 20) u56 56),(R (R (R Z1227 u8 8) u20 20) u56 56)⟩,⟨Z1985,Z5261,Z1985,Z1985⟩,⟨Z2742,Z5719,Z2742,Z2742⟩⟩,⟨⟨Z564,Z3879,(R Z6656 u116 116),Z564⟩,⟨Z1394,(R Z4959 u12 12),Z1394,Z1394⟩,⟨Z2189,(R Z5366 u20 20),Z2189,Z2189⟩,⟨(R u113 Z2939 113),(R Z5848 u56 56),(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3228,Z6082,(R u65 Z34 65)⟩,⟨(R Z906 u20 20),Z4199,(R Z906 u20 20),(R Z906 u20 20)⟩,⟨(R u29 Z1554 29),Z5068,(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u45 Z2338 45),Z5508,(R u45 Z2338 45),(R u45 Z2338 45)⟩⟩,⟨⟨(R u1 Z201 1),Z3531,Z6350,(R u1 Z201 1)⟩,⟨Z1111,(R Z4407 u56 56),Z1111,Z1111⟩,⟨(R u100 Z1857 100),Z5182,(R u100 Z1857 100),(R u100 Z1857 100)⟩,⟨(R u49 Z2524 49),Z5623,(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨(R u65 Z447 65),Z3725,Z6535,(R u65 Z447 65)⟩,⟨Z1310,(R Z4904 u12 12),Z1310,Z1310⟩,⟨(R u72 Z2071 72),Z5293,(R u72 Z2071 72),(R u72 Z2071 72)⟩,⟨Z2772,Z5738,Z2772,Z2772⟩⟩,⟨⟨Z607,(R Z4054 u12 12),Z6704,Z607⟩,⟨Z1414,(R Z4978 u12 12),Z1414,Z1414⟩,⟨Z2223,(R Z5401 u20 20),Z2223,Z2223⟩,⟨(R u124 Z2985 124),(R Z5907 u88 88),(R u124 Z2985 124),(R u124 Z2985 124)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3320,Z6130,(R u65 Z66 65)⟩,⟨Z936,(R Z4266 u20 20),Z936,Z936⟩,⟨(R u93 Z1592 93),Z5100,(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R u45 Z2386 45),Z5527,(R u45 Z2386 45),(R u45 Z2386 45)⟩⟩,⟨⟨(R Z273 u8 8),Z3574,Z6414,(R Z273 u8 8)⟩,⟨(R Z1147 u88 88),Z4495,(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨Z1930,Z5213,Z1930,Z1930⟩,⟨(R u49 Z2577 49),(R Z5649 u56 56),(R u49 Z2577 49),(R u49 Z2577 49)⟩⟩,⟨⟨Z503,Z3764,Z6572,Z503⟩,⟨Z1348,(R Z4922 u12 12),Z1348,Z1348⟩,⟨Z2133,(R (R Z5319 u20 20) u103 103),Z2133,Z2133⟩,⟨Z2801,(R Z5798 u56 56),Z2801,Z2801⟩⟩,⟨⟨(R Z694 u16 16),(R Z4080 u12 12),Z7258,(R Z694 u16 16)⟩,⟨(R u124 Z1455 124),(R Z4997 u12 12),(R u124 Z1455 124),(R u124 Z1455 124)⟩,⟨(R (R (R Z2266 u12 12) u36 36) u60 60),Z5424,(R (R (R Z2266 u12 12) u36 36) u60 60),(R (R (R Z2266 u12 12) u36 36) u60 60)⟩,⟨(R u124 Z3026 124),Z5978,(R u124 Z3026 124),(R u124 Z3026 124)⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3375,(R Z6188 u88 88),(R u1 Z104 1)⟩,⟨Z984,(R Z4306 u20 20),Z984,Z984⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5122,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u64 Z2452 64),Z5557,(R u64 Z2452 64),(R u64 Z2452 64)⟩⟩,⟨⟨Z314,Z3620,(R Z6454 u88 88),Z314⟩,⟨Z1186,Z4548,Z1186,Z1186⟩,⟨Z1966,Z5236,Z1966,Z1966⟩,⟨(R (R (R Z2649 u36 36) u56 56) u60 60),(R Z5682 u103 103),(R (R (R Z2649 u36 36) u56 56) u60 60),(R (R (R Z2649 u36 36) u56 56) u60 60)⟩⟩,⟨⟨Z541,Z3823,Z6614,Z541⟩,⟨Z1367,(R (R Z4940 u12 12) u20 20),Z1367,Z1367⟩,⟨Z2161,(R Z5339 u20 20),Z2161,Z2161⟩,⟨(R Z2837 u103 103),(R Z5821 u103 103),(R Z2837 u103 103),(R Z2837 u103 103)⟩⟩,⟨⟨Z750,(R (R Z4108 u12 12) u56 56),Z7543,Z750⟩,⟨(R u93 Z1491 93),(R (R Z5025 u12 12) u56 56),(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u124 Z2287 124),(R Z5450 u56 56),(R u124 Z2287 124),(R u124 Z2287 124)⟩,⟨(R u124 Z3081 124),Z6010,(R u124 Z3081 124),(R u124 Z3081 124)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R u64 Z3169 64),Z6058,(R u65 Z21 65)⟩,⟨(R u49 (R u1 Z840 1) 49),(R Z4159 u103 103),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1526,(R Z5050 u12 12),Z1526,Z1526⟩,⟨(R u109 Z2325 109),Z5489,(R u109 Z2325 109),(R u109 Z2325 109)⟩⟩,⟨⟨Z175,Z3489,(R Z6246 u88 88),Z175⟩,⟨(R u93 Z1082 93),Z4367,(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨(R Z1788 u36 36),Z5163,(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨(R u113 Z2510 113),Z5599,(R u113 Z2510 113),(R u113 Z2510 113)⟩⟩,⟨⟨(R u80 (R u72 Z388 72) 80),Z3689,Z6500,(R u80 (R u72 Z388 72) 80)⟩,⟨(R u29 Z1261 29),Z4671,(R u29 Z1261 29),(R u29 Z1261 29)⟩,⟨Z1996,Z5266,Z1996,Z1996⟩,⟨(R Z2755 u56 56),Z5724,(R Z2755 u56 56),(R Z2755 u56 56)⟩⟩,⟨⟨Z595,Z3883,(R Z6664 u116 116),Z595⟩,⟨Z1401,(R Z4964 u12 12),Z1401,Z1401⟩,⟨Z2197,(R Z5371 u20 20),Z2197,Z2197⟩,⟨Z2964,Z5855,Z2964,Z2964⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z3259 u128 128),Z6090,(R u1 Z38 1)⟩,⟨Z921,(R Z4223 u103 103),Z921,Z921⟩,⟨(R u29 Z1564 29),(R Z5077 u20 20),(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u109 Z2358 109),(R Z5513 u103 103),(R u109 Z2358 109),(R u109 Z2358 109)⟩⟩,⟨⟨(R u65 Z232 65),Z3542,Z6368,(R u65 Z232 65)⟩,⟨Z1117,Z4427,Z1117,Z1117⟩,⟨(R u100 Z1866 100),(R Z5188 u56 56),(R u100 Z1866 100),(R u100 Z1866 100)⟩,⟨(R u49 Z2529 49),(R (R Z5628 u56 56) u103 103),(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨Z469,Z3732,Z6542,Z469⟩,⟨Z1321,(R Z4908 u12 12),Z1321,Z1321⟩,⟨(R u100 (R u72 Z2075 72) 100),(R Z5299 u56 56),(R u100 (R u72 Z2075 72) 100),(R u100 (R u72 Z2075 72) 100)⟩,⟨Z2776,(R Z5743 u56 56),Z2776,Z2776⟩⟩,⟨⟨Z615,(R (R Z4060 u12 12) u20 20),Z6951,Z615⟩,⟨Z1440,(R (R Z4983 u12 12) u103 103),Z1440,Z1440⟩,⟨Z2230,(R Z5406 u20 20),Z2230,Z2230⟩,⟨Z2989,Z5938,Z2989,Z2989⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3328,Z6138,(R u65 Z70 65)⟩,⟨(R Z959 u20 20),(R Z4280 u20 20),(R Z959 u20 20),(R Z959 u20 20)⟩,⟨Z1604,Z5106,Z1604,Z1604⟩,⟨(R u45 Z2396 45),(R Z5534 u103 103),(R u45 Z2396 45),(R u45 Z2396 45)⟩⟩,⟨⟨Z282,Z3589,Z6422,Z282⟩,⟨Z1152,Z4511,Z1152,Z1152⟩,⟨Z1940,Z5217,Z1940,Z1940⟩,⟨(R u49 Z2587 49),Z5656,(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨Z508,Z3793,(R Z6580 u116 116),Z508⟩,⟨Z1353,(R Z4926 u12 12),Z1353,Z1353⟩,⟨Z2140,(R (R Z5323 u20 20) u56 56),Z2140,Z2140⟩,⟨Z2807,(R Z5803 u56 56),Z2807,Z2807⟩⟩,⟨⟨(R u80 Z709 80),(R (R Z4091 u12 12) u103 103),Z7390,(R u80 Z709 80)⟩,⟨Z1460,(R Z5003 u12 12),Z1460,Z1460⟩,⟨Z2272,Z5432,Z2272,Z2272⟩,⟨(R u124 Z3031 124),Z5986,(R u124 Z3031 124),(R u124 Z3031 124)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3422,Z6200,(R u65 Z118 65)⟩,⟨Z1017,(R Z4311 u20 20),Z1017,Z1017⟩,⟨Z1712,(R Z5130 u103 103),Z1712,Z1712⟩,⟨(R u80 Z2479 80),Z5567,(R u80 Z2479 80),(R u80 Z2479 80)⟩⟩,⟨⟨(R Z321 u8 8),Z3637,(R Z6462 u88 88),(R Z321 u8 8)⟩,⟨Z1193,(R Z4592 u103 103),Z1193,Z1193⟩,⟨Z1971,Z5242,Z1971,Z1971⟩,⟨(R (R (R (R Z2653 u20 20) u36 36) u56 56) u60 60),(R Z5689 u56 56),(R (R (R (R Z2653 u20 20) u36 36) u56 56) u60 60),(R (R (R (R Z2653 u20 20) u36 36) u56 56) u60 60)⟩⟩,⟨⟨Z548,Z3854,Z6622,Z548⟩,⟨Z1374,(R (R Z4945 u12 12) u20 20),Z1374,Z1374⟩,⟨Z2176,(R Z5345 u20 20),Z2176,Z2176⟩,⟨(R (R Z2887 u116 116) u128 128),(R Z5827 u103 103),(R (R Z2887 u116 116) u128 128),(R (R Z2887 u116 116) u128 128)⟩⟩,⟨⟨(R u80 (R u72 Z805 72) 80),(R Z4116 u12 12),Z7588,(R u80 (R u72 Z805 72) 80)⟩,⟨(R u93 Z1495 93),(R (R Z5030 u12 12) u103 103),(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u45 Z2304 45),Z5458,(R u45 Z2304 45),(R u45 Z2304 45)⟩,⟨(R (R u124 (R Z3099 u116 116) 124) u128 128),Z6018,(R (R u124 (R Z3099 u116 116) 124) u128 128),(R (R u124 (R Z3099 u116 116) 124) u128 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3202,Z6066,(R u65 Z25 65)⟩,⟨(R u113 (R u65 Z866 65) 113),Z4171,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u93 Z1531 93),Z5058,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u45 Z2330 45),(R Z5495 u56 56),(R u45 Z2330 45),(R u45 Z2330 45)⟩⟩,⟨⟨Z181,Z3498,Z6262,Z181⟩,⟨Z1095,Z4380,Z1095,Z1095⟩,⟨(R Z1817 u103 103),(R Z5170 u103 103),(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R u113 Z2514 113),(R Z5604 u56 56),(R u113 Z2514 113),(R u113 Z2514 113)⟩⟩,⟨⟨(R u80 (R u72 Z397 72) 80),Z3708,Z6508,(R u80 (R u72 Z397 72) 80)⟩,⟨(R u93 Z1286 93),Z4691,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z2003,Z5279,Z2003,Z2003⟩,⟨(R Z2760 u56 56),(R (R Z5728 u56 56) u103 103),(R Z2760 u56 56),(R Z2760 u56 56)⟩⟩,⟨⟨Z599,Z3887,Z6676,Z599⟩,⟨Z1406,(R Z4968 u12 12),Z1406,Z1406⟩,⟨Z2204,(R (R Z5386 u20 20) u56 56),Z2204,Z2204⟩,⟨(R Z2970 u60 60),Z5862,(R Z2970 u60 60),(R Z2970 u60 60)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R u64 Z3267 64),Z6106,(R u1 Z42 1)⟩,⟨Z925,(R Z4239 u56 56),Z925,Z925⟩,⟨(R u29 Z1568 29),(R Z5087 u20 20),(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R u109 Z2363 109),(R Z5517 u56 56),(R u109 Z2363 109),(R u109 Z2363 109)⟩⟩,⟨⟨Z255,Z3550,Z6372,Z255⟩,⟨Z1128,Z4447,Z1128,Z1128⟩,⟨(R (R u100 Z1870 100) u116 116),(R Z5194 u20 20),(R (R u100 Z1870 100) u116 116),(R (R u100 Z1870 100) u116 116)⟩,⟨(R u113 Z2553 113),Z5638,(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨Z489,Z3738,Z6550,Z489⟩,⟨Z1328,(R (R Z4913 u12 12) u103 103),Z1328,Z1328⟩,⟨(R u45 Z2089 45),Z5305,(R u45 Z2089 45),(R u45 Z2089 45)⟩,⟨Z2780,(R Z5749 u56 56),Z2780,Z2780⟩⟩,⟨⟨(R u109 (R u93 Z654 93) 109),(R Z4071 u12 12),Z7087,(R u109 (R u93 Z654 93) 109)⟩,⟨(R u124 Z1446 124),(R (R Z4987 u12 12) u56 56),(R u124 Z1446 124),(R u124 Z1446 124)⟩,⟨Z2236,(R Z5411 u20 20),Z2236,Z2236⟩,⟨Z2999,Z5958,Z2999,Z2999⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3339,(R Z6148 u116 116),(R u1 Z90 1)⟩,⟨Z969,(R Z4291 u20 20),Z969,Z969⟩,⟨(R Z1627 u16 16),Z5110,(R Z1627 u16 16),(R Z1627 u16 16)⟩,⟨(R u109 Z2411 109),(R Z5538 u56 56),(R u109 Z2411 109),(R u109 Z2411 109)⟩⟩,⟨⟨(R u72 Z287 72),Z3596,Z6430,(R u72 Z287 72)⟩,⟨Z1158,(R Z4524 u103 103),Z1158,Z1158⟩,⟨Z1946,Z5224,Z1946,Z1946⟩,⟨(R u49 Z2591 49),Z5661,(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨Z512,Z3799,Z6588,Z512⟩,⟨Z1357,(R Z4931 u12 12),Z1357,Z1357⟩,⟨Z2150,(R Z5329 u20 20),Z2150,Z2150⟩,⟨Z2817,Z5809,Z2817,Z2817⟩⟩,⟨⟨Z715,(R Z4098 u12 12),Z7514,Z715⟩,⟨(R u29 Z1483 29),(R Z5007 u12 12),(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨(R u124 Z2278 124),Z5437,(R u124 Z2278 124),(R u124 Z2278 124)⟩,⟨(R u124 Z3035 124),Z5994,(R u124 Z3035 124),(R u124 Z3035 124)⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3452,(R Z6210 u116 116),(R u65 Z128 65)⟩,⟨(R Z1036 u88 88),Z4316,(R Z1036 u88 88),(R Z1036 u88 88)⟩,⟨(R Z1734 u36 36),(R Z5134 u56 56),(R Z1734 u36 36),(R Z1734 u36 36)⟩,⟨(R u49 Z2492 49),(R Z5573 u56 56),(R u49 Z2492 49),(R u49 Z2492 49)⟩⟩,⟨⟨(R u72 Z329 72),Z3644,(R Z6468 u88 88),(R u72 Z329 72)⟩,⟨(R Z1198 u88 88),(R Z4607 u56 56),(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨Z1975,Z5249,Z1975,Z1975⟩,⟨Z2705,(R Z5698 u56 56),Z2705,Z2705⟩⟩,⟨⟨Z555,Z3861,Z6634,Z555⟩,⟨Z1381,(R (R Z4950 u12 12) u20 20),Z1381,Z1381⟩,⟨Z2180,(R Z5352 u20 20),Z2180,Z2180⟩,⟨(R (R (R Z2891 u88 88) u116 116) u128 128),(R (R Z5833 u56 56) u103 103),(R (R (R Z2891 u88 88) u116 116) u128 128),(R (R (R Z2891 u88 88) u116 116) u128 128)⟩⟩,⟨⟨(R u80 Z809 80),Z4123,(R Z7669 u88 88),(R u80 Z809 80)⟩,⟨(R u93 Z1499 93),(R (R Z5035 u12 12) u103 103),(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u109 Z2313 109),Z5463,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨(R (R u124 (R Z3103 u116 116) 124) u128 128),Z6030,(R (R u124 (R Z3103 u116 116) 124) u128 128),(R (R u124 (R Z3103 u116 116) 124) u128 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R Z3208 u128 128),Z6074,(R u65 Z29 65)⟩,⟨Z883,(R Z4190 u20 20),Z883,Z883⟩,⟨(R u93 Z1535 93),Z5062,(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u45 Z2334 45),Z5501,(R u45 Z2334 45),(R u45 Z2334 45)⟩⟩,⟨⟨(R u100 (R u72 Z186 72) 100),Z3505,(R Z6272 u116 116),(R u100 (R u72 Z186 72) 100)⟩,⟨Z1102,(R Z4392 u103 103),Z1102,Z1102⟩,⟨(R u100 Z1849 100),Z5177,(R u100 Z1849 100),(R u100 Z1849 100)⟩,⟨(R u113 Z2519 113),Z5618,(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨(R u1 Z415 1),Z3716,Z6516,(R u1 Z415 1)⟩,⟨(R u93 Z1299 93),(R Z4715 u56 56),(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨(R u100 Z2067 100),(R Z5286 u103 103),(R u100 Z2067 100),(R u100 Z2067 100)⟩,⟨Z2768,Z5733,Z2768,Z2768⟩⟩,⟨⟨(R u80 Z603 80),(R Z4049 u12 12),Z6684,(R u80 Z603 80)⟩,⟨Z1410,(R Z4973 u12 12),Z1410,Z1410⟩,⟨Z2210,(R (R (R Z5393 u20 20) u56 56) u103 103),Z2210,Z2210⟩,⟨Z2978,(R Z5871 u56 56),Z2978,Z2978⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R u64 (R (R Z3286 u56 56) u60 60) 64),Z6120,(R u65 Z62 65)⟩,⟨Z930,(R Z4258 u20 20),Z930,Z930⟩,⟨(R u93 Z1582 93),Z5095,(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨Z2382,Z5523,Z2382,Z2382⟩⟩,⟨⟨Z267,Z3566,(R Z6402 u88 88),Z267⟩,⟨(R Z1142 u88 88),Z4467,(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨(R u109 Z1906 109),(R (R Z5204 u20 20) u56 56),(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨(R u113 Z2557 113),(R Z5643 u56 56),(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨Z499,Z3758,Z6560,Z499⟩,⟨Z1341,(R (R Z4917 u12 12) u56 56),Z1341,Z1341⟩,⟨(R u109 Z2116 109),Z5312,(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨Z2784,(R (R Z5792 u56 56) u103 103),Z2784,Z2784⟩⟩,⟨⟨Z671,(R Z4076 u12 12),Z7165,Z671⟩,⟨Z1450,(R Z4993 u12 12),Z1450,Z1450⟩,⟨Z2240,Z5418,Z2240,Z2240⟩,⟨Z3018,Z5966,Z3018,Z3018⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3357,Z6158,(R u1 Z100 1)⟩,⟨Z979,(R (R Z4297 u20 20) u56 56),Z979,Z979⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5118,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u109 Z2424 109),Z5552,(R u109 Z2424 109),(R u109 Z2424 109)⟩⟩,⟨⟨Z292,Z3615,Z6440,Z292⟩,⟨Z1169,(R Z4537 u56 56),Z1169,Z1169⟩,⟨Z1957,Z5230,Z1957,Z1957⟩,⟨(R u113 Z2615 113),Z5675,(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨Z529,Z3811,(R Z6606 u116 116),Z529⟩,⟨Z1362,(R Z4936 u12 12),Z1362,Z1362⟩,⟨Z2156,(R Z5334 u20 20),Z2156,Z2156⟩,⟨Z2828,Z5816,Z2828,Z2828⟩⟩,⟨⟨(R Z745 u16 16),(R Z4103 u12 12),Z7539,(R Z745 u16 16)⟩,⟨(R u93 Z1487 93),(R (R Z5021 u12 12) u103 103),(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u124 (R u100 Z2282 100) 124),Z5443,(R u124 (R u100 Z2282 100) 124),(R u124 (R u100 Z2282 100) 124)⟩,⟨Z3042,Z6002,Z3042,Z3042⟩⟩⟩,⟨⟨⟨Z141,Z3458,Z6216,Z141⟩,⟨(R (R Z1041 u88 88) u116 116),Z4336,(R (R Z1041 u88 88) u116 116),(R (R Z1041 u88 88) u116 116)⟩,⟨(R u100 Z1751 100),Z5142,(R u100 Z1751 100),(R u100 Z1751 100)⟩,⟨(R u49 Z2500 49),Z5579,(R u49 Z2500 49),(R u49 Z2500 49)⟩⟩,⟨⟨Z340,Z3651,(R Z6476 u88 88),Z340⟩,⟨(R (R Z1223 u20 20) u56 56),(R Z4631 u103 103),(R (R Z1223 u20 20) u56 56),(R (R Z1223 u20 20) u56 56)⟩,⟨Z1981,(R Z5254 u56 56),Z1981,Z1981⟩,⟨(R u113 Z2719 113),(R Z5704 u56 56),(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨Z560,Z3874,Z6644,Z560⟩,⟨Z1385,(R Z4954 u12 12),Z1385,Z1385⟩,⟨Z2185,(R Z5361 u20 20),Z2185,Z2185⟩,⟨(R u113 Z2921 113),(R Z5839 u56 56),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R u80 Z815 80),Z4133,Z7734,(R u80 Z815 80)⟩,⟨(R u29 Z1503 29),(R Z5040 u12 12),(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R u109 Z2317 109),(R Z5477 u56 56),(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨(R u45 (R u29 Z3121 29) 45),Z6036,(R u45 (R u29 Z3121 29) 45),(R u45 (R u29 Z3121 29) 45)⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p37579 ok37579)
