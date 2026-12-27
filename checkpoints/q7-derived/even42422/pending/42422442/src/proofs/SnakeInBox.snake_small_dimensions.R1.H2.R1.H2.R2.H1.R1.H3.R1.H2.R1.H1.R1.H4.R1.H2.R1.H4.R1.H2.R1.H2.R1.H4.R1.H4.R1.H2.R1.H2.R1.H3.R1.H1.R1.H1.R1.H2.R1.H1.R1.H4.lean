import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1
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
private def s34030 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3211543) (lf 57349) (lf 57349)) (node (lf 4228243495) (lf 100067101294636) (lf 4228243495) (lf 4228243495)) (node (lf 15772262603) (lf 16845684774) (lf 15772262603) (lf 15772262603)) (node (lf 7047274535) (lf 9002947964452679057476) (lf 7047274535) (lf 7047274535))) (node (node (lf 109960357789828) (lf 3244369) (lf 109960357789828) (lf 109960357789828)) (node (lf 31339772796951) (lf 138555109113976) (lf 31339772796951) (lf 31339772796951)) (node (lf 14295916691) (lf 1108004265991782488) (lf 14295916691) (lf 14295916691)) (lf 1135039063198040268)) (node (node (lf 99516339626117) (lf 1294366) (lf 99516339626117) (lf 99516339626117)) (node (lf 4362575925) (lf 882790748243132424) (lf 4362575925) (lf 4362575925)) (node (lf 9076798001593970114710) (lf 7305586271203111387150) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 139104933028021)) (node (node (lf 15033958556) (lf 109963377180726) (lf 15033958556) (lf 15033958556)) (node (lf 5839069255) (lf 1130494775867523092) (lf 5839069255) (lf 5839069255)) (node (lf 14832804045) (lf 127553416003606) (lf 14832804045) (lf 14832804045)) (lf 136905775325369))) (node (node (node (lf 1409392645) (lf 3195173) (lf 1409392645) (lf 1409392645)) (node (lf 4362461229) (lf 138550143057966) (lf 4362461229) (lf 4362461229)) (node (lf 14027432133) (lf 1130538758749208632) (lf 14027432133) (lf 14027432133)) (node (lf 15503777959) (lf 118760544075846) (lf 15503777959) (lf 15503777959))) (node (node (lf 9887797121271134789642) (lf 3539291) (lf 9887797121271134789642) (lf 9887797121271134789642)) (node (lf 100617327796375) (lf 8855256906177794457646) (lf 100617327796375) (lf 100617327796375)) (node (lf 134704470319301) (lf 16846274670) (lf 134704470319301) (lf 134704470319301)) (lf 132507192058031)) (node (node (lf 100615985488019) (lf 98966515908636) (lf 100615985488019) (lf 100615985488019)) (node (lf 16980091061) (lf 882790748511567884) (lf 16980091061) (lf 16980091061)) (node (lf 136903762043093) (lf 7969876223440722624526) (lf 136903762043093) (lf 136903762043093)) (lf 69827109511255)) (node (node (lf 1324087980348203014) (lf 131954818023496) (lf 1324087980348203014) (lf 1324087980348203014)) (node (lf 48933166964805) (lf 1130494776001740822) (lf 48933166964805) (lf 48933166964805)) (node (lf 15101321431) (lf 8560181053094384680996) (lf 15101321431) (lf 15101321431)) (lf 2089211))) (node (node (node (lf 7231862348606289805445) (lf 3195187) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 1089971177462849682) (lf 131953610063926) (lf 1089971177462849682) (lf 1089971177462849682)) (node (lf 12322920488879407054918) (lf 13154607172) (lf 12322920488879407054918) (lf 12322920488879407054918)) (node (lf 136905372803301) (lf 135254426697816) (lf 136905372803301) (lf 136905372803301))) (node (node (lf 2080497675) (lf 3342697) (lf 2080497675) (lf 2080497675)) (node (lf 1405189058732695606) (lf 8855337974269622157364) (lf 1405189058732695606) (lf 1405189058732695606)) (node (lf 9003002018649834291348) (lf 101164197019656) (lf 9003002018649834291348) (lf 9003002018649834291348)) (lf 16175194345)) (node (node (lf 1302683) (lf 116558836432926) (lf 1302683) (lf 1302683)) (node (lf 12953575599) (lf 16845471756) (lf 12953575599) (lf 12953575599)) (node (lf 778323) (lf 130851414065166) (lf 778323) (lf 778323)) (lf 140204310421719)) (node (node (lf 15637733541) (lf 138554572243056) (lf 15637733541) (lf 15637733541)) (node (lf 48933703852041) (lf 10403102742) (lf 48933703852041) (lf 48933703852041)) (node (lf 1013431976714764496) (lf 108862791794726) (lf 1013431976714764496) (lf 1013431976714764496)) (lf 1148555360443678910))) (node (node (node (lf 10134610055) (lf 3178821) (lf 10134610055) (lf 10134610055)) (node (lf 134702322573461) (lf 139651399532616) (lf 134702322573461) (lf 134702322573461)) (node (lf 123709085556937) (lf 972891879123910736) (lf 123709085556937) (lf 123709085556937)) (lf 16980517099)) (node (node (lf 10134659219) (lf 3219847) (lf 10134659219) (lf 10134659219)) (node (lf 1564861) (lf 9150548940839411433544) (lf 1564861) (lf 1564861)) (node (lf 122610110881943) (lf 130851011411976) (lf 122610110881943) (lf 122610110881943)) (lf 66528306159701)) (node (node (lf 86441664369572064459407374) (lf 109962840309806) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 46734412128261) (lf 1130522263255973902) (lf 46734412128261) (lf 46734412128261)) (node (lf 1663131) (lf 9076536757075279380502) (lf 1663131) (lf 1663131)) (lf 66528440393785)) (node (node (lf 11611234443) (lf 138548935098396) (lf 11611234443) (lf 11611234443)) (node (lf 128107668906181) (lf 1130511269750145062) (lf 128107668906181) (lf 128107668906181)) (node (lf 7852564517) (lf 7969930289725995352120) (lf 7852564517) (lf 7852564517)) (lf 3178761)))) (node (node (node (node (lf 1106053) (lf 3391773) (lf 1106053) (lf 1106053)) (node (lf 7449468943) (lf 131952938975276) (lf 7449468943) (lf 7449468943)) (node (lf 42336231399437) (lf 1130512370469748792) (lf 42336231399437) (lf 42336231399437)) (node (lf 7986798663) (lf 118760409858116) (lf 7986798663) (lf 7986798663))) (node (node (lf 11476770955) (lf 3539285) (lf 11476770955) (lf 11476770955)) (node (lf 30239992635415) (lf 7527172387765978988572) (lf 30239992635415) (lf 30239992635415)) (node (lf 1089988771796639890) (lf 1071984265065775208) (lf 1089988771796639890) (lf 1089988771796639890)) (lf 1135035764260307116)) (node (node (lf 810733704834072708) (lf 1490998) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 4094074925) (lf 1044920334828765192) (lf 4094074925) (lf 4094074925)) (node (lf 66526426882133) (lf 6125057700878335901710) (lf 66526426882133) (lf 66526426882133)) (lf 139104664461525)) (node (node (lf 1315106070263537668) (lf 136351656640566) (lf 1315106070263537668) (lf 1315106070263537668)) (node (lf 12027736550504451858438) (lf 891797948303196180) (lf 12027736550504451858438) (lf 12027736550504451858438)) (node (lf 14832738461) (lf 135249997512726) (lf 14832738461) (lf 14832738461)) (lf 136904835801273))) (node (node (node (lf 4630683653) (lf 3326245) (lf 4630683653) (lf 4630683653)) (node (lf 167133283991596) (lf 109963242962996) (lf 167133283991596) (lf 167133283991596)) (node (lf 13758931085) (lf 1130512371275055172) (lf 13758931085) (lf 13758931085)) (node (lf 108807751488355205487820872) (lf 135253218738246) (lf 108807751488355205487820872) (lf 108807751488355205487820872))) (node (node (lf 112711552835723) (lf 3440993) (lf 112711552835723) (lf 112711552835723)) (node (lf 9076653869361651925158) (lf 8265042160611307880494) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 121510599237781) (lf 16846323828) (lf 121510599237781) (lf 121510599237781)) (lf 1144046262788374758)) (node (node (lf 118209782210711) (lf 112160655638556) (lf 118209782210711) (lf 118209782210711)) (node (lf 1564735) (lf 936833944040112140) (lf 1564735) (lf 1564735)) (node (lf 123709622493385) (lf 7969885230639977381902) (lf 123709622493385) (lf 123709622493385)) (lf 69826975162423)) (node (node (lf 12282355879) (lf 116561923440716) (lf 12282355879) (lf 12282355879)) (node (lf 57729796874311) (lf 891797948437413910) (lf 57729796874311) (lf 57729796874311)) (node (lf 14967038111) (lf 108862657576996) (lf 14967038111) (lf 14967038111)) (lf 1711436586065756252))) (node (node (node (lf 2617319431) (lf 3178809) (lf 2617319431) (lf 2617319431)) (node (lf 64324987412517) (lf 109964048269376) (lf 64324987412517) (lf 64324987412517)) (node (lf 1712209) (lf 972886381565771846) (lf 1712209) (lf 1712209)) (node (lf 16712016101) (lf 135255903092846) (lf 16712016101) (lf 16712016101))) (node (node (lf 96217938911371) (lf 3457393) (lf 96217938911371) (lf 96217938911371)) (node (lf 12953526455) (lf 7379562420672666271798) (lf 12953526455) (lf 12953526455)) (node (lf 65426915254295) (lf 8560172030501967134728) (lf 65426915254295) (lf 65426915254295)) (lf 132507124957392)) (node (node (lf 10478164980977407000588) (lf 139648580960286) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 12819292319) (lf 738675560569667598) (lf 12819292319) (lf 12819292319)) (node (lf 1810643) (lf 9002839851673342902292) (lf 1810643) (lf 1810643)) (lf 140204310323383)) (node (node (lf 12416491657) (lf 139654889193596) (lf 12416491657) (lf 12416491657)) (node (lf 119310502125765) (lf 882795697320525860) (lf 119310502125765) (lf 119310502125765)) (node (lf 1892581) (lf 127554489745446) (lf 1892581) (lf 1892581)) (lf 3162371))) (node (node (node (lf 13355901063) (lf 3293509) (lf 13355901063) (lf 13355901063)) (node (lf 134702591025317) (lf 139651667968076) (lf 134702591025317) (lf 134702591025317)) (node (lf 1080987069898653896) (lf 1130534362313244752) (lf 1080987069898653896) (lf 1080987069898653896)) (lf 16980467885)) (node (node (lf 14161207443) (lf 3441021) (lf 14161207443) (lf 14161207443)) (node (lf 2056381) (lf 9372026963314640552008) (lf 2056381) (lf 2056381)) (node (lf 135804116164807) (lf 7305649320498383061004) (lf 135804116164807) (lf 135804116164807)) (lf 66528305913909)) (node (node (lf 12819095695) (lf 131953073193006) (lf 12819095695) (lf 12819095695)) (node (lf 11953940565911115702276) (lf 1130534357884059662) (lf 11953940565911115702276) (lf 11953940565911115702276)) (node (lf 8389402717) (lf 7969822184643240591382) (lf 8389402717) (lf 8389402717)) (lf 66528306077785)) (node (node (lf 1053937981860438154) (lf 98966650126366) (lf 1053937981860438154) (lf 1053937981860438154)) (node (lf 119311039013001) (lf 1130517866820010022) (lf 119311039013001) (lf 119311039013001)) (node (lf 15638241477) (lf 9003056044246666379320) (lf 15638241477) (lf 15638241477)) (lf 3293449)))) (node (node (node (node (lf 1204359) (lf 3522845) (lf 1204359) (lf 1204359)) (node (lf 131403384971407) (lf 100067235512366) (lf 131403384971407) (lf 131403384971407)) (node (lf 12249052438445024641036) (lf 1130522266074546232) (lf 12249052438445024641036) (lf 12249052438445024641036)) (node (lf 16577798375) (lf 135253084520516) (lf 16577798375) (lf 16577798375))) (node (node (lf 7453250302387237781643) (lf 3178841) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 101717107957911) (lf 7379517379178834346028) (lf 101717107957911) (lf 101717107957911)) (node (lf 48933972254741) (lf 1130538761970434152) (lf 48933972254741) (lf 48933972254741)) (lf 8523751535)) (node (node (lf 7822230220957683957892) (lf 1736788) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 8389107757) (lf 16845438984) (lf 8389107757) (lf 8389107757)) (node (lf 53332287332425) (lf 7969732108252646506510) (lf 53332287332425) (lf 53332287332425)) (lf 9298276040563618513108)) (node (node (lf 15369347237) (lf 112163071557696) (lf 15369347237) (lf 15369347237)) (node (lf 127008023044231) (lf 1071941933398343700) (lf 127008023044231) (lf 127008023044231)) (node (lf 8523620447) (lf 91270471270436) (lf 8523620447) (lf 8523620447)) (lf 9187586568371679461560))) (node (node (node (lf 11074084997) (lf 3260711) (lf 11074084997) (lf 11074084997)) (node (lf 3691421747) (lf 136351522422836) (lf 3691421747) (lf 3691421747)) (node (lf 7449747527) (lf 1130522266879852612) (lf 7449747527) (lf 7449747527)) (node (lf 13282196226605860044872) (lf 118761215164496) (lf 13282196226605860044872) (lf 13282196226605860044872))) (node (node (lf 112711552966797) (lf 3162467) (lf 112711552966797) (lf 112711552966797)) (node (lf 9076653868811560468630) (lf 8855355985369596788782) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 134705007206597) (lf 78074452492296) (lf 134705007206597) (lf 134705007206597)) (lf 1144046262788341934)) (node (node (lf 963870386419851410) (lf 138548935098396) (lf 963870386419851410) (lf 963870386419851410)) (node (lf 8523358271) (lf 1044920335097200652) (lf 8523358271) (lf 8523358271)) (node (lf 1008925627905638600) (lf 7969930266636251168782) (lf 1008925627905638600) (lf 1008925627905638600)) (lf 136905775538391)) (node (node (lf 15503646887) (lf 139651667968076) (lf 15503646887) (lf 15503646887)) (node (lf 57729259986953) (lf 1130522263792844822) (lf 57729259986953) (lf 57729259986953)) (node (lf 1585320401457348696) (lf 9076770951952484466724) (lf 1585320401457348696) (lf 1585320401457348696)) (lf 1139548161054572732))) (node (node (node (lf 4764852231) (lf 3506491) (lf 4764852231) (lf 4764852231)) (node (lf 64325255864341) (lf 123158187999296) (lf 64325255864341) (lf 64325255864341)) (node (lf 6510223433) (lf 1071965573368102982) (lf 6510223433) (lf 6510223433)) (lf 16175145161)) (node (node (lf 95667109314694) (lf 3342709) (lf 95667109314694) (lf 95667109314694)) (node (lf 136902151184565) (lf 9298059833138968330294) (lf 136902151184565) (lf 136902151184565)) (node (lf 103367511432038939215151174) (lf 8560181037701221892104) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (lf 16443662547)) (node (node (lf 10537312397) (lf 109962706092076) (lf 10537312397) (lf 10537312397)) (node (lf 17114325151) (lf 1130504671069667342) (lf 17114325151) (lf 17114325151)) (node (lf 1827027) (lf 7969930269934786052116) (lf 1827027) (lf 1827027)) (lf 9372063017957968363702)) (node (node (lf 101166211170440) (lf 100066027552796) (lf 101166211170440) (lf 101166211170440)) (node (lf 128107132035271) (lf 1044925283906158628) (lf 128107132035271) (lf 128107132035271)) (node (lf 1990887) (lf 7305793459875714990136) (lf 1990887) (lf 1990887)) (lf 3293443))) (node (node (node (lf 145136138895364) (lf 3260743) (lf 145136138895364) (lf 145136138895364)) (node (lf 134702322458773) (lf 138552693194836) (lf 134702322458773) (lf 134702322458773)) (node (lf 131956429430984) (lf 1130538760359821392) (lf 131956429430984) (lf 131956429430984)) (lf 16175112365)) (node (node (lf 46731190509587) (lf 3359103) (lf 46731190509587) (lf 46731190509587)) (node (lf 2056383) (lf 127553751703656) (lf 2056383) (lf 2056383)) (node (lf 122609976533143) (lf 107761535320076) (lf 122609976533143) (lf 122609976533143)) (lf 139104933028083)) (node (node (lf 15100797085) (lf 100067638165556) (lf 15100797085) (lf 15100797085)) (node (lf 125908377247941) (lf 1130538755930636302) (lf 125908377247941) (lf 125908377247941)) (node (lf 6241820701) (lf 7674728322658879438870) (lf 6241820701) (lf 6241820701)) (lf 13872496543863466033208)) (node (node (lf 11611234469) (lf 112160789856286) (lf 11611234469) (lf 11611234469)) (node (lf 8560226109437932765320) (lf 1130531060959739942) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 1876133) (lf 135252279214136) (lf 1876133) (lf 1876133)) (lf 3244301)))) (node (node (node (node (lf 872488965) (lf 3473695) (lf 872488965) (lf 872488965)) (node (lf 1071961176664260774) (lf 116559910174766) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 13758980293) (lf 1130534360702631992) (lf 13758980293) (lf 13758980293)) (node (lf 16040911047) (lf 9076734941847163109446) (lf 16040911047) (lf 16040911047))) (node (node (lf 42334217805837) (lf 3359067) (lf 42334217805837) (lf 42334217805837)) (node (lf 135802505339063) (lf 7084369475098456277038) (lf 135802505339063) (lf 135802505339063)) (node (lf 102762974726248130400632852) (lf 1130537662861443182) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (lf 8523735087)) (node (node (lf 47832446984211) (lf 2031736) (lf 47832446984211) (lf 47832446984211)) (node (lf 12953559197) (lf 738675560435449868) (lf 12953559197) (lf 12953559197)) (node (lf 12691900403601495457864) (lf 9076536752677232869390) (lf 12691900403601495457864) (lf 12691900403601495457864)) (lf 9298262528114529304756)) (node (node (lf 125906229502117) (lf 138551351017536) (lf 125906229502117) (lf 125906229502117)) (node (lf 1035945575462789254) (lf 1107970730417373204) (lf 1035945575462789254) (lf 1035945575462789254)) (node (lf 6376054815) (lf 7305793448880598712356) (lf 6376054815) (lf 6376054815)) (lf 1040507))) (node (node (node (lf 13221601413) (lf 3178801) (lf 13221601413) (lf 13221601413)) (node (lf 16308936883) (lf 109963377180726) (lf 16308936883) (lf 16308936883)) (node (lf 5033746447) (lf 1098986071620747332) (lf 5033746447) (lf 5033746447)) (node (lf 16175145191) (lf 135253889826896) (lf 16175145191) (lf 16175145191))) (node (node (lf 918828892453707914) (lf 3211625) (lf 918828892453707914) (lf 918828892453707914)) (node (lf 66524816023607) (lf 9150404814656219037748) (lf 66524816023607) (lf 66524816023607)) (node (lf 8117540287063797563540) (lf 7969732104954111623176) (lf 8117540287063797563540) (lf 8117540287063797563540)) (lf 7584211049)) (node (node (lf 1269787) (lf 100066161770526) (lf 1269787) (lf 1269787)) (node (lf 4228243487) (lf 1130537656284774412) (lf 4228243487) (lf 4228243487)) (node (lf 1117015867454554312) (lf 8781623034677966864398) (lf 1117015867454554312) (lf 1117015867454554312)) (lf 140204444672183)) (node (node (lf 127005338427527) (lf 139652204838996) (lf 127005338427527) (lf 127005338427527)) (node (lf 57730333745221) (lf 1130534358420930582) (lf 57730333745221) (lf 57730333745221)) (node (lf 15101321433) (lf 9076870031144286797860) (lf 15101321433) (lf 15101321433)) (lf 14093884496544902398014))) (node (node (node (lf 9597689991) (lf 3408193) (lf 9597689991) (lf 9597689991)) (node (lf 101716973740181) (lf 116561655005256) (lf 101716973740181) (lf 101716973740181)) (node (lf 62127843418185) (lf 1107994370387132486) (lf 62127843418185) (lf 62127843418185)) (lf 1958123)) (node (node (lf 1204243) (lf 3342711) (lf 1204243) (lf 1204243)) (node (lf 516157) (lf 9150548936441364922432) (lf 516157) (lf 516157)) (node (lf 119311441748167) (lf 114358336749576) (lf 119311441748167) (lf 119311441748167)) (lf 16309182643)) (node (node (lf 1302559) (lf 139649520484396) (lf 1302559) (lf 1302559)) (node (lf 106115624304824) (lf 1130512367651176462) (lf 106115624304824) (lf 106115624304824)) (node (lf 1728715) (lf 134150351650836) (lf 1728715) (lf 1728715)) (lf 9372058511608756486326)) (node (node (lf 127555698213000) (lf 116558702215196) (lf 127555698213000) (lf 127555698213000)) (node (lf 128106595147913) (lf 11007123492) (lf 128106595147913) (lf 128106595147913)) (node (lf 7852597349) (lf 7674737348549831868472) (lf 7852597349) (lf 7852597349)) (lf 3449251))) (node (node (node (lf 145140366778374) (lf 3457357) (lf 145140366778374) (lf 145140366778374)) (node (lf 9002839869819446395028) (lf 131956428636256) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 5704933395) (lf 1071975468972752984) (lf 5704933395) (lf 5704933395)) (lf 16980418765)) (node (node (lf 10182981059645083369476) (lf 3473791) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 1400987) (lf 698136016694919176) (lf 1400987) (lf 1400987)) (node (lf 8191327264458147414166) (lf 118756651761676) (lf 8191327264458147414166) (lf 8191327264458147414166)) (lf 139104664576181)) (node (node (lf 15033680028) (lf 136351522422836) (lf 15033680028) (lf 15033680028)) (node (lf 1026932878649892996) (lf 16845488142) (lf 1026932878649892996) (lf 1026932878649892996)) (node (lf 15101305045) (lf 7969930271034297679894) (lf 15101305045) (lf 15101305045)) (lf 136905775554777)) (node (node (lf 1433647) (lf 138549069316126) (lf 1433647) (lf 1433647)) (node (lf 1663051) (lf 1130537658029604902) (lf 1663051) (lf 1663051)) (node (lf 1892455) (lf 9002902928456405270596) (lf 1892455) (lf 1892455)) (lf 3277077))))) (node (node (node (node (node (lf 155653) (lf 3277079) (lf 155653) (lf 155653)) (node (lf 3154436111) (lf 112161729380396) (lf 3154436111) (lf 3154436111)) (node (lf 13758980235) (lf 882806692436803640) (lf 13758980235) (lf 13758980235)) (node (lf 7986864231) (lf 114362363281476) (lf 7986864231) (lf 7986864231))) (node (node (lf 1138699) (lf 3293521) (lf 1138699) (lf 1138699)) (node (lf 31339772698647) (lf 139654620758136) (lf 31339772698647) (lf 31339772698647)) (node (lf 16309215443) (lf 1130538760896692312) (lf 16309215443) (lf 16309215443)) (lf 1135039063198040236)) (node (node (lf 117108525670533) (lf 1409068) (lf 117108525670533) (lf 117108525670533)) (node (lf 4362575917) (lf 891797947497889800) (lf 4362575917) (lf 4362575917)) (node (lf 1777753) (lf 7969669057857863204878) (lf 1777753) (lf 1777753)) (lf 136905641205973)) (node (node (lf 1351717) (lf 112162400469046) (lf 1351717) (lf 1351717)) (node (lf 56630687899719) (lf 1130504671472320532) (lf 56630687899719) (lf 56630687899719)) (node (lf 16980353237) (lf 130851950936086) (lf 16980353237) (lf 16980353237)) (lf 136905641238745))) (node (node (node (lf 2483134469) (lf 3227941) (lf 2483134469) (lf 2483134469)) (node (lf 7583686701) (lf 139649654702126) (lf 7583686701) (lf 7583686701)) (node (lf 114912724033677) (lf 12349300792) (lf 114912724033677) (lf 114912724033677)) (node (lf 9076870068535266164902) (lf 127556637229126) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 9887797121271134789636) (lf 3318163) (lf 9887797121271134789636) (lf 9887797121271134789636)) (node (lf 135801968418967) (lf 9150404811357684154414) (lf 135801968418967) (lf 135801968418967)) (node (lf 117112149942421) (lf 1108019659154571380) (lf 117112149942421) (lf 117112149942421)) (lf 140203907735727)) (node (node (lf 118208171532435) (lf 100066027552796) (lf 118208171532435) (lf 118208171532435)) (node (lf 12684992669) (lf 1130511268005314572) (lf 12684992669) (lf 12684992669)) (node (lf 123709622509769) (lf 8781532962685419290638) (lf 123709622509769) (lf 123709622509769)) (lf 69827109511223)) (node (node (lf 1324114369164197927) (lf 136352864600136) (lf 1324114369164197927) (lf 1324114369164197927)) (node (lf 57729259987013) (lf 1130504671606538262) (lf 57729259987013) (lf 57729259987013)) (node (lf 17114603743) (lf 8781541981979301953572) (lf 17114603743) (lf 17114603743)) (lf 2056435))) (node (node (node (lf 1105927) (lf 3391797) (lf 1105927) (lf 1105927)) (node (lf 1482805) (lf 136351656640566) (lf 1482805) (lf 1482805)) (node (lf 12322848423588385046542) (lf 16845930564) (lf 12322848423588385046542) (lf 12322848423588385046542)) (node (lf 132506789388489) (lf 130857453863016) (lf 132506789388489) (lf 132506789388489))) (node (node (lf 25840603750407) (lf 3391851) (lf 25840603750407) (lf 25840603750407)) (node (lf 106115288719541) (lf 9150485879449511854132) (lf 106115288719541) (lf 106115288719541)) (node (lf 1761367) (lf 7305793433487435923464) (lf 1761367) (lf 1761367)) (lf 16175194321)) (node (node (lf 1269907) (lf 131951999451166) (lf 1269907) (lf 1269907)) (node (lf 12953575583) (lf 698139315632504846) (lf 12953575583) (lf 12953575583)) (node (lf 680011) (lf 134149948997646) (lf 680011) (lf 680011)) (lf 140204310421687)) (node (node (lf 12416508041) (lf 139654083887216) (lf 12416508041) (lf 12416508041)) (node (lf 57729796874249) (lf 16845553686) (lf 57729796874249) (lf 57729796874249)) (node (lf 843877) (lf 7969930279830390702118) (lf 843877) (lf 843877)) (lf 1148555360443547838))) (node (node (node (lf 11208351879) (lf 3195205) (lf 11208351879) (lf 11208351879)) (node (lf 103916265447589) (lf 116561923440716) (lf 103916265447589) (lf 103916265447589)) (node (lf 132505178579145) (lf 1130522267685158992) (lf 132505178579145) (lf 132505178579145)) (lf 16175161549)) (node (node (lf 12013707411) (lf 3375485) (lf 12013707411) (lf 12013707411)) (node (lf 1548467) (lf 9298122893429356281928) (lf 1548467) (lf 1548467)) (node (lf 135804250415303) (lf 134149546344456) (lf 135804250415303) (lf 135804250415303)) (lf 68727329415221)) (node (node (lf 10671546511) (lf 112161863598126) (lf 10671546511) (lf 10671546511)) (node (lf 11953868503918762827780) (lf 1044920335231418382) (lf 11953868503918762827780) (lf 11953868503918762827780)) (node (lf 9224371956932425629850) (lf 90170020102166) (lf 9224371956932425629850) (lf 9224371956932425629850)) (lf 66528440295513)) (node (node (lf 15772000427) (lf 139648446742556) (lf 15772000427) (lf 15772000427)) (node (lf 119310502109321) (lf 891803996086911014) (lf 119310502109321) (lf 119310502109321)) (node (lf 6778560549) (lf 114361557975096) (lf 6778560549) (lf 6778560549)) (lf 3211529)))) (node (node (node (node (lf 1138821) (lf 3440925) (lf 1138821) (lf 1138821)) (node (lf 61026049777679) (lf 136350985551916) (lf 61026049777679) (lf 61026049777679)) (node (lf 44535388872717) (lf 936849887965347896) (lf 44535388872717) (lf 44535388872717)) (node (lf 7986798631) (lf 127556503011396) (lf 7986798631) (lf 7986798631))) (node (node (lf 13624254603) (lf 3359063) (lf 13624254603) (lf 13624254603)) (node (lf 65424633159703) (lf 9150548916650155622428) (lf 65424633159703) (lf 65424633159703)) (node (lf 1744981) (lf 1130534363923857512) (lf 1744981) (lf 1744981)) (lf 1135039062795190444)) (node (node (lf 954848892909928580) (lf 1572928) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 4094074909) (lf 1071941932593037320) (lf 4094074909) (lf 4094074909)) (node (lf 53332287348809) (lf 6789140487533087719438) (lf 53332287348809) (lf 53332287348809)) (lf 139104664461493)) (node (node (lf 10773348927599370608644) (lf 138550679928886) (lf 10773348927599370608644) (lf 10773348927599370608644)) (node (lf 127008023060679) (lf 1130512368053829652) (lf 127008023060679) (lf 127008023060679)) (node (lf 16980353181) (lf 7305658340891777351716) (lf 16980353181) (lf 16980353181)) (lf 1121531563521933528))) (node (node (node (lf 4630814725) (lf 3162407) (lf 4630814725) (lf 4630814725)) (node (lf 167133284139054) (lf 112162266251316) (lf 167133284139054) (lf 167133284139054)) (node (lf 8117504253868195217548) (lf 936856485035114564) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 13282196226605860044900) (lf 8560262142076933308496) (lf 13282196226605860044900) (lf 13282196226605860044900))) (node (node (lf 95118293049477) (lf 3490145) (lf 95118293049477) (lf 95118293049477)) (node (lf 9076653869361651925142) (lf 8855337970971087274030) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 134704738771141) (lf 16510050422) (lf 134704738771141) (lf 134704738771141)) (lf 9372026984762366017710)) (node (node (lf 118209782145159) (lf 116558702215196) (lf 118209782145159) (lf 118209782145159)) (node (lf 4362592311) (lf 1130517865075179532) (lf 4362592311) (lf 4362592311)) (node (lf 136904298930389) (lf 8560181040999756775438) (lf 136904298930389) (lf 136904298930389)) (lf 69826975031351)) (node (node (lf 11745419399) (lf 131955086458956) (lf 11745419399) (lf 11745419399)) (node (lf 44535120453641) (lf 1130512368188047382) (lf 44535120453641) (lf 44535120453641)) (node (lf 17114587295) (lf 114360215797796) (lf 17114587295) (lf 17114587295)) (lf 1711436586065756220))) (node (node (node (lf 4764803079) (lf 3211577) (lf 4764803079) (lf 4764803079)) (node (lf 64324987412501) (lf 112163071557696) (lf 64324987412501) (lf 64324987412501)) (node (lf 5436448841) (lf 1130522267014070342) (lf 5436448841) (lf 5436448841)) (node (lf 15638241481) (lf 135256305746036) (lf 15638241481) (lf 15638241481))) (node (node (lf 96217938911367) (lf 3482023) (lf 96217938911367) (lf 96217938911367)) (node (lf 136902151184567) (lf 9150449851752004452406) (lf 136902151184567) (lf 136902151184567)) (node (lf 47834326425623) (lf 107761266884616) (lf 47834326425623) (lf 47834326425623)) (lf 7986913395)) (node (node (lf 10478164998020038606868) (lf 95669054717996) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 17114325175) (lf 747682759824424974) (lf 17114325175) (lf 17114325175)) (node (lf 1810635) (lf 101165002326036) (lf 1810635) (lf 1810635)) (lf 140204310192311)) (node (node (lf 15637880997) (lf 86871887822876) (lf 15637880997) (lf 15637880997)) (node (lf 128106595147973) (lf 891802896575283236) (lf 128106595147973) (lf 128106595147973)) (node (lf 1925349) (lf 130853024677926) (lf 1925349) (lf 1925349)) (lf 3187075))) (node (node (node (lf 13356032135) (lf 3342661) (lf 13356032135) (lf 13356032135)) (node (lf 134702591025301) (lf 117661971955796) (lf 134702591025301) (lf 134702591025301)) (node (lf 123159329734856) (lf 1098992668690514000) (lf 123159329734856) (lf 123159329734856)) (lf 15772262573)) (node (node (lf 14161436819) (lf 3473789) (lf 14161436819) (lf 14161436819)) (node (lf 1564851) (lf 9298239993616737894484) (lf 1564851) (lf 1564851)) (node (lf 118211661586583) (lf 7674584201973245181964) (lf 118211661586583) (lf 118211661586583)) (lf 68727329169461)) (node (node (lf 122606218043535) (lf 136351119769646) (lf 122606218043535) (lf 122606218043535)) (node (lf 117111747322053) (lf 1098963530759962638) (lf 117111747322053) (lf 117111747322053)) (node (lf 6510321693) (lf 9002839852772854530070) (lf 6510321693) (lf 6510321693)) (lf 66528306077753)) (node (node (lf 1417261) (lf 100066161770526) (lf 1417261) (lf 1417261)) (node (lf 128107668906121) (lf 972868789379727398) (lf 128107668906121) (lf 128107668906121)) (node (lf 15638241445) (lf 127555697705016) (lf 15638241445) (lf 15638241445)) (lf 3326217)))) (node (node (node (node (lf 1204363) (lf 3359007) (lf 1204363) (lf 1204363)) (node (lf 131403384938639) (lf 105564793733166) (lf 131403384938639) (lf 131403384938639)) (node (lf 114912724082885) (lf 1044936279022436408) (lf 114912724082885) (lf 114912724082885)) (node (lf 15638257863) (lf 7969930297422576746566) (lf 15638257863) (lf 15638257863))) (node (node (lf 1155085) (lf 3211609) (lf 1155085) (lf 1155085)) (node (lf 135802102669491) (lf 9298023798844391161900) (lf 135802102669491) (lf 135802102669491)) (node (lf 64327403610133) (lf 15570526312) (lf 64327403610133) (lf 64327403610133)) (lf 69826572574767)) (node (node (lf 954862087519248516) (lf 1753174) (lf 954862087519248516) (lf 954862087519248516)) (node (lf 8389107741) (lf 698136016963354636) (lf 8389107741) (lf 8389107741)) (node (lf 66526963769429) (lf 8560027918612425900046) (lf 66526963769429) (lf 66526963769429)) (lf 9298276040563618513076)) (node (node (lf 12148056197) (lf 116561118134336) (lf 12148056197) (lf 12148056197)) (node (lf 126458200129735) (lf 1130534358286712852) (lf 126458200129735) (lf 126458200129735)) (node (lf 6510338079) (lf 7305739405685070168100) (lf 6510338079) (lf 6510338079)) (lf 1121531562716496056))) (node (node (node (lf 13221568645) (lf 3309863) (lf 13221568645) (lf 13221568645)) (node (lf 11289920813158069854226) (lf 138550545711156) (lf 11289920813158069854226) (lf 11289920813158069854226)) (node (lf 5436399631) (lf 1044942876092203076) (lf 5436399631) (lf 5436399631)) (node (lf 13282196226605860028488) (lf 127557308317776) (lf 13282196226605860028488) (lf 13282196226605860028488))) (node (node (lf 774704907278172292) (lf 3195235) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 1515577) (lf 9298077843139431333934) (lf 1515577) (lf 1515577)) (node (lf 121510330671253) (lf 81372987424776) (lf 121510330671253) (lf 121510330671253)) (lf 1144045712696983726)) (node (node (lf 963870385950048390) (lf 139648446742556) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 4228309039) (lf 1071941932861472780) (lf 4228309039) (lf 4228309039)) (node (lf 1117015867454570708) (lf 8560226076996030562318) (lf 1117015867454570708) (lf 1117015867454570708)) (lf 136905775538359)) (node (node (lf 15503515783) (lf 131955623329876) (lf 15503515783) (lf 15503515783)) (node (lf 48933703852101) (lf 1044920335768289302) (lf 48933703852101) (lf 48933703852101)) (node (lf 1585320401457348688) (lf 118758262374436) (lf 1585320401457348688) (lf 1585320401457348688)) (lf 2089087))) (node (node (node (lf 2617434119) (lf 3522875) (lf 2617434119) (lf 2617434119)) (node (lf 64324987297813) (lf 136352327729216) (lf 64324987297813) (lf 64324987297813)) (node (lf 7583965257) (lf 1130534361642156102) (lf 7583965257) (lf 7583965257)) (lf 16712016073)) (node (node (lf 95668115988618) (lf 3162487) (lf 95668115988618) (lf 95668115988618)) (node (lf 16711622837) (lf 9150548930943806783542) (lf 16711622837) (lf 16711622837)) (node (lf 103367511432038939215151126) (lf 108860778528776) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (lf 16443662515)) (node (node (lf 14832345237) (lf 112161729380396) (lf 14832345237) (lf 14832345237)) (node (lf 1581121) (lf 882790748645785614) (lf 1581121) (lf 1581121)) (node (lf 1827019) (lf 114359142055956) (lf 1827019) (lf 1827019)) (lf 9372063017957968232630)) (node (node (lf 127555698213028) (lf 105563585773596) (lf 127555698213028) (lf 127555698213028)) (node (lf 114912455614601) (lf 1071946881670430756) (lf 114912455614601) (lf 114912455614601)) (node (lf 1990891) (lf 7674728341350577111096) (lf 1990891) (lf 1990891)) (lf 3318163))) (node (node (node (lf 1188989884648439812) (lf 3293511) (lf 1188989884648439812) (lf 1188989884648439812)) (node (lf 6936804533563976614036) (lf 139652204838996) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 1080987069898653896) (lf 13959913552) (lf 1080987069898653896) (lf 1080987069898653896)) (lf 16980517069)) (node (node (lf 46732801122323) (lf 3383707) (lf 46732801122323) (lf 46732801122323)) (node (lf 1466539) (lf 130852286586990) (lf 1466539) (lf 1466539)) (node (lf 135804653068439) (lf 108861046964236) (lf 135804653068439) (lf 135804653068439)) (lf 136905641320661)) (node (node (lf 15101075615) (lf 105565196386356) (lf 15101075615) (lf 15101075615)) (node (lf 117111747289221) (lf 9529679886) (lf 117111747289221) (lf 117111747289221)) (node (lf 8389369933) (lf 107762206408726) (lf 8389369933) (lf 8389369933)) (lf 13872496543862660726840)) (node (node (lf 12684992677) (lf 116558836432926) (lf 12684992677) (lf 12684992677)) (node (lf 8560262138234951729288) (lf 1071947981182058534) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 16443547845) (lf 7674737355146901635140) (lf 16443547845) (lf 16443547845)) (lf 3293453)))) (node (node (node (node (lf 1409359877) (lf 3490079) (lf 1409359877) (lf 1409359877)) (node (lf 1071952929991475342) (lf 117659421818926) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 112713566560397) (lf 1098979474550980664) (lf 112713566560397) (lf 112713566560397)) (node (lf 16040911015) (lf 114362497499206) (lf 16040911015) (lf 16040911015))) (node (node (lf 9887652997285959254020) (lf 3391835) (lf 9887652997285959254020) (lf 9887652997285959254020)) (node (lf 101717107859607) (lf 7379517380278345973806) (lf 101717107859607) (lf 101717107859607)) (node (lf 119311307530437) (lf 1108016360619688046) (lf 119311307530437) (lf 119311307530437)) (lf 140203907735787)) (node (node (lf 47832447049751) (lf 2064508) (lf 47832447049751) (lf 47832447049751)) (node (lf 16980123837) (lf 747682759690207244) (lf 16980123837) (lf 16980123837)) (node (lf 12691900407449987481672) (lf 90169483231246) (lf 12691900407449987481672) (lf 12691900407449987481672)) (lf 9298276040562678857908)) (node (node (lf 1026919682631049348) (lf 139650862661696) (lf 1026919682631049348) (lf 1026919682631049348)) (node (lf 126458200121478) (lf 1130538756333289492) (lf 126458200121478) (lf 126458200121478)) (node (lf 1040479) (lf 8560172045895129923620) (lf 1040479) (lf 1040479)) (lf 1007731))) (node (node (node (lf 11074183301) (lf 3211569) (lf 11074183301) (lf 11074183301)) (node (lf 12282388627) (lf 112162400469046) (lf 12282388627) (lf 12282388627)) (node (lf 7449698319) (lf 1130537660042870852) (lf 7449698319) (lf 7449698319)) (node (lf 136904835915977) (lf 127557845188696) (lf 136904835915977) (lf 136904835915977))) (node (node (lf 7527046286980775231620) (lf 3228009) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 66524816023605) (lf 7379562419573154644020) (lf 66524816023605) (lf 66524816023605)) (node (lf 9003002018649834406036) (lf 9002749773083725561864) (lf 9003002018649834406036) (lf 9003002018649834406036)) (lf 7584211025)) (node (node (lf 237595) (lf 105563719991326) (lf 237595) (lf 237595)) (node (lf 8523341871) (lf 1107970729880502284) (lf 8523341871) (lf 8523341871)) (node (lf 778333) (lf 9076770939857856561166) (lf 778333) (lf 778333)) (lf 136905775440087)) (node (node (lf 1035927981531652230) (lf 136353804124246) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 48933166948361) (lf 1130537656955863062) (lf 48933166948361) (lf 48933166948361)) (node (lf 15101321425) (lf 101166210285606) (lf 15101321425) (lf 15101321425)) (lf 14093884496544365527102))) (node (node (node (lf 10134560903) (lf 3506497) (lf 10134560903) (lf 10134560903)) (node (lf 134702591025331) (lf 117661166649416) (lf 134702591025331) (lf 134702591025331)) (node (lf 62128917192781) (lf 1130538759688732742) (lf 62128917192781) (lf 62128917192781)) (lf 1925323)) (node (node (lf 1543675923) (lf 3424633) (lf 1543675923) (lf 1543675923)) (node (lf 516147) (lf 9372081002112122585152) (lf 516147) (lf 516147)) (node (lf 135804250415315) (lf 8560262102494514708488) (lf 135804250415315) (lf 135804250415315)) (lf 9224480056519836713138)) (node (node (lf 10551960965571011592206) (lf 98967723868206) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 1613893) (lf 936833944174329870) (lf 1613893) (lf 1613893)) (node (lf 2056403) (lf 135249863294996) (lf 2056403) (lf 2056403)) (lf 2039929)) (node (node (lf 127555698196616) (lf 117658213859356) (lf 127555698196616) (lf 127555698196616)) (node (lf 119311039013061) (lf 16845668388) (lf 119311039013061) (lf 119311039013061)) (node (lf 7047258181) (lf 7969885253729721565240) (lf 7047258181) (lf 7047258181)) (lf 3482023))) (node (node (node (lf 145140366778372) (lf 3359055) (lf 145140366778372) (lf 145140366778372)) (node (lf 9002857884217955877012) (lf 136355548954736) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 12470512451469814947858) (lf 1130534362850115672) (lf 12470512451469814947858) (lf 12470512451469814947858)) (lf 16980418733)) (node (node (lf 99516339626131) (lf 3506559) (lf 99516339626131) (lf 99516339626131)) (node (lf 2056363) (lf 698139315229851656) (lf 2056363) (lf 2056363)) (node (lf 9076798002144061571222) (lf 130851279847436) (lf 9076798002144061571222) (lf 9076798002144061571222)) (lf 134706483601589)) (node (node (lf 123158188507292) (lf 138550545711156) (lf 123158188507292) (lf 123158188507292)) (node (lf 1026937276696404100) (lf 1130485979774369812) (lf 1026937276696404100) (lf 1026937276696404100)) (node (lf 15101305037) (lf 9076734915458884042774) (lf 15101305037) (lf 15101305037)) (lf 136905775554745)) (node (node (lf 3154468903) (lf 139648580960286) (lf 3154468903) (lf 3154468903)) (node (lf 630859) (lf 1107976778201088038) (lf 630859) (lf 630859)) (node (lf 7449944167) (lf 108864805060676) (lf 7449944167) (lf 7449944167)) (lf 3293461))))) (node (node (node (node (node (lf 90119) (lf 3326231) (lf 90119) (lf 90119)) (node (lf 7449468967) (lf 116559775957036) (lf 7449468967) (lf 7449468967)) (node (lf 128656552321162) (lf 1130511270958104632) (lf 128656552321162) (lf 128656552321162)) (node (lf 7449927751) (lf 8560262135479863541828) (lf 7449927751) (lf 7449927751))) (node (node (lf 1006739467) (lf 3342675) (lf 1006739467) (lf 1006739467)) (node (lf 65424767508519) (lf 139654889193596) (lf 65424767508519) (lf 65424767508519)) (node (lf 14430134419) (lf 14496784472) (lf 14430134419) (lf 14430134419)) (lf 1080992568731861164)) (node (node (lf 117110136348821) (lf 1425454) (lf 117110136348821) (lf 117110136348821)) (node (lf 4362575901) (lf 936833943771676680) (lf 4362575901) (lf 4362575901)) (node (lf 53332287348821) (lf 9076473702282449567758) (lf 53332287348821) (lf 53332287348821)) (lf 136905641205941)) (node (node (lf 1315079681447600132) (lf 116560447045686) (lf 1315079681447600132) (lf 1315079681447600132)) (node (lf 47833655336967) (lf 882790749048438804) (lf 47833655336967) (lf 47833655336967)) (node (lf 14832803997) (lf 9076897045045469675542) (lf 14832803997) (lf 14832803997)) (lf 136905641238713))) (node (node (node (lf 4630618117) (lf 3260709) (lf 4630618117) (lf 4630618117)) (node (lf 7583834159) (lf 100067638165556) (lf 7583834159) (lf 7583834159)) (node (lf 14027432077) (lf 16845832248) (lf 14027432077) (lf 14027432077)) (node (lf 1908841) (lf 130855172161606) (lf 1908841) (lf 1908841))) (node (node (lf 95118293049483) (lf 3375457) (lf 95118293049483) (lf 95118293049483)) (node (lf 135801968320663) (lf 9371765740242601426990) (lf 135801968320663) (lf 135801968320663)) (node (lf 134704470319253) (lf 1130538762775740532) (lf 134704470319253) (lf 134704470319253)) (lf 140203773485231)) (node (node (lf 100615985488007) (lf 105563585773596) (lf 100615985488007) (lf 100615985488007)) (node (lf 16980091053) (lf 891797947766325260) (lf 16980091053) (lf 16980091053)) (node (lf 136904298930391) (lf 107761669537806) (lf 136904298930391) (lf 136904298930391)) (lf 66528440148023)) (node (node (lf 1324114368627269638) (lf 138551887888456) (lf 1324114368627269638) (lf 1324114368627269638)) (node (lf 40136939708425) (lf 882790749182656534) (lf 40136939708425) (lf 40136939708425)) (node (lf 15101321375) (lf 9002902910864219226148) (lf 15101321375) (lf 15101321375)) (lf 2056427))) (node (node (node (lf 1006706695) (lf 3424565) (lf 1006706695) (lf 1006706695)) (node (lf 31339638579221) (lf 138550679928886) (lf 31339638579221) (lf 31339638579221)) (node (lf 12322920488879407054862) (lf 936857584546742342) (lf 12322920488879407054862) (lf 12322920488879407054862)) (node (lf 16175145189) (lf 134155988795496) (lf 16175145189) (lf 16175145189))) (node (node (lf 3154370575) (lf 3285391) (lf 3154370575) (lf 3154370575)) (node (lf 12416639157) (lf 9298059832039456702516) (lf 12416639157) (lf 12416639157)) (node (lf 65426915254343) (lf 7674728314962298044424) (lf 65426915254343) (lf 65426915254343)) (lf 132507192074449)) (node (node (lf 1269899) (lf 136350046027806) (lf 1269899) (lf 1269899)) (node (lf 17114341567) (lf 698140415144149006) (lf 17114341567) (lf 17114341567)) (node (lf 104576584825608356753915930) (lf 135249460641806) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (lf 135805995245751)) (node (node (lf 15637880999) (lf 138555109113976) (lf 15637880999) (lf 15637880999)) (node (lf 57730333745161) (lf 747687708499165220) (lf 57730333745161) (lf 57730333745161)) (node (lf 942183) (lf 114360350015526) (lf 942183) (lf 942183)) (lf 1148555359906676926))) (node (node (node (lf 13355835527) (lf 3227973) (lf 13355835527) (lf 13355835527)) (node (lf 103916265447573) (lf 131955086458956) (lf 103916265447573) (lf 103916265447573)) (node (lf 132506252353741) (lf 1044949473161969744) (lf 132506252353741) (lf 132506252353741)) (lf 16175161517)) (node (node (lf 14161191059) (lf 3391869) (lf 14161191059) (lf 14161191059)) (node (lf 1548459) (lf 9371909869724328706120) (lf 1548459) (lf 1548459)) (node (lf 119311441649815) (lf 135249057988616) (lf 119311441649815) (lf 119311441649815)) (lf 68727597867093)) (node (node (lf 12819095703) (lf 116559910174766) (lf 12819095703) (lf 12819095703)) (node (lf 11953940561512800755716) (lf 1130531059349127182) (lf 11953940561512800755716) (lf 11953940561512800755716)) (node (lf 6510321749) (lf 91269531746326) (lf 6510321749) (lf 6510321749)) (lf 66528440295481)) (node (node (lf 11745452171) (lf 94568603549726) (lf 11745452171) (lf 11745452171)) (node (lf 128106595131529) (lf 1130512369261789222) (lf 128106595131529) (lf 128106595131529)) (node (lf 1908965) (lf 9076770962947600744504) (lf 1908965) (lf 1908965)) (lf 3227913)))) (node (node (node (node (lf 1204357) (lf 3473693) (lf 1204357) (lf 1204357)) (node (lf 96218744414351) (lf 139649520484396) (lf 96218744414351) (lf 96218744414351)) (node (lf 12249052440094493458500) (lf 1130517868027969592) (lf 12249052440094493458500) (lf 12249052440094493458500)) (node (lf 6912794663) (lf 130855037943876) (lf 6912794663) (lf 6912794663))) (node (node (lf 11476787339) (lf 3424599) (lf 11476787339) (lf 11476787339)) (node (lf 93696104730989123407855638) (lf 7379481342685233922078) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 51133264076869) (lf 1099005862830047336) (lf 51133264076869) (lf 51133264076869)) (lf 1957999)) (node (node (lf 954862087519248530) (lf 1638472) (lf 954862087519248530) (lf 954862087519248530)) (node (lf 8389107765) (lf 1098963530357309448) (lf 8389107765) (lf 8389107765)) (node (lf 66526963769431) (lf 7231862345302922264590) (lf 66526963769431) (lf 66526963769431)) (lf 139104664330421)) (node (node (lf 12148121765) (lf 139650191573046) (lf 12148121765) (lf 12148121765)) (node (lf 118210990497927) (lf 936833944576983060) (lf 118210990497927) (lf 118210990497927)) (node (lf 6510338135) (lf 7969741127546529169444) (lf 6510338135) (lf 6510338135)) (lf 1121531563521933496))) (node (node (node (lf 9463472261) (lf 3211559) (lf 9463472261) (lf 9463472261)) (node (lf 167133284139052) (lf 116560312827956) (lf 167133284139052) (lf 167133284139052)) (node (lf 5436432455) (lf 1130517868833275972) (lf 5436432455) (lf 5436432455)) (node (lf 13282160193960349040712) (lf 9002983999846767853648) (lf 13282160193960349040712) (lf 13282160193960349040712))) (node (node (lf 112710479093893) (lf 3514795) (lf 112710479093893) (lf 112710479093893)) (node (lf 9076626847213796245654) (lf 9150485876150976970798) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 119311307415701) (lf 16846340214) (lf 119311307415701) (lf 119311307415701)) (lf 1080995317913796782)) (node (node (lf 819742003734659206) (lf 131951865233436) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 4362592303) (lf 972862741059141644) (lf 4362592303) (lf 4362592303)) (node (lf 136903762026697) (lf 9076689875064563744782) (lf 136903762026697) (lf 136903762026697)) (lf 113038991888536552793096246)) (node (node (lf 15503581351) (lf 136353133035596) (lf 15503581351) (lf 15503581351)) (node (lf 57730333745223) (lf 936833944711200790) (lf 57730333745223) (lf 57730333745223)) (node (lf 1843297) (lf 8560262117887677497380) (lf 1843297) (lf 1843297)) (lf 14020088513050675216444))) (node (node (node (lf 1543626759) (lf 3277113) (lf 1543626759) (lf 1543626759)) (node (lf 31339638464533) (lf 116561118134336) (lf 31339638464533) (lf 31339638464533)) (node (lf 6510223437) (lf 1044943975603830854) (lf 6510223437) (lf 6510223437)) (lf 136905372803273)) (node (node (lf 783713206178758790) (lf 3195253) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 16711622839) (lf 7896107283534492270646) (lf 16711622839) (lf 16711622839)) (node (lf 65426781003799) (lf 7674737322161552801800) (lf 65426781003799) (lf 65426781003799)) (lf 7852679219)) (node (node (lf 10478164998020038606860) (lf 98967589650476) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 12819226783) (lf 1130494775464869902) (lf 12819226783) (lf 12819226783)) (node (lf 2056413) (lf 107762072190996) (lf 2056413) (lf 2056413)) (lf 135805189939383)) (node (node (lf 15637717129) (lf 94568469331996) (lf 15637717129) (lf 15637717129)) (node (lf 110514274869385) (lf 1130512369127571492) (lf 110514274869385) (lf 110514274869385)) (node (lf 1990885) (lf 134151559610406) (lf 1990885) (lf 1990885)) (lf 3195139))) (node (node (node (lf 7305658333200028598407) (lf 3162439) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 103915996881045) (lf 131955623329876) (lf 103915996881045) (lf 103915996881045)) (node (lf 131955422757064) (lf 1130537660848177232) (lf 131955422757064) (lf 131955422757064)) (lf 16980517093)) (node (node (lf 7748434236364146507923) (lf 3506557) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 1564843) (lf 85221547401228) (lf 1564843) (lf 1564843)) (node (lf 135804116164759) (lf 90169349013516) (lf 135804116164759) (lf 135804116164759)) (lf 112434676557187077582389332)) (node (node (lf 8191210140077751713934) (lf 138550143057966) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 125907840344261) (lf 1130537656418992142) (lf 125907840344261) (lf 125907840344261)) (node (lf 6241820749) (lf 9076626829067826954262) (lf 6241820749) (lf 6241820749)) (lf 66528305946681)) (node (node (lf 3020201997) (lf 105563719991326) (lf 3020201997) (lf 3020201997)) (node (lf 8560262142083443769540) (lf 1130522264866586662) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 2007269) (lf 130854232637496) (lf 2007269) (lf 2007269)) (lf 3178765)))) (node (node (node (node (lf 80273610948740) (lf 3408159) (lf 80273610948740) (lf 80273610948740)) (node (lf 131404458745999) (lf 109962840309806) (lf 131404458745999) (lf 131404458745999)) (node (lf 14027432139) (lf 1130531062167699512) (lf 14027432139) (lf 14027432139)) (node (lf 15638257831) (lf 8560226107782356140102) (lf 15638257831) (lf 15638257831))) (node (node (lf 24740957888523) (lf 3277145) (lf 24740957888523) (lf 24740957888523)) (node (lf 105015777091751) (lf 9150485875051465343020) (lf 105015777091751) (lf 105015777091751)) (node (lf 64327135043605) (lf 16846225512) (lf 64327135043605) (lf 64327135043605)) (lf 7584210991)) (node (node (lf 1237015) (lf 1835104) (lf 1237015) (lf 1237015)) (node (lf 12953559221) (lf 698139315498287116) (lf 12953559221) (lf 12953559221)) (node (lf 66526963769417) (lf 8781388847497343172622) (lf 66526963769417) (lf 66526963769417)) (lf 9298276040563618382004)) (node (node (lf 15369412773) (lf 131954281152576) (lf 15369412773) (lf 15369412773)) (node (lf 117661167575174) (lf 1098963531162615828) (lf 117661167575174) (lf 117661167575174)) (node (lf 778327) (lf 7969822192339821985828) (lf 778327) (lf 778327)) (lf 1121530463204868280))) (node (node (node (lf 10000375941) (lf 3326247) (lf 10000375941) (lf 10000375941)) (node (lf 12282405043) (lf 139650057355316) (lf 12282405043) (lf 12282405043)) (node (lf 7449747471) (lf 1071964473856475204) (lf 7449747471) (lf 7449747471)) (node (lf 136905372803303) (lf 130855843250256) (lf 136905372803303) (lf 136905372803303))) (node (node (lf 918820095354028164) (lf 3309923) (lf 918820095354028164) (lf 918820095354028164)) (node (lf 35737953558581) (lf 7379517383576880857140) (lf 35737953558581) (lf 35737953558581)) (node (lf 134704470204565) (lf 82472499068936) (lf 134704470204565) (lf 134704470204565)) (lf 1974385)) (node (node (lf 963870386419851398) (lf 95668115193886) (lf 963870386419851398) (lf 963870386419851398)) (node (lf 4228309023) (lf 1130534357749841932) (lf 4228309023) (lf 4228309023)) (node (lf 1117012018962530504) (lf 114358739402766) (lf 1117012018962530504) (lf 1117012018962530504)) (lf 140204444672231)) (node (node (lf 100617059360903) (lf 136353669906516) (lf 100617059360903) (lf 100617059360903)) (node (lf 57729796874309) (lf 1130531059885998102) (lf 57729796874309) (lf 57729796874309)) (node (lf 1585320401457315920) (lf 8781695104366632828964) (lf 1585320401457315920) (lf 1585320401457315920)) (lf 14093884496544902529118))) (node (node (node (lf 4764917767) (lf 3350935) (lf 4764917767) (lf 4764917767)) (node (lf 93091568025198314593337364) (lf 138551351017536) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 7584096337) (lf 1098987171132375110) (lf 7584096337) (lf 7584096337)) (lf 9150666052579048063176)) (node (node (lf 95668115988614) (lf 3252619) (lf 95668115988614) (lf 95668115988614)) (node (lf 16711688377) (lf 9298122883533751631926) (lf 16711688377) (lf 16711688377)) (node (lf 103367511405016791359471638) (lf 7969930263337716285448) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (lf 16577880275)) (node (node (lf 14832345229) (lf 131952938975276) (lf 14832345229) (lf 14832345229)) (node (lf 1441187619047702584) (lf 1130511268139532302) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 2056415) (lf 118757188632596) (lf 2056415) (lf 2056415)) (lf 9150697582724241866934)) (node (node (lf 127554490237064) (lf 109961632350236) (lf 127554490237064) (lf 127554490237064)) (node (lf 128107668906183) (lf 1098968479434702884) (lf 128107668906183) (lf 128107668906183)) (node (lf 133056612319460) (lf 7969876246530466807864) (lf 133056612319460) (lf 133056612319460)) (lf 3350935))) (node (node (node (lf 1188989884648439812) (lf 3342663) (lf 1188989884648439812) (lf 1188989884648439812)) (node (lf 9002857885867424759972) (lf 131955757547606) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 1728595) (lf 16846028880) (lf 1728595) (lf 1728595)) (lf 16980517037)) (node (node (lf 46732801187861) (lf 3408255) (lf 46732801187861) (lf 46732801187861)) (node (lf 1466523) (lf 135250333098102) (lf 1466523) (lf 1466523)) (node (lf 135804116066455) (lf 7969930265536739541004) (lf 135804116066455) (lf 135804116066455)) (lf 136905641320629)) (node (node (lf 15101075613) (lf 116560312827956) (lf 15101075613) (lf 15101075613)) (node (lf 1026937276964864197) (lf 10403037198) (lf 1026937276964864197) (lf 1026937276964864197)) (node (lf 6241755165) (lf 7674737329858134196246) (lf 6241755165) (lf 6241755165)) (lf 13872496542763149099064)) (node (node (lf 11611185293) (lf 131951999451166) (lf 11611185293) (lf 11611185293)) (node (lf 8560262142083443769480) (lf 1130534359494672422) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 16443547813) (lf 7969885260326791331908) (lf 16443547813) (lf 16443547813)) (lf 3162383)))) (node (node (node (node (lf 2483101701) (lf 3522847) (lf 2483101701) (lf 2483101701)) (node (lf 1071961176664260750) (lf 131953073193006) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 13758980237) (lf 1130537659237564472) (lf 13758980237) (lf 13758980237)) (node (lf 16577781959) (lf 8560262136579375169606) (lf 16577781959) (lf 16577781959))) (node (node (lf 9887797112474035109892) (lf 3473755) (lf 9887797112474035109892) (lf 9887797112474035109892)) (node (lf 135802102669479) (lf 7896026214343152943150) (lf 135802102669479) (lf 135802102669479)) (node (lf 134704738771155) (lf 1130538762373087342) (lf 134704738771155) (lf 134704738771155)) (lf 132507192090799)) (node (node (lf 10256777031044682629126) (lf 2080894) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 12685058221) (lf 1130494775330652172) (lf 12685058221) (lf 12685058221)) (node (lf 123709622509781) (lf 91268994875406) (lf 123709622509781) (lf 123709622509781)) (lf 2023543)) (node (node (lf 1368103) (lf 112163608428616) (lf 1368103) (lf 1368103)) (node (lf 1646665) (lf 16845537300) (lf 1646665) (lf 1646665)) (node (lf 778271) (lf 107763145932836) (lf 778271) (lf 778271)) (lf 1007723))) (node (node (node (lf 13221666949) (lf 3244337) (lf 13221666949) (lf 13221666949)) (node (lf 16308953267) (lf 116560447045686) (lf 16308953267) (lf 16308953267)) (node (lf 6375923727) (lf 1107993270875504708) (lf 6375923727) (lf 6375923727)) (node (lf 16712016103) (lf 130856380121176) (lf 16712016103) (lf 16712016103))) (node (node (lf 918828892453707908) (lf 3260777) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 11511308769138242404404) (lf 7822320306140008218676) (lf 11511308769138242404404) (lf 11511308769138242404404)) (node (lf 9002984002601856041108) (lf 90169080578056) (lf 9002984002601856041108) (lf 9002984002601856041108)) (lf 7584161873)) (node (node (lf 253979) (lf 109961766567966) (lf 253979) (lf 253979)) (node (lf 8523341855) (lf 1130538755796418572) (lf 8523341855) (lf 8523341855)) (node (lf 761939) (lf 118756785979406) (lf 761939) (lf 761939)) (lf 136905775440055)) (node (node (lf 12416508069) (lf 136354475212896) (lf 12416508069) (lf 12416508069)) (node (lf 57729259970569) (lf 1107970730551590934) (lf 57729259970569) (lf 57729259970569)) (node (lf 15101305049) (lf 107763280150566) (lf 15101305049) (lf 15101305049)) (lf 115457101795695841518534718))) (node (node (node (lf 11208302727) (lf 3522881) (lf 11208302727) (lf 11208302727)) (node (lf 99517816152213) (lf 136352864600136) (lf 99517816152213) (lf 99517816152213)) (node (lf 62128917192777) (lf 13288824902) (lf 62128917192777) (lf 62128917192777)) (lf 16040943819)) (node (node (lf 5570207763) (lf 3449251) (lf 5570207763) (lf 5570207763)) (node (lf 516123) (lf 7896161336625625464904) (lf 516123) (lf 516123)) (node (lf 119311441748119) (lf 118756383326216) (lf 119311441748119) (lf 119311441748119)) (lf 2007157)) (node (node (lf 10551960982613777399830) (lf 100067235512366) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 46734412161093) (lf 1130517865209397262) (lf 46734412161093) (lf 46734412161093)) (node (lf 1728667) (lf 7305649325995941199894) (lf 1728667) (lf 1728667)) (lf 66528440393833)) (node (node (lf 3154485291) (lf 131951865233436) (lf 3154485291) (lf 3154485291)) (node (lf 128107132035269) (lf 1130504672680280102) (lf 128107132035269) (lf 128107132035269)) (node (lf 7047258149) (lf 9076689898154307928120) (lf 7047258149) (lf 7047258149)) (lf 3514795))) (node (node (node (lf 13490004103) (lf 3457359) (lf 13490004103) (lf 13490004103)) (node (lf 9002857885867424645268) (lf 138554572243056) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 14430150867) (lf 1098997066737025112) (lf 14430150867) (lf 14430150867)) (lf 15369609389)) (node (node (lf 117108525670547) (lf 3539327) (lf 117108525670547) (lf 117108525670547)) (node (lf 2056347) (lf 738675560167014408) (lf 2056347) (lf 2056347)) (node (lf 9076770979996205891734) (lf 6051198666989325418510) (lf 9076770979996205891734) (lf 9076770979996205891734)) (lf 139104933028069)) (node (node (lf 123158188507292) (lf 139650057355316) (lf 123158188507292) (lf 123158188507292)) (node (lf 1026937276964839556) (lf 738675560972320788) (lf 1026937276964839556) (lf 1026937276964839556)) (node (lf 16980386013) (lf 114359276273686) (lf 16980386013) (lf 16980386013)) (lf 136905775456473)) (node (node (lf 3154468879) (lf 95669054717996) (lf 3154468879) (lf 3154468879)) (node (lf 7181279307) (lf 1130538757541249062) (lf 7181279307) (lf 7181279307)) (node (lf 7986815079) (lf 7969930296323065118788) (lf 7986815079) (lf 7986815079)) (lf 3326229))))) (node (node (node (node (node (lf 1161938600137375748) (lf 3375389) (lf 1161938600137375748) (lf 1161938600137375748)) (node (lf 7449600047) (lf 117659287601196) (lf 7449600047) (lf 7449600047)) (node (lf 1679437) (lf 891813891691561016) (lf 1679437) (lf 1679437)) (node (lf 7449927719) (lf 9002983993249698086980) (lf 7449927719) (lf 7449927719))) (node (node (lf 9597722763) (lf 3424597) (lf 9597722763) (lf 9597722763)) (node (lf 65424767508503) (lf 7379481341585722294300) (lf 65424767508503) (lf 65424767508503)) (node (lf 16309182611) (lf 16846094424) (lf 16309182611) (lf 16309182611)) (lf 1135039063197843628)) (node (node (lf 117110136283269) (lf 1474612) (lf 117110136283269) (lf 117110136283269)) (node (lf 8389140541) (lf 972862740790706184) (lf 8389140541) (lf 8389140541)) (node (lf 48934106603593) (lf 82472901722126) (lf 48934106603593) (lf 48934106603593)) (lf 136905641074869)) (node (node (lf 1315106069726666756) (lf 131953610063926) (lf 1315106069726666756) (lf 1315106069726666756)) (node (lf 6912925767) (lf 1130511268542185492) (lf 6912925767) (lf 6912925767)) (node (lf 16980353229) (lf 134150485868566) (lf 16980353229) (lf 16980353229)) (lf 136905641107641))) (node (node (node (lf 2483200005) (lf 3309861) (lf 2483200005) (lf 2483200005)) (node (lf 7583834157) (lf 105565196386356) (lf 7583834157) (lf 7583834157)) (node (lf 14832738501) (lf 891820488761327684) (lf 14832738501) (lf 14832738501)) (node (lf 66528037642313) (lf 134153707094086) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 112710479093899) (lf 3408225) (lf 112710479093899) (lf 112710479093899)) (node (lf 7010591510958326464662) (lf 7527172397661583638574) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 134705007239381) (lf 16375832692) (lf 134705007239381) (lf 134705007239381)) (lf 140203773452463)) (node (node (lf 118208171532423) (lf 109961632350236) (lf 118208171532423) (lf 118208171532423)) (node (lf 16980091037) (lf 1130512367516958732) (lf 16980091037) (lf 16980091037)) (node (lf 136903762043081) (lf 7674737325460087685134) (lf 136903762043081) (lf 136903762043081)) (lf 69826975260727)) (node (node (lf 1324114369164140550) (lf 139651399532616) (lf 1324114369164140550) (lf 1324114369164140550)) (node (lf 48933703852103) (lf 1130511268676403222) (lf 48933703852103) (lf 48933703852103)) (node (lf 17114587351) (lf 9076689887159191650340) (lf 17114587351) (lf 17114587351)) (lf 2072701))) (node (node (node (lf 1543577607) (lf 3424567) (lf 1543577607) (lf 1543577607)) (node (lf 64325255864371) (lf 139650191573046) (lf 64325255864371) (lf 64325255864371)) (node (lf 12322920488879004368910) (lf 1130517868967493702) (lf 12322920488879004368910) (lf 12322920488879004368910)) (node (lf 136904835899593) (lf 135255500439656) (lf 136904835899593) (lf 136904835899593))) (node (node (lf 9961448981879698046982) (lf 3375473) (lf 9961448981879698046982) (lf 9961448981879698046982)) (node (lf 136901614297269) (lf 9372080995515052818484) (lf 136901614297269) (lf 136901614297269)) (node (lf 48934106488855) (lf 7969876220142187741192) (lf 48934106488855) (lf 48934106488855)) (lf 16175145169)) (node (node (lf 1286173) (lf 138549069316126) (lf 1286173) (lf 1286173)) (node (lf 12819292335) (lf 1130485979371716622) (lf 12819292335) (lf 12819292335)) (node (lf 1827037) (lf 82473304375316) (lf 1827037) (lf 1827037)) (lf 140204310323415)) (node (node (lf 15637733513) (lf 139654620758136) (lf 15637733513) (lf 15637733513)) (node (lf 114912455614661) (lf 828752501791981604) (lf 114912455614661) (lf 114912455614661)) (node (lf 1594336947366314084) (lf 118758396592166) (lf 1594336947366314084) (lf 1594336947366314084)) (lf 9408965512754617893054))) (node (node (node (lf 11208417415) (lf 3260741) (lf 11208417415) (lf 11208417415)) (node (lf 101716973625493) (lf 138552156323916) (lf 101716973625493) (lf 101716973625493)) (node (lf 132506252353737) (lf 1071971070926241872) (lf 132506252353737) (lf 132506252353737)) (lf 16980467917)) (node (node (lf 12013723795) (lf 3416479) (lf 12013723795) (lf 12013723795)) (node (lf 1548443) (lf 9150666034429723279432) (lf 1548443) (lf 1548443)) (node (lf 135804250415255) (lf 82472767504396) (lf 135804250415255) (lf 135804250415255)) (lf 68727597867061)) (node (node (lf 14966579351) (lf 117659421818926) (lf 14966579351) (lf 14966579351)) (node (lf 11953940565910847266820) (lf 1071941932995690510) (lf 11953940565910847266820) (lf 11953940565910847266820)) (node (lf 6510321741) (lf 7305739397988488773654) (lf 6510321741) (lf 6510321741)) (lf 66528440164409)) (node (node (lf 15772016811) (lf 95668115193886) (lf 15772016811) (lf 15772016811)) (node (lf 128107668971721) (lf 936839992360697894) (lf 128107668971721) (lf 128107668971721)) (node (lf 16443580645) (lf 118759604551736) (lf 16443580645) (lf 16443580645)) (lf 3260681)))) (node (node (node (node (lf 1138823) (lf 3490077) (lf 1138823) (lf 1138823)) (node (lf 131403384971431) (lf 98967723868206) (lf 131403384971431) (lf 131403384971431)) (node (lf 12249052440094493458444) (lf 972878684984377400) (lf 12249052440094493458444) (lf 12249052440094493458444)) (node (lf 16040927463) (lf 134153572876356) (lf 16040927463) (lf 16040927463))) (node (node (lf 13624270987) (lf 3490135) (lf 13624270987) (lf 13624270987)) (node (lf 101717107957927) (lf 7379481350381815316524) (lf 101717107957927) (lf 101717107957927)) (node (lf 64327403610181) (lf 1108013062084804712) (lf 64327403610181) (lf 64327403610181)) (lf 69826572574827)) (node (node (lf 954862087049461892) (lf 1671244) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 4094009373) (lf 10402988040) (lf 4094009373) (lf 4094009373)) (node (lf 66526426882121) (lf 7305649321597894688782) (lf 66526426882121) (lf 66526426882121)) (lf 134705544077493)) (node (node (lf 11611185285) (lf 109964048269376) (lf 11611185285) (lf 11611185285)) (node (lf 127007083520135) (lf 1044920335634071572) (lf 127007083520135) (lf 127007083520135)) (node (lf 794719) (lf 8781397866791225835556) (lf 794719) (lf 794719)) (lf 1121531563521802424))) (node (node (node (lf 10000343173) (lf 3227943) (lf 10000343173) (lf 10000343173)) (node (lf 1466419) (lf 131953475846196) (lf 1466419) (lf 1466419)) (node (lf 6376005703) (lf 972885282054144068) (lf 6376005703) (lf 6376005703)) (node (lf 13282196222757368004680) (lf 9076770976141740277840) (lf 13282196222757368004680) (lf 13282196222757368004680))) (node (node (lf 112711552835717) (lf 3539297) (lf 112711552835717) (lf 112711552835717)) (node (lf 9076653869361651826838) (lf 9371846805035894243374) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 134704738771093) (lf 8781289765007005958152) (lf 134704738771093) (lf 134704738771093)) (lf 1144046262788374702)) (node (node (lf 963857191810515078) (lf 136349911810076) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 4362592287) (lf 1130522263121756172) (lf 4362592287) (lf 4362592287)) (node (lf 136904298930377) (lf 108861181181966) (lf 136904298930377) (lf 136904298930377)) (lf 140204444672243)) (node (node (lf 12282290311) (lf 138552156323916) (lf 12282290311) (lf 12282290311)) (node (lf 48933166964745) (lf 972862741730230294) (lf 48933166964745) (lf 48933166964745)) (node (lf 12986944728738600517712) (lf 8781623046772594769956) (lf 12986944728738600517712) (lf 12986944728738600517712)) (lf 1711436586065559612))) (node (node (node (lf 2617368583) (lf 3359035) (lf 2617368583) (lf 2617368583)) (node (lf 64325255864357) (lf 117660629778496) (lf 64325255864357) (lf 64325255864357)) (node (lf 7583965261) (lf 1130531063107223622) (lf 7583965261) (lf 7583965261)) (lf 16712081641)) (node (node (lf 86871016292486) (lf 3277173) (lf 86871016292486) (lf 86871016292486)) (node (lf 12953526453) (lf 9150485880549023481910) (lf 12953526453) (lf 12953526453)) (node (lf 65426780905495) (lf 7969885227341442498568) (lf 65426780905495) (lf 65426780905495)) (lf 16577896691)) (node (node (lf 85837127663780156267462668) (lf 105564659515436) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 17114325167) (lf 828747553117241358) (lf 17114325167) (lf 17114325167)) (node (lf 1810587) (lf 108861583835156) (lf 1810587) (lf 1810587)) (lf 9372063017957968363734)) (node (node (lf 15637880969) (lf 95667980976156) (lf 15637880969) (lf 15637880969)) (node (lf 119311039013063) (lf 972867689868099620) (lf 119311039013063) (lf 119311039013063)) (node (lf 1925351) (lf 135251071254566) (lf 1925351) (lf 1925351)) (lf 3219847))) (node (node (node (lf 1122313) (lf 3211591) (lf 1122313) (lf 1122313)) (node (lf 134702859460773) (lf 136353669906516) (lf 134702859460773) (lf 134702859460773)) (node (lf 131956429430988) (lf 1107999867945271376) (lf 131956429430988) (lf 131956429430988)) (lf 16175112397)) (node (node (lf 1220629) (lf 3539325) (lf 1220629) (lf 1220629)) (node (lf 1564827) (lf 85221681618958) (lf 1564827) (lf 1564827)) (node (lf 135804653068487) (lf 101164465455116) (lf 135804653068487) (lf 135804653068487)) (lf 112434528969722038816768052)) (node (node (lf 12953313437) (lf 139649654702126) (lf 12953313437) (lf 12953313437)) (node (lf 112713432342661) (lf 1107970730014720014) (lf 112713432342661) (lf 112713432342661)) (node (lf 8389369941) (lf 101165136543766) (lf 8389369941) (lf 8389369941)) (lf 66527500640313)) (node (node (lf 11068316684945203691532) (lf 109961766567966) (lf 11068316684945203691532) (lf 11068316684945203691532)) (node (lf 7969930299079227113608) (lf 1044926383417786406) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 1876165) (lf 134152767569976) (lf 1876165) (lf 1876165)) (lf 3195149)))) (node (node (node (node (lf 1089541) (lf 3440927) (lf 1089541) (lf 1089541)) (node (lf 855780147877691534) (lf 112161863598126) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 114912724082829) (lf 1071957876786708536) (lf 114912724082829) (lf 114912724082829)) (node (lf 16577847527) (lf 9002947965552190685254) (lf 16577847527) (lf 16577847527))) (node (node (lf 42333143932933) (lf 3342681) (lf 42333143932933) (lf 42333143932933)) (node (lf 105015777091735) (lf 9298113870836938735660) (lf 105015777091735) (lf 105015777091735)) (node (lf 102762974726248130400632900) (lf 1099009161364930670) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (lf 8523735147)) (node (node (lf 30238650327059) (lf 1966192) (lf 30238650327059) (lf 30238650327059)) (node (lf 12953559213) (lf 698140415009931276) (lf 12953559213) (lf 12953559213)) (node (lf 12691900407449987498068) (lf 9002749776382260445198) (lf 12691900407449987498068) (lf 12691900407449987498068)) (lf 9150688575524852891828)) (node (node (lf 99517413499013) (lf 136352327729216) (lf 99517413499013) (lf 99517413499013)) (node (lf 126457260597382) (lf 1130537656821645332) (lf 126457260597382) (lf 126457260597382)) (node (lf 8523604055) (lf 101166076067876) (lf 8523604055) (lf 8523604055)) (lf 1024123))) (node (node (node (lf 11074117765) (lf 3457325) (lf 11074117765) (lf 11074117765)) (node (lf 12148170899) (lf 105565330604086) (lf 12148170899) (lf 12148170899)) (node (lf 7449698375) (lf 1130534361507938372) (lf 7449698375) (lf 7449698375)) (node (lf 132506789404873) (lf 134154378182736) (lf 132506789404873) (lf 132506789404873))) (node (node (lf 918828891447050372) (lf 3178857) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 66524279136309) (lf 7896026217641687826484) (lf 66524279136309) (lf 66524279136309)) (node (lf 9003002018649834406084) (lf 6789140484234552836104) (lf 9003002018649834406084) (lf 9003002018649834406084)) (lf 62129856913489)) (node (node (lf 7896026205551422750854) (lf 98966650126366) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 8523341879) (lf 1098963530625744908) (lf 8523341879) (lf 8523341879)) (node (lf 1117015867454570696) (lf 8560262105793049591822) (lf 1117015867454570696) (lf 1117015867454570696)) (lf 140204444672215)) (node (node (lf 127005875364007) (lf 138552693194836) (lf 127005875364007) (lf 127005875364007)) (node (lf 44535120437257) (lf 1071941933532561430) (lf 44535120437257) (lf 44535120437257)) (node (lf 1585320401323098192) (lf 127554355527716) (lf 1585320401323098192) (lf 1585320401323098192)) (lf 14093884496544902529086))) (node (node (node (lf 4765048839) (lf 3375425) (lf 4765048839) (lf 4765048839)) (node (lf 101716973740197) (lf 139650862661696) (lf 101716973740197) (lf 101716973740197)) (node (lf 53331750395977) (lf 1130537660177088582) (lf 53331750395977) (lf 53331750395977)) (lf 13355992209000575352874)) (node (node (lf 783713206178758790) (lf 3277175) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 1116998273120780468) (lf 9150485886046581620800) (lf 1116998273120780468) (lf 1116998273120780468)) (node (lf 103367511432038939215052822) (lf 8560226073697495678984) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (lf 16577880243)) (node (node (lf 8117414155484147122316) (lf 136350985551916) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 12953575609) (lf 891797947900542990) (lf 12953575609) (lf 12953575609)) (node (lf 1826971) (lf 127553281785876) (lf 1826971) (lf 1826971)) (lf 9372063017957162926262)) (node (node (lf 1044936279761125512) (lf 112160655638556) (lf 1044936279761125512) (lf 1044936279761125512)) (node (lf 119310502125705) (lf 1107975678689460260) (lf 119310502125705) (lf 119310502125705)) (node (lf 1876069) (lf 107764488110136) (lf 1876069) (lf 1876069)) (lf 3416479))) (node (node (node (lf 1188989884648439812) (lf 3391821) (lf 1188989884648439812) (lf 1188989884648439812)) (node (lf 9002857885867424759956) (lf 136353804124246) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 5839167571) (lf 1044953871208480856) (lf 5839167571) (lf 5839167571)) (lf 16174915757)) (node (node (lf 10182836931262867980292) (lf 3441023) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 2056371) (lf 698134917183275016) (lf 2056371) (lf 2056371)) (node (lf 9076798002144061571270) (lf 114358605185036) (lf 9076798002144061571270) (lf 9076798002144061571270)) (lf 139104664576213)) (node (node (lf 12886196380) (lf 131953475846196) (lf 12886196380) (lf 12886196380)) (node (lf 954875284611965060) (lf 9530466318) (lf 954875284611965060) (lf 954875284611965060)) (node (lf 8389369885) (lf 108861718052886) (lf 8389369885) (lf 8389369885)) (lf 136905775554793)) (node (node (lf 846771849111306380) (lf 136350046027806) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 8560262142083443753096) (lf 1098969578946330662) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 15369543845) (lf 8560181070686570725444) (lf 15369543845) (lf 15369543845)) (lf 3244303)))) (node (node (node (node (lf 4630585349) (lf 3178789) (lf 4630585349) (lf 4630585349)) (node (lf 1071961176664227982) (lf 136351119769646) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 121510062301381) (lf 1107986673805738040) (lf 121510062301381) (lf 121510062301381)) (node (lf 16577781927) (lf 9002983994349209714758) (lf 16577781927) (lf 16577781927))) (node (node (lf 9887797121270128132100) (lf 3490139) (lf 9887797121270128132100) (lf 9887797121270128132100)) (node (lf 135802102669463) (lf 8264961095818015064110) (lf 135802102669463) (lf 135802102669463)) (node (lf 119311307530389) (lf 15973179502) (lf 119311307530389) (lf 119311307530389)) (lf 140203907735783)) (node (node (lf 10256777044238822162438) (lf 95667980976156) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 12685058205) (lf 828747552983023628) (lf 12685058205) (lf 12685058205)) (node (lf 119311441764553) (lf 101164599672846) (lf 119311441764553) (lf 119311441764553)) (lf 69827109511283)) (node (node (lf 30239724199943) (lf 116561655005256) (lf 30239724199943) (lf 30239724199943)) (node (lf 44535120453701) (lf 747682760361295894) (lf 44535120453701) (lf 44535120453701)) (node (lf 8523603999) (lf 7969885242734605287460) (lf 8523603999) (lf 8523603999)) (lf 2072827))) (node (node (node (lf 13221798021) (lf 3309873) (lf 13221798021) (lf 13221798021)) (node (lf 16308920467) (lf 117659958689846) (lf 16308920467) (lf 16308920467)) (node (lf 7449665551) (lf 1130538759554515012) (lf 7449665551) (lf 7449665551)) (node (lf 15638257865) (lf 134154915053656) (lf 15638257865) (lf 15638257865))) (node (node (lf 1171471) (lf 3309929) (lf 1171471) (lf 1171471)) (node (lf 1405189058262908980) (lf 7896107282434980642868) (lf 1405189058262908980) (lf 1405189058262908980)) (node (lf 9003002017000365523092) (lf 91268592222216) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 1657386792662138960)) (node (node (lf 1286299) (lf 112160789856286) (lf 1286299) (lf 1286299)) (node (lf 12953575607) (lf 10403020812) (lf 12953575607) (lf 12953575607)) (node (lf 761931) (lf 127552879132686) (lf 761931) (lf 761931)) (lf 136905775308983)) (node (node (lf 11208532105) (lf 136355548954736) (lf 11208532105) (lf 11208532105)) (node (lf 57730333810761) (lf 1130538756467507222) (lf 57730333810761) (lf 57730333810761)) (node (lf 15101272273) (lf 8560181054193896308774) (lf 15101272273) (lf 15101272273)) (lf 1148555360443678942))) (node (node (node (lf 13355786375) (lf 3547567) (lf 13355786375) (lf 13355786375)) (node (lf 134702322573477) (lf 138551887888456) (lf 134702322573477) (lf 134702322573477)) (node (lf 12396716473473078755400) (lf 16845946950) (lf 12396716473473078755400) (lf 12396716473473078755400)) (lf 16040943787)) (node (node (lf 3422740499) (lf 3187075) (lf 3422740499) (lf 3422740499)) (node (lf 94905178124558540946620442) (lf 9298113886230101524552) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 122610110881991) (lf 127552476479496) (lf 122610110881991) (lf 122610110881991)) (lf 68727597867123)) (node (node (lf 10551960982613777399822) (lf 105564793733166) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 55531042086981) (lf 972862741193359374) (lf 55531042086981) (lf 55531042086981)) (node (lf 2056395) (lf 7969732112650693017622) (lf 2056395) (lf 2056395)) (lf 66528440393817)) (node (node (lf 11745468587) (lf 136349911810076) (lf 11745468587) (lf 11745468587)) (node (lf 114912455598217) (lf 882796796832153638) (lf 114912455598217) (lf 114912455598217)) (node (lf 7852564549) (lf 108863999754296) (lf 7852564549) (lf 7852564549)) (lf 3547567))) (node (node (node (lf 13490004101) (lf 3211601) (lf 13490004101) (lf 13490004101)) (node (lf 1499191) (lf 139654083887216) (lf 1499191) (lf 1499191)) (node (lf 16309199059) (lf 1130537661385048152) (lf 16309199059) (lf 16309199059)) (lf 16980222125)) (node (node (lf 117110136283283) (lf 1277980) (lf 117110136283283) (lf 117110136283283)) (node (lf 9224227824150015983770) (lf 747682759421771784) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 9076798002144061472918) (lf 6051207674188580175886) (lf 9076798002144061472918) (lf 9076798002144061472918)) (lf 139104933028053)) (node (node (lf 15033958558) (lf 105565330604086) (lf 15033958558) (lf 15033958558)) (node (lf 1630279) (lf 747682760227078164) (lf 1630279) (lf 1630279)) (node (lf 15101304989) (lf 118757322850326) (lf 15101304989) (lf 15101304989)) (lf 136905775456441)) (node (node (lf 7449468971) (lf 98967589650476) (lf 7449468971) (lf 7449468971)) (node (lf 614411) (lf 11141341222) (lf 614411) (lf 614411)) (node (lf 7047274567) (lf 8560226106682844512324) (lf 7047274567) (lf 7047274567)) (lf 3162391))))))
set_option maxRecDepth 524288 in
private def p34030 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x64675411d8712047440188709fa3131c52d4fcf8c12133c1c44fcd9f62012c7e5c8bf00ee3f2645187e8855f187402f8398855b0ab417582ae9f8f0a140d38f630c611fde46a87f69f8b13941cc4fc3801a00240964fc1801204ba7dfc60100a6069a7dec6cf0ef61d527ddc0db0506069c7dcc11f1f6f20c4401c8c510053ed6032839684fb064c083827984fa0b8c13c4fb389c60e4a09ac3dd0bd21952098c135002204c238dc7391e1d1c5607081088d171c6c2e687148d0f1a2c2e58686906f232c41b4fb18bfe18ba7d7c5f703353eb6152829f03a53eae25185629f53021c0594fa78d9e1c4a7d2c6cf053317cc389429385320a4c17f4fa393da27a415a89ea9f430d1c1534f9f81c204ba7cec85511813e6e08282769f3319643444f97810e02da3abc6cf0e2d1d4e3a985d10ead236e16f88db11c53e5630f81ba9f270d0475b48dd8af215ec1be485385be217c429484791ba211a7c8c7250e42291a7c7c7510e9e0a9427c4f8d892628b27c5c08701693e260a2813f01693e1e23f86da919b23844664f85810e033a7c1c1e100293e0614281a69eff07e43564f7d80ae0e227bdc825119f23144674f79846a0bfa7bbc2e705f207da7bac61b0ba936fe024804b1b7d3dce35787e09eaf0eac7ab4f719ee225ec37289749ee31b9c37489b69edf061c7b6c075104320847b5c8e10fc522ee45d883d91aa20f27b4c62d034a3d8e35788b69107228c441483991be20e27abcf571ec601d27b3c0751ecb21b47b1c8df0fc13c260088f089ec3077c10b4f5f892e23a4443c8dd110d3d761f18f5b80660dea7acc5d50f461b542b14f57905621b40d38725071123961f0865491b723cc42747d791ca1f5c45385b08ee323a43b887d98fb2236a3d4c5690f513d5640f8f5391be21b27a8c54f0ac210aa7a7c05b01013d3610b86ac9e97244c484811b12011eae3cb830d0f553d2630786549e831e8c7a04f478bb60ed41b24f458fe2208a7a1c6ad03be0bfa7a0c6d10ac53cfe12685dd004e062279ec5db077218ba79dc0530506069479cc2bf1056237c4244f378e1a1ec279ac0e1021502f62d583510f8902e605c800b01793cce2c0836b08553cc63d085a70e961f0a797c13d067203140af4f2d8f421cbc3e147098e121bdc2ea4f2b86221eba794c8ab115a216a793c7a1068a168c3e18617063615f4792c65902253c8e2d18f218f420d143e247cf89a6223440b41138f3e1ec436785ed0ba90436086800d02251f3600387cf0f993c7e32e84049d6701a47594f1d8f421cbc3e185510db53c6e2d987bb1e3339344524eb389ea3aca78bc34f0f8d3c562f483749e271ae42fd86309e2317740c34f0f86961f023fdc4af0a651f4e41380f70fa61fea258c4e30731128625084b10ac53c3618c81789e17058c0978f098026033a783c17f0afe05da782c23d05fd3c0e1e88f018c260e6277fc23505513be60b18ef901993bf601e810e9df73b7c4254ef9802604ba77bc8df116d3b2e09f8eca9deb038409947c78f421f1a426c8c510993bce01f80149de311f42b14eef87963b52776c5ef084e0df2775c1df03ed3ba65b48b670ac53b9e76f88b89dcb17dc01f837890d3228c4344ee382c604b4770c01301993b7e47088209dbb058c0694edb84860b5a76cc4e5079e0e5276bc3d11dab184c1cb4ed389ca0f3c1cc4ed181c60bfa767c0e11d8b00ec138810e9053058c76247d58faa20a23fec7d50ff902460a28090912b231444a4ecd811e033a765c56305d2055a75dc6210431097e12f85f50da61c62409cebb10253b26346821c8887110c763c7db10311ea63cb87a89d8b033c009812c9d8719643544ec18f4206ec30d861f0f8d3afe31083969d7b038409649d393da05c44e94ebb91e6229275cc10301fa005275bc1df04393ad62c084b89d6718741cd4eb182e605d44e54eaf9d4216ca756c62107353aae31081ba9d5315ec230842a9d4f11f425f47f191aa1fc243dc8f310f51fe646287f89d4b1b3c3884ea38af610aa445c8e110c521f6479888a8fb71f6c43e4ea19cae229a74fc88b11e6238a447c8ad111d22363ec888c908b21a445188269017211446e880a9d3b077c7374e9b85aa3a6632987928f831e843e04e9790c6238445c4e95828205140674e938dce0c343d64e918cb21a0a747c84511ba23a2746c1df04313a2e30886549d13179c38985d10ca93a1e2e487509d0b17442e986a89d0717242e586a89d031f7447648f18c2e1d42463c8f111e6231a73fc10706e61302464c7db1191399e1878e669cfb39344714e7b8f32166c34887b49cef0c2c73b4e798dce28a272fce5f134122c63cb88b09cef1e5c2bb86e70f5939d672e83549ce72164404c8e7101139c60ef84251cdf063418e81f69087239c4214e6d882e158a735c6191cd301a41cb4e678aee1eba732c2351cc7077c18e82fe9cc304ec2bb814a9cbf089c4a84e5d9cae216272dc0c5127922c62bb87ac90bb17cc1bd46b1903e1abe46f882a81ab1abc2e786b081a7034c00780d48fbf1f7c42e47cb8f9622c42e34e5988fa12ea72bc8e711c9395602c80ce9ca31e647284e5391e6204a728c59d027a1a4419e87bb02be393e47d881b915a206a726c8f311e1203e47888f310ad1f763ee880e8b6f11542c785b28b6b04ec2b58305029514ee2db853b0b69) (ReplayFast.packedGroup 6 0x36ac6d4839f1b393436687839f1a19366e6d5805b1e9e00cc6cd890ca1533a5c8504d9b872a366c6d083b51b31429e6d08d0f1b163da430090730d5e22dc85088931b3142962868a5aa0e7013c83950a38c020692441c883117d42862ed862ca13f18641cc509d9a260ea4687508b8eba18aa843cd13076a343283dcd11077e344a825cfed1ffd41162058f46a06b1e5436787929b370ea41cf8d9aa05f101c2058d991fc317bc1bc4fcd8c921df43c186db0ba93cde0e98f2b1b59368e79b8d0f086a368a7e3ce850e9d3d267418f489f1f395c44e4f37886610c468a4dad9e6e367c1d48dac9ed31af46d04f5784fe04c279bc3bf074e3682795c62107313c9e3058f569df3185c7f04ee38c3e3e3a08ec05502393ac63008fc69d270ec47e64e7f8c023da2733c6012115274e024905c91e7018477148e780c23be2414c061105123961d6907a91c3011483948df850a411246bc0491ff5235602990349197015c81748c580ae412a461c7971e5522d63cf8f36915b3c9c79148ab8bd22392451ceb113a522862c08e7e829704ec0a5415f827a057a0a6c13b0299053e09d814e829304ec0a44161827a05820aec13d02b9056e09e815a8f6f1e643db47bd8f321ef23dcc7990f711ed63cc87b4913b1e5c733489b8f2e3a4a3d6c7970f591ebe3cb87ae8f771e643dd485f8772421a40ec85f1039204642f881090ab22b445547eb90aa1faa3e8c8a30fa121ce45188728fe7228c3f94879919621e232bc8e70cad1f2647387c890ef239c43b484191e6210244cc8c511ad220646a88808467238411947ef91c21fba003c8df000d195e46186568b8f22d42e3454591421512442c89d0a89210644c85448f93226c2a2447b910a11ea119c8410465001e3e480068fa31f44003509b8ba61a0a84cc61907253ffe02b8ffea04b0ebc8124f878f463e1a797c59d1e5d3b660348ed89da701a476940ed828603b236dc7a30db51efe3d087be8f871e843e147c58f421f120abc13f02ad1ec63cf87b082db05040b648b1862622c2831c61d20c53cc61a58f30817b1e8405e4eab80d63aaa211c42306f1425e17982ed0551422623e84f691b31ad4354489f87722362428c6012112069a16fc54505be214444f4fb780a640cc7db8fbea12b18741cb509380be0e5a843c029210d424600980b2a023017c77bc619072d39961eb84e3055d20ae2ff882b1dee3ec2449c5ef112521b61a38e6490a322b4428483590aa20d2415c82b10da069c8088388a11f0a3c17f48058d96133c1458804a11b002c0684f69840a1ae47b448d980523cf474b9086900b047c39688d91009422e3b28f8121133d8c3174f0b80b63c2a7d9c61d1f6540763bd901ca10f176c7eb5085803e01da841c61f053a3ef27d5cf410ac603a424444b389663eaa840c31f030141663c39058a0ff1804815507d80ce0a947ca507b8bb21da47d85079803601da83bc4c7071141d62568534a0e718047fd507180ca0e6a837c5db0bf61ae4316501d8d9e17cc80e506d8cb6158a835c06b1d593e763f58f9d0c5941a67ce87eaa0cf3dcc03844e989de13a23f4c7e90452228c41f4fc580d23f12832c49f0ac541863099060a0c701a427a83989f77014c7dd5061873a0e5a822c0490c161d848224f1b8b223c6a537c51114dd417e1a98176a0bb0a1479c8f808feb237c3fa4fb98096036c7dc4839907208a282dc0d703f208a27dcc28b099e3ee47ff5059895614d27fec5e91ff9234641a86ef10aa234282bc163025d415636a84bea0a700cc0404ffd895a3ff2427c8f3109e0b7a80cc61320314146367874ea09f179432c86c10d0941362e986aca0970a0c7ff5049805e0202823c61307b20e5a822cf810d96410e39688d91069410639f82ac898312bc29c44bd897a1524260486380ae218a81fc5cb0d5940f67d0834705e6085a81dc1a5045620e641c882aa0730b9410b5037805a02023ffc8df0ffd40d62e1902b8506069a449c03920550996167817684b3099412c82fe90c718247f68f808a37218c24888e11126146a819c0db023d3f1630983d51f8940c60b180cea05f0a2c7e78fff1fdb3fb4439502d8bca00e41e5902b88520de280cc5e9203113a62748562a05307e406844b18c220f5425850278e5e1752812c04b0c11408e36982fea0431b0480a48d990aa2362459c8e11166171a469c8df11a5407e3f18072a03b12d41358716a037000c08f4f818c163e0203dc6590d0901e603c800100f540661e58654a02f007c1b350158cb21ab2809c6c10c1e1ab2808c4c304fe04ca807c6c11d8540367f28680a017202440a500983ce0bfa7b5cf6b10c5401e00f8fe2a00b182c14581a6a007184c800c3d5072d3ff601e8ffc9fff18340d34ffd87c20dea7fbc283034e3fdc4154ffb840606927fcc1f901ad3fde46f87e100f13fd60a880351e69182630484c5071133ae67588349fe70a0c3b582511e723efa7f8c0090be612ac1bd4fef895a042a7f6c8a310653fae30b875909c3174c35944dd89c213742b14fe99ea622da7f3c20503493f962e987109fc7177c24783669fc31d4435285d49fbf26fc34889c689ff0f347ad44fd89fa154427f4fdd80d63afa7edc47d09f53f6636785f30ba93f5e24883669fab17cc2558f5c9f1700d40a88f8a9fa70a2c7df4ceb90aa23043154871803a)) (q (ReplayFast.packedGroup 6 0x467634887ba9f7b1c843dc4d858c2e3ef256fc3130aee1eba562c47d09f12af65628abd1c961c843918acc958b2b445628ae315be1c8c08d86e91b09466e1fd8444a333018c00a4abd8dca1b9c55e519791da21542d751959d8e11126d0c6171b41464e286853aa3230cf43dc8e4f02bd463e30b874ea31b18741c9518b8d321eea221c59d02360e0422181609d1f3a3c12a518991ea395c44d51878ade1b943d651858dca22c28c1ce7d0f5946061a0821c893b12742b1517f8e561ee28bec33722f71c8c3dc4249849207ba0a7c3090ada026407a814e911f223c47d51798c3a424a3bac8e90fb21dd28bbc4050ac545d60fb917383c61a028b8c03d1fc145be257868aa2db045438e82aaa2d706a410b516980d20e528b3c049075e18347b2c0771eca0e228b2c5e321c1458e48280c5120142ce1ec90b29df743dc1278efaa2c30114038515fa1be45764108078a2b71f8435788c4a2b3038477951578c1a06928aacf6d21c1454e0718240a2a3448c17f514f80c63582770c4af1d8904de13f81f902c601847708136a0af018482b514d803a3db4895514b8c0217748a4c6bd0c59451e1a885ab0f8545162d187c2a287019477b4ce9892a33a21ffc88b0092007c2ed87cd06ce0d941ff856d088a22163ed8884a28317dc1ed8422a27f174c38b513d810a068489dc0c72273045c3e651378fc244d635788e0a09b1744826513380360eec7eb5131849a061288ec5f7223944b62f08253225944be17f86d38da60902896c18921ff43fc4134a79889a29e2318c3c90c6113c6278839aa257177487051298bee00fc1be4f1f81163c7a893c83d045144962ff83b1003a3e762ee8f9ca247197c0f450d78bba17ec35c90d721c1448600c804500e9447e27283c91e55447601f837a9f3b3e7403a44df89be13642b1511b8826158a854d0a9031144662038364a22f0f1c2115115917e444e7e48078a223099c084510f8bb64422886c5e31fad442e2f483dd084542de01e90b6884700e4211510986ce0d942b68477081e21e444251078bd243aa7f3c6071fcd3ea60a88fa8a20b1f84038510380d63bba880c60711ad43de12790f6a1ff3f2403850fd80d23b5287dc40721f3178c1b250ed8c2643b287bc5e1031142ae2f190aaa1eb08d41554efb9df60afa854d0a901f143ce2df8470a1e301d4877cf73034943b61e88fb4a1d70f2c1bc50e9a11a0202873c6bd075218b2872c04f0d623fea871c4c30b7e14da234c40708d1438601181ed030d437e014824d031140ae029902aa1bb139485a50db80560e8c0c48ee71f6122ee11488bb0c6543662a384faa1af3b7c45c862ca1ab21ac3ea8188a1a7016c1f28080a1a305440bc50cf80b240da866c4c7074e0e22865c031010143262f18187108a0d9a823c05f208d431e02f8ed4a163016404050a98ff22092853c013021d42761e980809a2b180468a5029809241e27b4c0291ed126f630680570d5e40a40d249bb937626f4843c50513693586109861b0375357e6af84c71ac141fe8548cfca0cb0d2415544a98952419283bc05520ed346e37885d4855f0abc68d507b867e0d62686c5b10f92229a157cd0d055d3f1e0708efc855f0abc6d44ead83ce17526dcc4b506f9369e2e78680855f0abc02e8eac9b1b197c04481e89abb369c6ae42af855e346a6c5ca7b0a1a29d2688c6171f8d0abe1578d0d886636aa157cdab055e362c02f8d10855f36ac1578da9073a0f5c1ec8d8d00be34346dc8d12a08b16b40bd503d896e043a817c1771e0e055a6c6cd9f00be36326dcc05f086a34341cd87630c3a18646dc4f6989220d8a6dac34b05fd36be0a38da58b5a05e26d0ce850eb1366e2f786809b33016c7cf4d938c320e6a6c7c05320fd363621a839b0c3236ba68cc26b096d146e28d885e9a2f14344894d158bb61af431688b70d5e41ca689d0730d7a1abc85c4a3f850e132451f4d11886a0e6c30c8d8e9a1f19647ec4d0d886a0e6c30c8db49a17176c3b78850855f346c157805d1e5636346d54d0981fe03b267fc5d90ed618ba67ec02520890abe68d8dab08660aba674c5df06cd0abe15790b31b510abe1578d1a8c6312b41bd42afa16a0abc6d584331b42362c8538f6919d21804839882f0d5e220445b90a10c5a18c46cc85d9006636948178fd508be42946cf4ceb8bb639fa157cdab1b260abc684805d1e56071c84e42af9b36364c67f8dab1a220abc8598d0d1ffa33f4687860d039e342c1c08fba855f4274689908700be0abc84f86011faa346468a8d1705161d7435b85d919d63efa79bc0331b5b17a41bc4d939b5642d46c6c4331b5134466d58d931b1a41ec68890b3074e343a6c9c05d1e56071c6d64d8d9b56363485a81cf1b5936366d58d9b1e6e42c46c990c7074e40f46c650c79b1640f61418203121240f44824f3780be3c0479b4db19fd218ca6b0c4cf1b61357e6af84c51ac1431611b80eca18718443bb9050a18308ec07650bf8b860d9285ec4b90ab210aa4cfc491133d369e26384c91b4d42ee4408864a17322dc319c6330b8618c2010c0db004202143e64629916e18a285bc4b510b942d602f83949d631d9475850b380be3c026cac5ab02d9364e6c983a71b2942c66af83a71ab942be2018090979b2f2c5e68562a15b0bcc15850ab88160d926cdc90d00b6366c7808f4f0066) (ReplayFast.packedGroup 6 0x155c2a7855d179a453486b8049008a011c6288be316ae2ea46b0829b03b54a6e61391251791492e0a181451de6492c6138c2b253310cc93ece9516a5492e00c924b188a17fc025927ca51f2c3c012927b2512050c0a2928f18c24a5c5e78ef3185e492e9258cfca52f453486b8049008a31e45f5923d16bd4a3e0128b0f24f64a24312928f0d914a5604a8006a527174c344529180324a4445c88bf11163f2467e925524da2eb2948d06f214217e42fe915d19354a3e35a928b0032050c0a286590c324a343f18fc9111622fc5ec85f11de64a3c2ea8c4119fa428467485fd18d61b3c637528f82860514779801500762e3467e8b84a51b006489080750092011c9368b9f247a2d12945c1ed225645344118045008e20f411481f924da48a45a252898d6a2cb494092831632177400e92850fc63f244458edf117e0624944862d164217ec2fe83c916662c34271909ea5131ad4319875b04862c6400e85dd05ce153c1b3906f2142122c3748b330bf217f459b8659161a4a1e089868aa50b01d40239284a5074a040a181450be23bcc00a8b21002e00ec58a928324aa4a169368b16a5071f8c7e4888b117e33a483790a1166e2ccc2fe86010cb22cec58d86cf1ee94a060a18145164a49fc2ff804b1de62c8400f927d9f96428293dc6b5161e0094361927b24a249f293fcb19164a44960259124a4fb050c0a28b2d18f2312400c85fb21ae012c5e780751de63f2461788bf214149ee36186b5161e00940a1814524f62cb463c80190bf6435c5e78ef3185e428445f8fc9224249545af9031175d49ee36192799d2a0f3c17c82e705de0bd410e8961245618840dd8f2b1da6138c15581bd059207dc4c7822112a1485e02b8e7ea2bb138c1cd4afb89c6420a012c025161e2bec62082f902860b9c0a28ef303ee457458c801d242e05140a18ef3163217743198f131f621af45998b2516520f1c77b515da2ba05140a18ef30bde01e47e488bf0c663c4c35e8bd31b5648c6210807aa2bb45748954afb828605143b787690ec631047798b0d15f62cdc60d8bd5229a435c0248045192e2fdc5b5829d1ac12c3659d8bd7229a435c024804519362fec91e8b6e95f705140a18ef3167e2f648a690d7009249da012cb0f004a01e43b187e31f92222c45f906f15f6180493c4afb9f9222fc83787e10d5e1f8c445927911c201240d281f9246104460258388804b176c0a1813f24f618bc44f88b9117e222c76f8fc900f22bdc57d802522ca0d9c7f18afd09162c3401d8271022149ee93d87e300f22c3a93dc88b0c0217f42fd8b0f24f3401c655cca7195649de2f686cf193e2ffc93ac6591ee949ce1ac81769a33050c09f854f0aba042c68c8108a4e317bc934526f8bfa1d8c317526d82860504272812ea4d717bc1ed926988420de2933c04b00ed499692687b0a4c71bfc3d852618bca1b1c1f38654a4bf0f84173854f0d8e1084926925d8f621a1a92dc4c522cd496637f84baa4af0f3c77b5255808e01c2929c085013d494609f8141249f16fc0bc524d8bce1e0c32a524b90d649263f58078a48f3a545b15245873a0f0c8a18c4ca487012c0384005813e00140385241a48231141e08c48a4830eac1d78c60a47f0d947b5cf6b00e948f60a281412477084c06b52399d2a087291bcba5180648d614d8fc2a467164c8fa5231828a050406b8b74a45f0824114522d81ae3ba2915d22b0412080c5f9522b8ac2155c2a7855d169608147745229828a050406b522797be080c5a9521988664862912cf7300e9488e1978354a4431ab490fce95042d48761e683cb03a9486e0a181450029486674a8b12a42f22fc7e48145028245840678b12916b160c19088b4a42b06ac0d6839aa42702640a652118cc619bc2ea520f8bde17b425b520d8b521cfc09484faa417162c8f486f123f948263d2865d0ac5481e09181270029481627e850108fa14e2901c47d0a3e12e2900c27123cd47fe0f2821ca3fb19b433085d48e171be438585d4a3f716448bd8f190b6147e62e885c90e2d45ee19b917aa3ef02b40ab51f582be47ce40985b0a3e337fc66b83a51c2901ee361807aa3df0edc1da8cdea3db380c66583c31c1547ae2c286ff23d30c9c3d84f1f9e3e158a8f3c5f5033547961a791e38e6e087e2d387c28437087c176821aa3c311dc42051df83520ab2567c6a323ad2ad65678ac305722ad2567c2bb056a2b3a8eec1a9212e08628edc72109a547662d191d7869e1f128eac569113505862cf833d0e5605828e9d0631e560aa28e8c55f05fd221e44388e8a39f0cf42cf87baa38b169c790414f861e053c375881111de471289fc7b10bda44fc34251cd8ae61eba8e5c6d50911472636b915282c3046c3de8e4f02c13b2605f8ec88f6f1a4c3db51c78aca144c2d7517b8b2245ea8e2c5730f59230e2b988c2a3870fec20744d388ee142426951c18e021ec2443c887093146fe0da8fa0a37b1d0c3a491bb8ce219942ea51b986623ef62cb8fbca36f0cc43dc519d8b3646728dac8ef230946ce18686eb0f5946c61bf84f6a35f167419e919ca35b0d6c25b51ab831a09ca8d4c6930f75469e11a8276892f221c1fc849706b610aa8d2c5ef06f5468e0d782a6a2fb167c8be440d87f61032463c8c70d7d3a3e1868e8f0f59211e4238816a34317cc1bc519f9c9a1eea444c8111111))) (q (q (ReplayFast.packedGroup 6 0x1a1c0a281430bca1a1400a80170b9e230409f8655249a1ddc38086ff019a07040868040819b2304587856d05f20bbc0a28141043203345868c9b17e62d9c3058af8961b2ffc3038b7515f3011446b88331f923b5c75d807491831b1c2f2854f0aba10841ee917106ea1a1434385cf24be496409a48718f0a1ec22b6c6590d862c34918856d0bca01ec20388c1038221c457b8afd160207b48b2802310461fc4929923d15f121c632c86c30bca1a0c46081c11dae183c9188aef10e20e7458c8ebb9d760ebc1d28c2e9d77309c1dd8c4896330b9c2a7926495df007400c8b1890e305140a085e500f6196436188c1019e0704203923110e2012c5778bc9164207b403a8b530fc61fbc9294aef90e2012c32c86c30bca01ec46081c1080e48c42b08aef07ce3aa432980750fc61f844458f5306ca0d8c2e185e3091604445e784c30a1226ea577c6590d861794341860f05ce153c32a87b11a361a0a438c5e500f6101c32c86c31dae183c9188c27164a2bbc43583650bc62f2c0e0887095df1fac577912124522d5a2b6cb0d246200945988b09186600642b68bd122ca178c4138fc91b7e4554890804916c648f45f74dbf873a0e9477b8c4c8adb2c242b68ebb0bf2186430d8dbf17de01d43f08e9520fd3aee32c86c310e23aec022923d16c53aee2f8807b080e196436192311866155c17780750fc61f844458f5306ca170c2ef8c8d213e2e3c7b48c7724ae313408884c30d521ab43e181a90d9e3aec3aa509f8076480283fc6af11ae2d8a7b3c70b0f612c360128b0d19253d960258f6720493aee173854f0ef232343d885df0d02101c91f4b0d85ce0be40fb81c10d861964460c60f10e30be417792208adb05140a18ef3073a3bdc5878c41074a3172012c2f902860b9c0a28025118221c42b68ef303ee48c22b6c39d1dee2c341e283bd076215b2586cb0307462c02438c8c10cb200941ce82f902860b9c17a855d028a35842f78ef303ee21c457b8afd160a07b4011912b07520efc4118b03160e1fc430c9143213e2be42719253080e17541ba86890dee1b6a438c145028600946b08ef311820e741e183b1165221c46d58c452256450c4138b5b1f924582460c025028605144608b0d1de635866b083bd078630aa6b0cb05076a2c02586c8c1004a2c3c1e283bd07860ec46158c61165221c46338dab188a1ae40f6912b1046209c41e8fc9045208145f3911f24aa2eb2460c025073a230458783c5077a0ec45868b2d16322c84592801d0bde10848b8837508122c542558b13166e01148964b0d93ba189475f49dd803215842ab854f0aba2f346138c51189207b42ee912b0bde10841ba86b90bf6208c4138edf095620f47e488b918aa08a492a862b0eba07e41028ba918b241f45f148c1804a2c3c0a281431de60ef4620440985f20bbc0a2814101ae3aec7da4025828605140128b0f13ba2c347798d61003210244608f650bfe012c03a87e30fc23f244458f53117e044493684c31d2a2aa461a85db06ce18bc24585bf0eb614ca554d06f150f10fc5a948c188122c3c01289dd161a35840a281431de649ec543926d11821fac74a907e950f112417c813f0aae0bbc0a28141079e3ecc1cb87c70c42086406b922b0b7e2abc5548aab151a2a1c3cc8691067a15ac78d527796ce2e445db88e101b62fcc08f827f037549b663c906f185d492e022804716be3b4c5a2507f8032448403a8b5f008e49b45a24f65828a050c7798c51184e221688a906e881300944ee8b0d081249ec4424aef8032448403a8b570092084c5f148858cb217c42ab82ef110a312430c85d507361aa43a087c2910b495c62e456d985e495c6134409961a05140a18ef318822c3c01289dd161a358400c85ff009601d43f08f530222165435787e311161a342f8844924f6176c1b383650ada11dc20384091d2a221447086590d022ffc30d86a90d1a0b9c2ab82ef0a9e1ec493b87c2910b04e42228aef110935860a281431de62cb4590801f20fe2ccc92b8d61164a17fc0258f64a0ff1ae49414d61803e112492b8d6116492c364ee8449161e009417c82e703ee41fc35c8b0d165a2c64599801d24ae2c942ff804b00ea1f847a981111ac22c84918c5ef246135860258aed027201d42ca87e31d2a222c5898439221d2c364ee8b0f004a2c346b0804b229a2f62586cb0d24fd41fe4ee8b0f004a189483f80192496358493c927fa52e2f3a93cc3cf1d7f3afc0ea524b8bfe012c8928075179e3f2445f862d2142175c2ec8bc917aa0f6c210915d89560dd283fcb2d24fe2c3692b927893bb2c3c01289dd165a2ca435e928125062c642ee801d250a3f2445f862d0bf217f48ae8b0c93bb2c3c83f89dd2512492a4eec5610a9e05140a1907f1de610ac2f8927b002a277432c818f0d094a2635e8c72941307e491449dd804a2c3c83f92890d7a05140a180150ac2153c779842b24f604fc53289dd031e02645045289828a050c7798c6118ce30ac35c9290a0ff2c3c01292891ac241fc89590d7252e209c9458fc90d7a4a34633507f961e4a246b0927b004a2f3c6d586bd253e2f4c2fd907f251d4a7e6d586bd004a2f3c58792891ac249ec94687e3111633f4947cbc907922682944c04b229a4a7a93dcb0f004a1ad493d9289251e492c6b09125253f36ac94ec4331d2a2d226b0c6250ac2) (ReplayFast.packedGroup 6 0x2c3458083a307723122586cc2718660eb46174b0196023132585c08100090f7e2f7803307be49a2580c3a118ed2bf604a8902954f21141b2487187520ed46134025800a0094173813f05de05040e19272904744ac8938822907f2bf46134095812a2c82012ce9500491fa62b085570a9e157459281ed1799009617c802518e60014177821710e220fc91588c1154e2ac4895882710d21fa467e922695632d8c1018bee954f2f141018b4891831964809483f98e60bbc17c8217107e0012438c2ef05f2085c639800516362c4c101883f8286051400a85610a9e00cc2158963089601fc4b047e9828605143f4483b88662d223f4c0330029035e2198b52819b0be41778b0c812b07b45e44025800a050c0a28031002900160668c73000a2304012809508162ac204ad299184d00960028b0f10e2113c22580cd080e009446080950ac20be40a182e70aae153c2ae81451de607dc8278aa701ae2f3462881ed1076444c41f40d78ac2155c2a7855d028a0504025843108662f4c77481ed01ae01d40fc87e8954f2a9c5924871828605145778ef30ad900160028b0e86c70b9c2a7865510e20742002c025019a230404a85e50ac20be40a182e70aae153c2ae814506c60e741d583b724822c946138ef303ee2f340f680051076314432c86c10c1e2c64341483b828a050435d922f04523fe45ab4005803220ec41f87ef1f9200121b1c8c106c62ac690c8b24954f10c45994363804a033446080950ac20be4173854f00322ac40c18aa703ee0d8c2158c27209e2bf21b1c36315620b9c17c818303ee280c0a18145002a0b9c17c818303ee0dbc4a84ab1918215842ab854f0aba2ac41b18019019a009446080950ac2050c2a781451de610ac58581c117c6012403a87e30fc21fbc35792531fce2c02585c04b0ac203342a7814502863bcc215836300320094460809500ea10c43f187ef24a62c060e08143028a2bfc72f904e95ff158417c855705de153c2ae8145028208649164afd886230d2558d29d17990d8e03c87e10d5e07b40668025118202541b18ab1253a10c40f585610286155c2a7855d028a3bcc215904f08662bde74a8ee8956307b40f585610286153c0a28bcb1de610ac8278a8998a23f9c0e08be286c7033401288c1012a012c0248be303822f2a078c01900e502562b08143027e153c0a28b311612319462680190756012c5588af703da2f44779842b07e230cc5448095002a00ec5c7901f11161f34078836295ef2cc45848c65189a2ac402583ab003201d43f187ef24a6491a558c04b075600640a181450282102c6198ef317a207b403a87e5107a10cc227905b16c52a9e1db90aa918300944608c9294131bc436d48c1918207145044a8f951e30bc1db8c60951f0eec1e08c2a9413033476a83d505ce0bbc1ac854f0aae170409f814102f523065049061019a28242b081430a9e051454788c11de610ac7b448c194122a3c3608659019a17942b082f905ce153c0fb88c108561a12547ceef15fe03345828af714120be40a182e705de051410c8b0b040a1aec5538ef3079607dc57e81ed151d2a9e5828af70ac2153c2158b0108162a9c3288ab09ddf033450485610a9e3bbc58d804924ca497c215856d00ea1f843578fe71ed22cca92fd2651dde2c6c0248a090286051477983cb24be2bbc599927980ea3dcc7f352659dde2c6c0668b29028605141ce83b716423bcc92f8aef24b22cca777ca0920c23bba92fc2e705f205140a18ef303ee282417786c12286406410b81d105aa253a92cc04920ce3f9a8b8cc67076e30d27b4c5e505f2050c173814522e13bbe0668a090bca158417c814305ce153c0a28eef08563da48b8c6590d8245c434250018de21ec27b4c0190286051491f80150076400402480750fc61f8444586af1fce319c61a8b9108163da48018c78a00348fc0a28143002a00ec3098be717be2dfc20580790fc6222c7b4900117d548fe00c923f17ce2f7c5e290aba2ca2114855523f8032012403a87e30fc23b7c3578fe717a6459461a4eef9dde2822460c3cb0d8240640e882d5118128260668025028605145988b0918ca2fbc5048c331de60752504c0490032102c1db80750fc61f8444586af06ca170c46b81a514122d8a066c025019a324a91cc143027e00ec8885235a46a2eca8aec3db22b948865f98be3240310fc5a551719cbe07da066c2e705f203340fb8143028a397e0c78014961b0864914495596422c9459690070c122cdc3bb8b3a8adb006400f8b20819b15b417c82ef24720332460ce5f131d03362b688c1161e03344aa86c724522c348b8922b12c23b548798ebaa2e30b9c17781c506b1447e17382ef06b12c36363894e92ab23042b08ea918a9253e5868955129e088c4ca4955844208944aa4b0d92962c344b44c55827e05040bc40cd8d8e0b9c2a78687019a1ec2586c22712bd2be662a8c97087e2daa066c1450282033c06646ff963e301c6018bc70096178c8aa40cd819a0f441f3856d05de155c36387c5028a050c2f28685002a173c2e988c10a9e157432986ff0ea2430c77184f9053e074401d819324061c5a48fcb3b187a45945eb46ff819a0f442ae83e70aae13dc329856d05f20bbc10e87c5027e1bfc0e2922b12ce25ac4b7894b123e258c390809916751bfe173813f05de050493940cd8d8e)) (q (ReplayFast.packedGroup 6 0x22fc319862d21421d6c2ec8289173e2eb47938bbc851317e47e7907717ae2fec6408c3d19463fdc2558c1f04d247e2100cb31162e2c6c59d83b111950256002843900c2018c003804300123174100801916622c5c58d83b10bfe3fdc04a8b1e8403001402180070872018c03086c318ba174432c800902720b9c09f854f02822bb4578910117de2ecc63280750c1a232c216842f0fc2323c3578f53022606947ff838903f60804144811b09960b7a576c5d10d6a196400280430aae0bbc1d885ff00ea3f2445f86b30c5a1f0c2ec86cf194d0b7e4e589f90aee0c4c16f4439800e10e462e4aa98226155c17787c29077396c0d58960887b0f0c622839d077a48a461344399076001c00280430012324c1d885ff1eae019c21c801900ea1f847e48f53117e2bb45a2907716be10f458c8b6724d62aa221ec067168a1a3421e4aed800a019c21f8bc1087b010c7e7819d0bfe10f40de8c22887b33fc65544398bfe0ec409c8aed16262c5c03c87e30fc2222c7a9838920ee10e421e8433165a2ca4935856d221e2c827abc5ff07620014021800905f20bbc10b8f570ada00645898b1b11c210fc219883316662ca443986590d8649ac1c4912b165a131459d4f5780de001403685ff0762010c0a080750fc21abc7a98389098644fc7ab8b4aa27f0ec4002804300ea1f8435782ef05f2085c89f4f579eae3ffa89fc4330aae0bbc839922117ce1964361913ea45b176c1b24d0f83561ab241dc007000a010c17c82ef15de277403a87e31dbe343c41d91358356085a687cc4d0fd23c445e5483b800a01bc0ea81b30086001c4ee8d0f10760f1c892914d0d722cca41dc6590d5a1ad43619125107636aa687c00500de07540d9806700862bbc00389dd00ea1f847a987e31dbe2f445988b63176645948aa843f1f9e30cc2f08c89191e343c64649dd9eee001400489dd22230ec4880cceb075631924eec39d189a2c941e183bd078a3114613923113b933ae1d883af074a31dc9358c32878f2d2421f8bd2800f0014037806b000e075204fc3c724e1001e177800500ca0be4035821700d2010c004806f03b2027c11690ab000e44045b38b63169633ac5a95101a45a1f847e486af117e44144709101191144165f78bf320de2f7a855c3c7245108b632c86190d861ab2003c39d245215b41168007077a2f7c5d288e110663f2492a4007845a15b45988bb317de2ac4003422d96c60ef45a9409f80de001403581d900ca01a4021809f045a2d8c1e18b5a845b08b41e18bad16522f9c00c8a8d810a4412116cb3117662fbc5588019000f0214003409f80ca01a40358043013e2cc45d98b6317de2ac4888409f8012010c035806900ca05f404f822d16962d9c589801924b108b691684350fc244d45f9417d96b62eb45948be7245a006404282032155027e32c85f10c321754032806900d6010c35e809f16962d145898601003201d43f08fc90d5e22fc7e9862d16de17643678b6a813f1af40358043001248b43f187e10fca222c3f786af107a41cc58d8019010a33f45ef85f1001204fc0a08a8d027e155c2a78141013e08b420383531dca05f41e485c0a45b01d489080949d5f3abc3d7522988423b92913cbe704062d6a90cc4251f11459e004802d00094576173854f0d0e1a142f687b0a27f03543e1912b8c2e1ab2893c02f0215444e0fc9112a153178412990a8a20b080c003c0072209444e35781a4a223006489080852157001c3f04fd189f23f4282fc203050645847b981a0813b02743f887e4a0b717cc8ae4f6f828605140358014822f178c0158f6e800f1fd435781a1018e045c003503b8406258a809c59f02bd3fe603292289fdf0eac9224f6998ce3f9c5f3495198a22edc5f9895118f13bbe58c84351cbf10cc6284d19886a2cca58cc5610aae153c2ae8b5b1dd210c45ab4b0d828604fc7f74afd827e05040bb4abd8b7e05ea41cc20510723f9a546c1eb04cb09940cd4a15a0be40ea4cfc13f028202544a8924f165925462639166812b050c09f801b15de444458a402583f2034a002c025000a02541f483df00fe158417c82e7027e0bbc2a7855d028205dc0bc84671d520d640e48d1905aa0b3c0fb84b91619025600282f905ce02540fb818f0101025600290cb000a00941ef8afd151a001401283df142a02544a881ed120525462b085570a9e15749288bcf07720e845e88ed7179902560a1855d028a494400a8951005e02540f68eb516fa267c5e74aa78056178c5539164951b001401283df16422af4546890c957b05049148b13157a2c2e72d8960957b494459683b907422cc476b8b24951b001401283df05f20bbc55e821d043210245464abd800a00941ef82f905de3a5477b8217151b071c58c4a15804a0b9c17c8005161600c40fb8a8d00f6050c09f82ef028249440bb817906b2073c0e182c9043204b4914922b157a2852586d13f0d0d2af6002802507be2c042ab855d1cbe187427d90b4951b001401283df161600bc01882f902860b9c09f855705de153c17a855d028217342e485ed04f612fc58686c323fa1f14777839724a205dc1ac81c305920b5474a8219245604b43a88aad151a2abc27e8abc9ddf17942e4813f028205e472fc025000a0f7c1cb85bf16012c665908b3107462c92586c5ed05ce0be40028b0b006207dc2a7925c9603) (q (ReplayFast.packedGroup 6 0x2f4c5eb8bd50f37196436785ed1ee903ce76f848b0bb61884173854f0312457c12180f501e61e6c60b8c1b183e1f3632c92868f371e6c5b78afb16d51e6e09f81411396011406087cc887b05047c242df80f2001c1448037006a00e413280251f9222fc16f843d1f9222fc3f1888b17be44145bf86bd0cb2186467490a117ee17f42f68bfb0d9e175221ecfc9117e452a16fcbc9178a176c35e86010c590a261328025000e050c0a28f6f05be101c214879b087a01d43f187e111161abc7a38bdf11c2005403282888f37001c13282df004a3dbc3cd843d00e91e6e21484070fc63f2444588bf1e8e452c5ef443d82860514021801485bf3e240034265804a001c037813f028a005c00f801d00363dbc35e81390bde10a4449837d01760f240f581f5179e2df45e284b517aa1da468988bb051207e47fc413997922e142f881f50336099c0ec4025800e01bc09f8145004a04e400b801f003a006c21e84490d7a0994214879a84cb04fc0a280bb03ea2f245be85ef11260df425683f4827304fc0a282df027202d490c80b307fe07ac0fa886b04ca36aa1ffc407245a10ba09cc2df02721f8c03a804307fd04e635e80930ac204fc2ab854f0aba05144458edf110a20fc7a38407017607ac0fa8f1102722f32442c44900de158409f85570a9e15740a285ef0852224c1be80bb07ea12ac0f581f51e222f345ea804b0bfe176403a906921cd20fe09f81450f374a6c265c1f501650b7e0048039006e1e6c16f84070996222c9168c27085e2f2435e91248f3700dc01c8009012615842ab854f0aba07ac265888b1dbe3c445e681391791132e80f83ff828a05040258049008a2f8c91d8b5685bf04fc05c41398bb604e402585ff00ea1f847e48f53117e0e2441f879b0f3a1f2a132c7d51e210096003802507fe0b7c62885fb0d7222140a18145184e00e400a826500863e7216fc093027204fc0a2804b0bfe01d43f187e11f92222c76f8f53117e0e242658af3124e20fc61a82df08523c440f580ba907f16542ff85db21ce20fc1b2492795e616542ff8093027200e401b8c3517a6176c87c90e7107f0fec88444cb8d7210c4837843d007200dc94d443d885e3e2221cc1f51b5510be212842918550ffe0a18145002e007c00e82df04ca10fc8cc828884cb158409f85570a9e15740a28bcd04ca309a16fc13f028a30d41328bd2851304fc0a28b5316920996214811983ea02ea04ac0091d290096012804905f20bbc10c8007012a0464004801700ea44dc57f4119a4320462100d13700e9046604a8c510ac2155c2a7855d0282319c21980d31dd10256024813f028a1ae47f38e7f107220cc2ed81eb1f9201d400b80bb084a10a441f8c2a804b001c09f814517c62fcc35c9125178a07d401b80bb084a10c45f34007800a002402180070872018c0308025012a04641008b1b17c62e7c5f980190bfe10c403a8be70fc23f247a988bf20ee44149358bea8403001421c8063004a001c04a811900c2010c30082650ada006400d8b25162e08045998b15242e3fdc2ec8b1f203a2cda132c005008601d43f086af2146081400280430c0201d43f086af034e09fc7a982ef00c601842ab8c51176e254446583891fee326c2618c170f021f143a94119800a010c5988bef1912006493c4095800a00244ee80952202313204ac3b10879009600380050012099401289dd19d610f462640258872025432c800500c2018c0038043051200945928be31752006403a87e10d5e428c7e981f922563162012c0050086001c21c806300c2196404a8265051200242ff8025162e2c6c7fb899f163d009605f8141003201d43f187e10d5e3d4c08c8b9f004a428a08cc5ff0712165422486590d1a04e47e7907709962ffc8518fff03f204648958af519020ffc9358c3c851331345988bef1766006430688cb00ea323c3f091132255099604a8659000a10e40308063000e099416f8289189a2fbc5d988cb2256323a144c0070872099400280610086002414488331f9221cc03a856d0032006c5928b17162a2c342ff907716590a260038439012a099416f8659000a0184031901522560a245f18ba91fa63162144c00508720184031804300120a2435e8be7175a232c63742df800a0184031804303f20b7c6268be3188a10bc85142df800a010c16f8b3117de006430690f085bf0014021806f027e0b7c21790a316362e7c8a686bd00322f14496807503b21f843f29239107a2dfc11480db252910be09f8141105e20f40bb86bd06a608aa16fcb2917ce006491290a284cb3fbc63283b11889025632c80050872018403180070086002436182df085e317404a81f90d4644440028043000e10e403180610d6a31742e6826516622c6c10085ff21461b3c3578b37116e176431642658d6a001421c8063000e010c0378561027e153c00c80750fca20f40ea826508560fc44ce8927013208a2132c0050872018c05f800900de0504132893d1dca269c0ec859d0cee0cf40cd815f058a0b4c40d8981134623ec8be4265800a10e40318007001201bc09f814107ea076457691290cee0992576c52918a910be002843900c601bc2ea85f103a90b7e36186b50c2e0a246268b2517c62ea46228c5900320f0c9128fd28513080400c828922022fbc5d988cb191d0a262fc83b1224a01d43f08fc91ea6) (ReplayFast.packedGroup 6 0x960048005006e00d401c8017000e009406680f3045602540e2820100960d8c204842f05be0f1a217ca87186910260048005006a2e4421f8b4286c7305c21f8b4e85bf3db414d4201984e2e245e582df180d04e609c86c7084a16fc23940f3800e033430a8009000a179432c86c1085d033607980250012001400385e50eae00245f18bf3019a4802079c0250012001401c8007033a01240798ebb04020d8c066922b08121f843578fe7034a18346284409802e01da1b1c6c7001200142f28659087108060048005007200940798ebb033a00dc00385e500de10241f786590d82183c1b1820081e700940048005000e179411580f308121d5e32c86c10873183c217c2010cb20b9c2a78aa90d5110260ce80170012033458c83ff8092067403a87e10d5e3f9c72f8f6881e7002400283e701e508ae004800500720e74079813982720e941db8c448273309c1d58c2a81e71b1c212846c804b0024002800700de00940ce80f3200601243098037006a00e400b80090bca2a3c09c822b16fa01d408b87e30fc207ac44586af21f23f9c203904f172108ae01c8a8f009200dc00b90790fc61f8444586af1fce08ac8998365179e31e4203811703d6413a115c0370b86178c0d28bd303f208aa1e8cfe7034a182c64d422b8bca0b9c2a786590d821aac55482018d0202bc3414139951e01245c28bc920f2496489687e1186a30e435786590baa1b3c61e860b11ae49f2012c0070012001401b80250272080401c8017045607141e880790fc6222c76f83ff180644345e343ff8012001401c803717b20a6c62043d1985e2f3c60782df8bc6457a14dc5e321bd0a2648380f511fd08ae0128009000a00dc01a8b7d00722e142f18017027e01e43f1888b1dbe43e40c3840703d602e2100c009200504e601280070012001401b80350072005c5ef8b7f178a178c03c87e311163f5c8018bea81e7184c0048005006e17940a185570aba050436383d11e0619540e8877f059a1e2409684fa804b0024830800780de001c012839d112603cc1d883bd1ac2309c90c8009006e3afa079c025000e0e744498c33076e319490c83bb18ee0edc63283a5189a007c1ce82f905de002401a8dbf171e32242048b63043a011403892590fc22fbc3ff86211e563aac76984c304fe40cc5d94025800e00940798c33003e08045f7822b189a04e4306804900ea025483f87e0827300941008bef0092001c0798c33003e01bc09c807517a21f8c2f881f50336222c0ec826704d22e3c6748c8c845700941008bef0092001c0798c33003e04fc0a2822b0012019409c8b6300ea2f443f187e103ea222c35780bb1ff6099620390be845700940038143028a08ac5e88037002908ae100806f03060752100c025000e03cc619814104023dbc01a8037171e2f442f1915f0456304c02392348457009400380f3186608047b7803717a2178c00f813f00ea045c3f181eb11160d9420380b8840304fc0a28c4d04022f440fa80370165080602580f3186604e401a8b8f0bc6012c00f814100ea457c3f187e11826222c76f8f5306ce33a47eb81890916323463b82430bda1e1c38b86cf191e3f3c91a413981e630cc2f1801f027e051403a81170fc607ac4459119017503ce01c807b88523e22012c00700de04fc0a28025045601ec00b801f003a006c7b7842f027202ec14d843880f708ac012800701e6080413282df040210bc7b7923d007200d401b8b5318562e145e4804500ea1f8c8968edf00f630e2132c007004a03cc1328f6f007200d401b8c350d721e6a132c007004a08ac0798201028605141328ef3053636ac6338be70bba0a22132cbdf1d2a01241328074853717bc88b4265a4560a6a100c42f00123e22079c22b004a001c07982650012010c032921904022f9a132c0f30456009413282df85be2f9c02482df1d2a08061008b5a85bf0be4177921f0459099607985db06b63a549158265008a01d414dc7e11f921abc45f90a3220909965a582650513012473f40f3800e00947b78037006a01ac115911501e62df45c6906f084a2e4432c923d0d862d0c022811703d64572079c0251ede001c01b911500d60d6c11580790fc61f844458edf0d5e1ffc1ff8ce910be0a2432c923d053636ac6358f110bda07ac34286b501e50a6e92b8bcf18fa01ee78885ed03d601ea144c06b1ede00dc01a806f05f20bbc16f821d1d56076c14d8621051201ac1ad906f24da319c93b83cf09863caa16fc0bf20de0992144c04524962d6a132c5610aae153c2ae8af68457009400382650512002401c8035006e0b7c35e8757247a1e6c2ed911520de42843198bd3172217f43ad915f1936305c14e8f9503f21f34432886b107a1f54115818906a63b6a3e6d06f19d2217c64b8afb24d91e6e0a08bc9170a177461a85fb0c5a22e445f8edf1f923cfc92a92368eaf1af401c8037006a1d5c5e48b8516a6177402280750fc63f2476f88bf031218b412985fd0bf630e461e879b18691d5e35e8039006e00d43ab814110d6222c3f588b900ea428402280470bfa2d145b782a51f851d5e35e87570fc601e23abd1151dbe176c1b3848b214218cc2fe875b01e62df45cc818904861ba45ca85ed0ead03ce319875b214217f48378edf0bb60d9c245862119d2217c41f8189048603cc173854f18fa49b43e68c80907f))))) (q (q (q (ReplayFast.packedGroup 6 0x44ac28082af0bba03cc06bc0d7184d03ce01580f2845b001c587822d04cb01f4002422d805a01ea0c3c60d00ae1abc7bf81a482fb0be4173894b039a07da09cc1390ac2155c2a7855d18ce31442198ee882730be4177821902f904660038b0e817700ac2f1818680f704fc0a280b30cee02d2012c007161e0bbc173813f0282073c939400785f2050c1778145000e009403d80bb045a0b7c08c81390d8e0054031821d02f904e6012807b0176001c132822d05ce0bbc0e081c506b2486c0d581391eee253a09cc39d112604e216fc39d045508b6003807b073a08ac012807b0176001c11682659d760254920422d804a01ec05d811905f20bbc10c925102fb05040698eef163210fc622411998a20e941d583af186a319c9358c78817701ec1ce8025000e0be417786131ede02ec002804300d2019410b83ff245604641c9817d045a099463383c118f1099617782f9042e001402182f51fce20cc7e48265054e257416f8435175a0a0c60542df968a0a0c5a74265800a010c0e58aef00e108b6915855702fa0bbc17a84e30f8e0ac44b7895d07a220b441787f7045a15842ab854f0aba2ccc7748bb700320d8a116c13f0282181c3488a1482fb2f9c5a5843517e504660128f6f17fe001c03d80251ede02ec002806900ca0bbc17c821707fe025408c85e50c260e74363865502fa010c2ab855d045a09943bf84fb0725099613283bb24b230d2132cbaf20be303a116c2e705de1e241ac813f02822af20becb4b24b22d9a05dc0bb00ca10f205dc0251ede001c17c82ef042e0ffc03d839d112602ec8b88c73076e10d45a940bb804a486203dc025000e0be40a182ef028a02ec08c807b1ede43b410b822d002a010c0349219245601d43f187e10d5e1fd40be8fe717fd05f62b085570a9e15745998bf31dd244f45db407b800e009405d8119012a1b1c03d85e5184e4864002804300ea1f8c3f0888b0d5e05f40318be31fce314432c860f0d521ab41e381f90d0209940d2417d8aae01ec2a785610aba001c01280bb012a309c90c8b250232001402180750fc63b7c8b28bcd0fc21abc16f8a88817701ec05d8c5c819b0be41778f4c817700940a28143002a0334003902d004a3dbc17c813f05de0514021806900ca085c1ff922b02fa07d40e580bb080e10bc00f80750fc61f8444586af06ca170c0d28bfe885f2e945ef8c351806181c7fb43ff8c2640820bec3ff02fa30ac7b4801f24490ffe09f814517a630d400e811700ea07ac3f180bb111643ea0bec13f028a1aec0be81eb0176101c1ff8fe710663f2403a8435003e2d4a1ffcbc517be00747b590f882fb20e45e2811717bd033603d8025000e1794002817d019a10bc7b7806521d60ffc7bb904f247e3464589442f804a01ec002817d019a010c00385e5164a006403a87e10d5e10e40318be31fce314432c86c10c1e10ba21cc2df1ddd0ffe012807b000a05f40668043000e179417c82ef1ede01a403290eb042e15b403a87e303960ffc58d8b171626417c58f43ff85ea0bbc153814107fe2f7c5cf8b4b0816021449f913913050ffe30283ff174a10e45a2460598062d3c21cc40b20750ffe17782f505660a0c82f82a716a60806205898282fb010c6228b291ede01a4032801917ce2eb40be8b5b20be302a066cf51000a009400385e505f20bbc1ff80cd0c263dbc032821712c248ac32c86c10d5617541009018819b0014021807b000e2c94115801900ea1f8435780cc87ff3d4403d800707963172066c04318a23f9c5f180631ddd01ee03d80cd00322cfa03dc025019a007400f83ff00f62f22217c6a9078e1a021ffc02507bb04fc0a284ca8233007400f813f028a02542b68bc9084a0462066c025019a48641ee80cd06fe0ffc2178b191dde10fc633442f828210260318f8487ff0be417781410432034c1bf8b191dde0ffc5f343dd819a001c2f286590d82183c1ee86810d0610940f581f5081210a4212860f0d82196402586ad03f210bc109811701af035c615442f8852012c03a81170fc22f7c35791568813012c6d580750fc21abc21986ad169207e4109915717890f760668025027e051405a867f01650f1e32c82e70a9e2aa2066c005000e033416f80630c1e1964360804b00ea1f8435786ad03f2455c5ff42df8c1e196436082f905de0b7c7a64363810a44ea16fc60f0d8219646878004819b033402580750fc21abc002800706c60b7c03383c70c0a327a1e3c04b00ea1f847a985610aae153c2ae8389078e3ba45db8433098e319c1f38c78878f10c421f8b5b168a0f9c2638b5e86c7012c03a87e11ea61abc002806300c20d8c1c483c708623f9c5f38b9f07ce131c5f543c7809601d43f0800500c60d8c03086af06fe2fcc4a88b33176e40ac1f083e7182e072c91f43638c0a18345f940cd809601d43f086af000a001c11580cd06c6018c0308f6908623d4c357804b02822fcc5db860d1ffe0e2408d89ee86c70dfc002814105be20ec58c40cd800e08ac02580750fc21abc01285e50d8e025406682df0c2a012c03a87e11ea607041e387e31dbe222c1bf8655038a1bfc87b8af9249a1ddc4aa891f22ca3d9461742df86fe48849159156819b001417c82ef0282018c066422b8bca1964360860f0baa195435482018aae0bbc79640f386ca21140c340cd8432034a04ac3dd24e1) (ReplayFast.packedGroup 6 0x33a61a2835897cf1c7408a8be699571c845584ca786263982651c6350f252e3e24187310dea2e3a5f1c33d0b3e2f8c8e74c9f8746333260fc33d183d326e11a82a6992f15240ab4b4b80b62d2a628c09318a12f56189857717a9323e47787ac991b016c0964c898c721752640c6110f8d2c6e2c28b1a98fb0bfc2af809098f318443a84c6f8626398440891b498d712242b14c678b320cf445d811b17c5316612e82fe98a31f742b64c45863a065c0808272987b016c0994c39805a07da60fc1df042e3a3405f868d183e404a61ac00d026530ce0db8218985f09cc8688e6e9857076c0e9805d1f29309e0178278983f393c8e74c1b824a468a60bc739228d304e2478dd6966f0d3473147cb815607da394c73f02520aaa393c585166d18a639387290f9618a25d4c5ab06a22ea2607c3070f59302e3a587c6980f1c044b347b78e461eda601c6170eb12fee382819504f110be05e869b085d2ebe0c9827297532ebc5d48b3a97ef166c8c54bf38ca61e525f7c7050f292fae59688fc97cf23845f1ce4f02b92f7e470916d02b92116198884497af473c764901297ab1ebc740856c97a70bac13941e38f4a078c17f4bd1863a06643828274908b238c477884516592e160588b84979f193c0c681d2979715dc1898bcb02952e560658b94979b04048fb4bcb9d0222c25e4c6dd0f5905560aa80b11e3d2f1e3888276978b03ec0808014977b0c7c7cd4bb7863a0bcc12e81f6976704140c04bafa0fa3b040318426975b172481f4ba9a29e3b04033816c974b0db45a44b9f835601f40eb4b9985e60b9413a4b95819200525c8c3f508420fca5c7c2390db52e3611c86f51e392dfe5a48b7f06f92e2611b8014970b16240ab4b318e922cc25bfcb49001200cc1cd83f496fb100420181e896df3ab417f4b6b831a07525b3c64d0d912d8e11c82fe96bf17342e4875496b70bfc0f185d496af00e41be4b53802604ca36ac6d50ba92d3e212846e969701642134b4987ee0fb402f839a968b02c40c04b43a28e44ac05e425784ae0bfa59dc5ab06a21f1a59bc10502ad2cce35385d496631d0c2ea4b2f865639d2596c7df06a92ca62cc815e964b0d2417f4b2182362c7e2cc815c96370c7408280b102ad2c56296810516292c660ca81da962f079437f4b1586d612f2589c5d50e7a06dc1544b0d832a175239ec7330e7a1752585c23520c92c060c681da95ff1a7435085d488870cd42214afb8f323c6a114c60d04512be6024905e95ef0ebc9334af58bc6436a579c5ff21cd2bc61da8d148a370ee428d4aef8772342a576c33b235120f62c2883c8233176408c40f38bc203ca55ec01b24a92ac62cf919095530f148144a8f804e44c2544c05521992a1e01590c8942b1454852479d809e3fea32bc79d0cad24f6187893c91c3167c47048bb866e22ea2b6c3130ad927be02b915693bb15bc8d949a38776401a4cfc02919d113c630c84f08c6300f4318498180aa3f3a1ffc5f107fd0d8e130836285bf17cc16f49678b1647a24aac3e51e6d25460358f2a929f00fc7d745b7a35e3c642db494b869e1a9c0d68e8c927b15d4909492d9dca224c0fb41038206055a493c59f11c6394c726815f123f08248e748e1867a1ee246bc1a91f4122ee2cb917e910b1ccc39e921090e3168c1a587c290cb15ec23285c0908b167c7298e4d02ba0a1c3dc483f8b2216c241ec1050e0e12ea41dc7f70baa1e8c11c8e628fef06b43508e8c8fd31a8c05e47cf965e2cb42b147cd8f9e05723cdc5b10eaf3c643dc46ff868e45aa363cf290b65181618391868adb15dc0a64561898a340a2aec03d096646922abc5ad02fd132e1a786a30f8110f62ce87c30f7e0ca4346919502bd10e639a9026885f0d442d580bd0f861a7c813442786a236521ffc03703ea066a1eec419084e158a1e8c5ed24e90f1e00e85dd1d250d8e07186d285f3012485142df807a36e2132c3e5218d08b601585e306cd08ae02d8ef4845341dc7f6902a82fb19640a2c6190d5104e62f6900c823317f43ae862e81e7094c0c440d780120e5a066cff1072d01ee3b4862e804b0a0c428402188421a02003c5db077239fa002c007161e459c90d807d0042009400282ef00ba0be402c8217120a01ec02f8ab1121a2c041ef922707520efc624407b804a001402f85570aba008402d84f904560734002805f00b20bbc02e82f9042e48ac0be896112ce0e043f44025a2ce00842ab855d24320f7444980252436017c02e805900b613e4157807b1602183c09c407b828a04fc05981eb1f12101c03d80d6804b459c012808080f7178c0794025a2ce3e240a2813f016619ac03d921900be017402c80cd0271008608c802100be0f5c1324021823208b4132925122ce009411682f905ce0bbc17a814100ba016410b802117c631145ab907304061af44178b0b107a21c411485ef1faa3d7444981eb0fd212b40cd81c904ed008602c8b75045a009492882ef00ba0be402c821700b6010c0a08b0b07460ea46158be7175a17bc7ae889320e612b4594882d00422e32012d251004a31340038b09045a319416f8265a06e0012116c02502860514116811907c60fa48b38265189a319400a82df80b210cc5b1426585be04fc0a284cb04c90b7e132839d05f204fc2ab82ef0aba051405980b503d6101c335921b00ba016402d8139042e)) (q (ReplayFast.packedGroup 6 0x467c452526d8b2246da934c2eb05c209d2933c013001a02da932c0e5021548ee1988afa95270c4c5494727863e1c9a91bd23b121934262408d08847308e491b5263877a37f2592c14116493e2e7c58272a4bb497470283a51c39497e1d18ccea4bb0ec41de8df4a4af17c434452558a2224427cbcef51f2d49462858912a49f159c2b289a89fcb17b47f28688a49b17a41bd4ad98e461cac56c524b949a141452747d99d421eb23b9c7d90ee5491e8fd89228f3716443cd4c6b846e31aa922c5cd252531ae17b823918d5490618f8b89178a09da91fd07d09ed48f67728278a477145448c51f3846a0d2c1534d09846e34220adc59323e6056a91cc70f04e948de37d8f869a2f15a42b389ae894f345c48c449d894e12725adc31d16b548d67098e2b07623352917c5ef06e92d5e2f78b56a10f164c8f9815c94ef0a0c77d49d98a262762535ca770a1a144c535425784c6095a6dac7a1046a36d253bd08714ed48ae17982e504f5489e2d68180a44b0c7c09f922197120bfa90fc8550b65486e2e885c90e2139d630283071ce948662c9832f102716cc409815ea42729342898a52a3eb282c2868a069db7164c19791f4942b285453b850b14b92f1e13b86cf1db62f1a900c8550a753fb648c82b912112d4e0078b528de71bcc7f65151828245440b651f78b061c243d8480b8dd2202a8f4ce7d0f5d095636e8254851f0bfc1478216a3af0e8c54351bf8bea1c4a8dac2c9059e090284bc2cd0352425c37f51b38be2066a8d4c63d0f25454615182fe97f7004c11d91508f970b4c5fd418f831e1f2a617c327185d468e1a88c1723c604ca8bfcd531c6e37147f98e3285470a8c8bf504f8016413a8ccc00b0012033a36ac6d50ac546465ca912aa317169c8eb517f81ce45f636b8240851b08c419a828ca2e317b438c4b8586462e12081c585064602ac081516d862e4332795c3371e5545ae2d48fda97bf0d1c5ef5167863643328afc2311015457618d90c8a2af00ec0fb512d847644b28a6c3070f5d44ee398913aa297120c2b1513f8e62120c27b513d8e621cec8dd513b8e76484289cc4e70eb144de30e8f58a2670c343d64ebf8b9217c475f51318ba21382896c2cd11ad09560778254a14f002c85350cd867e433274dc5271d3544960e3879297cf0d1c0d4833d0b3e235c5f382a8a24706f40fb40af831e02ba800c3252001446619282fe99131914644511383ee19642f8868090170c2c405900ca223023c202510f8026004406850b98e6e42e2886c4010ac502be05781f6a2130d1483251058db21214120501f8682407a880c23d0551307e0d48347183d43ee0d483471d193d5e1988f56a1f3121c36d50f1908e1eea875c2d703a5439e3d1823f05fd02d6009800d0169437e00980b497af394c7268bd6a0670c048524f2b8b2e3caa730ce61116203bc81950dba01a3a044ee50d18ca63b52423c31311ea23f44238b2ca19b0b2c1ac50c98b06498a405c0f51015431e18b9060a17f18040d350b98a423f6a852c33105760d52851c8571c9a3ef2813c1d3204e076283fc6cf0ea141e61a0906585aa0d62605c34b1815346e2c387b10cce19e468d5061867e0b241ac505f8c261752827c00901a1396e1a48e5aa07f194c0ec503b817e0454816d02d0dfd40ce36e8e58a05b0bcc46b48478626211a814c2ff011b084404650278062479a150c2a1042d408611e86f31f0d2f7e7298e4d17be0bcc5eb501f83be401c47a881517ad39de73b8e7d1f7940767b485591e651c0e38186f31665404e3818794a01b0c2c2b880f5029540261958354a00f0c4c2bb90039cae1eba5ebc33d17ad3fee017810896430cd45904ff98b921c4a7fbc3372339211e4048e571cc2166612888b0851b046c2cc828d108e05727f7c5e70e25202e40582549fdb1c0c2ea4c8f8aee0c4c647856c9faf0cc48ce4b338d4a2cca61acf9d186a02da7e7c5dd03113ebe004810a9f5709dc01d82749f4300bc0e84f9d801e002405b4f9b8b3e0cf40ae4f95867a404a7c4c373020e3ad27bfc6af073a42e27bbcfc31e9d3dbe0f280a7215d39560f28e549edb1a3405f821a9ed7147c23e8f6986d63ad2092c125237d3d962f686829ac318d46b04f5797d61eea7a8c07d03b1102610e840904313d3602c8f849e6f17c43414f2d835a086a795c72b0f792c4e11a87050dea2c4a793c7a520113c7e1a08e5e9e3711f428f858106d612da781c125024200525b1c7a316c53bd601a803704f13bce19091c09de31604778408d811a448a617c58b185e196405e4eef969602025e6c589063e2f32743c6cf1d0e1c425d7c31f02022eba394c3490e512ef63838bbc9d931c1c2c28ec897bf167c19e8e531c9a2f7a76dc2730bea09da769c1671f55306e1a48c1a964b08d45924b0d820a2ef413c823916193b260828e589d8323ec3de4ebf83a6076c02e81ba9d770d641a181789d2b04a464d4e598a423962731c64d0f29397672e88b09cbf0c541ac4e5b8b5204a40b64dbf8c3a1d426dcc61f0ea136563ee88fa991f20446474c818c1e32026b0c61f0f19346673983549a2b11dc3e6c5990f99344e60381809a1f099c0ab4d0b80b2017410b4c2fa28e02f430b81128f6f0b3c1ac818d059e0c7417582ed068630ba199c3330f6d340e1be9129007207da675c34106b130e618e81971871) (q (ReplayFast.packedGroup 6 0x13bc54689550bca0e74019837b0b0207346cb80450eee05ac71f8e211b66178415e881f0d5e3ffc462827f1afe05ec25d8e59090230f20bdc17b04550af6870889319f105ee3be87771c7e07346d985e1008a093c24585e50c221d6c39888cd09e616a42d08d7f118a0a0c425882d057a3b7c1a990e102f6054467c48cd9d222552251c4010ba905ae3be8c23002e2a344aa85e5073a00cc1bd8581091607346cb80450eee1d6c1d38e271b52093c2f088cd103e209435788cf0dde17148158d7702d613cc2518e5882d70e9c1ce8da91c4e093c2f088cd103e1abc546803306f6122c41288cf0dde17148158d77109a16040b584bb09020afc13f8c3c82d70e746d4824f0bc22334546803306f6122c0b584a2919b43844498cf282d7207c41286af119e1bbc2e2902b0f3a35dc697816b1b31128e1ce8a8d00660dec25183dd09df31cc62e83a71909005e61187770efa233400b84ef18e632145ec83c1039a2c3a277c77d0eee308c6cb88cd002e0e748318f39008a1794308875b1efa36cc88e8ee50916235412884ef1aa93df63be87771846365c4668017073a418c79c80450bca18443ad8f7d078236ac88e8ee50916235412884ef1aa53df66cb82650efa1ddc61188cd002e0e748318f39008a1794308875b197a4474772848b11aa094465984ef87261cc42778e919d22175246ac283057e212442586af11a9233671f8e37078209946714017808a1df4611839d20c63ce414185e50eb6093c2f0801706f6122c15f884b9096212446686af25813ce66be8d7f0782099465a4e91880212ca00bc0171df5365e2f286110fe71e8c3d285d48fe3006457c45c3804607b492987f10fe6170c41390e09a9743fc87b4c238c9e1084417c39d08d91fc63ce92530fe220ba609cf391ffd2a365468c131c420eac7184c13875e0f0470d4a8d99ba33641d38cd28317062c70d8dfb07663882514c24d049e356244bc3bb003e371c57c8d7e90cf37ec1dd8e208fd734f41dd8d248ddb1bb46658cdd07663362376c6ed07820eec70146ed9c120edc718425384a633741d28e0884a70e841d78cca8317062c704839f1c61062e1bf83a7258904de9518db280e7008c127818a808b04dc039877f0efa379c2f2839d04a633041e083af1bc6377c88b90ed20c6440c6778d1f1ade36ec00c80451519094e1328ddf074e0f7c6f141378efe01cc09b8cc104ca377c3be8de707ca00cc0e38dbb00ae18341298d6f20ee21d441a808100b206941018d1e84a701cc3bf8137198200cc86941378efe01cc3be8de7026e35bc1298ddf0eee37bc2f2875b0ca61fac3769249112d094e03985e507961ddc3bf825306f6184488388670946308c61283dd09de0e4a435c7310ba9219e129837b0b0239641c942539bde00f401f82791a96365c1298a288fd7122c249837b007a352a09bc0730efe04dc6ef83cb20c504de3bf804b0fd604dc6dd47eb80e61dfc3bb8def0ca607046cb85e1003a45544498cee826f01cc3bf87eb0fc21abc7a987d5098618343bf879d1ffe27bc09b8d1e8fd7012c4338de322161faa433c04b0866347c03081631f0a1fae0788cee8ddb131c28c40738efe375c3be8de70eee37bc3768cc1134621ac3f5801f257201cc02580471bbe35bc329906290c3012403a47d58c1a3df2376c77f258e378c95c87771bde375c2ef877d1bce304c2f286110eb607346cb802b1fc62184433886b0d5e233c3ea86530c9e071c5438dbb03d61bb46f684311fce377c0299063257d1bb635786591d22061c3d38ddf0dda450c2e2879d1a3d4b1e95c87770efe1df46f38c131bae07343278d97150e07ac0f68cef084a1a1c4b380b8a5731dfc6eb877d1bce18441ce92b8a58b380c1d08e1aa587375c7078d9d1ae64b0c6de52bf9b0e35bc95f8d62a5870a0c12782bea5831bbc2e2902aa57f00ac87b4f7b9ef6062295ec02b03154aee02f8ed69827304c6f74beb97d646da90fc591243e46da95cc3a1077633048498ddea56f37041d08dbca56b11c471852b38ab2152c25b52b18b422b12957c5510b814ab64d0845713554aae18a926906b14aa62c084b6933b11744ce52a79b5638dc1278de29f5f00447d752a5862e33a2951cda907423672907c57f02ad41b690786810f4a41b2805cca720160572950c591060e0cc42d988a5114e22bc7268e570fbe46dc3d683550e3a1b741598790a53f0c1c41f879b114e22bc72b87df181e1d841aa529d8ee2303a94dc34f0f814a662b588fea52f0d4c91352958c260e4a949cbf71e3214ea948c58d0a1a16c2443c9dd0dd6221a947c30b02954a3639084d6a5170cec3cd4bcf85a62f3a58ac70716292bde00e8af695270c145494bf786762fda079c02701e543e611f90f889e301a4278482b80ae20aa7e6c63d1f99201602b88049d5f15a475751d380d2474a54cc337153134661828d18a1cf050c8734927865a249a8cfc591233e16c2944c4e524f14a1e66383b519b529be28a8a6ea50b0c443d6528385c20aaa549c30f1525346668c814ca50317cc1be527f8b22164c4a44e819d02230a93ec0671f3d49ee45385b2a4f301a41cc40b3801e002405952778c421752939c4bb09721c3c01c837896af10a45ab5251a4a2243292ad2551219497e92e8cc724be336a91ed23d097d49c62ac854b0975487e90f88faa33f) (ReplayFast.packedGroup 6 0x22f444a88b9111600c417882f7033e0aa45fe876510be17244738b8111b22f841e684ff091645a426184e50a322fb246cc89f11b22fb2473c05b04560e2c040485f85ee0bc40df81c9033e0aa401887a50f4615342ad86070baa2f842fa819517f2267c5c0822b01c2139481e419f8f4a157c17e85550a9a17c489b4001837e0724433809f1172222c35787a50abe1e8c17e85550a9a1e84000819f10be187473284f5226e181c3ac85f504fe239c5f68be11fc62fe2473d073034607e44738b6116aa3f8c5b6485f833e00040df81c910ce027c45c888b0d5e1e943d08c1300ae320c42f8cbd040a1aac6294cbd834609fc479485f85f61e8c17887a103f208640d1861704fe181c3ac8c2909ce176c1b38c4b0916217c7f18b8b1d9e315a609c1bf033e0bec1788c130432185c3d287a30f421aa42f88afe98272f940288edd1699067e0df81c910ce1abc0cf8c1319062f940288b4c990741cc02b8b5898270bdc1788c1298bb302402b8bdc833f067c611c2f705e206fc0e48c13855220a20cfcc13037e0bec1788217120a067c6114c1385ee0bc40df81c90552219c35787a505f61e84609821712ba308c839820517b22da2611c7a50f422d341048bd917e9304e17b82f1037e072415487a505f61e8c47982190c3217c42ea4bd98c321aca4aac7650ec6304246cc3d721b9233e785821690cf07340df81c9116e027c64a46ab8c2e1aca303c7a50f4617dc2ea45d783f21aca04fc0310f4a157c3d182fd0aaa15342eb86070bee44dc2ea85f90c321aac67f809f0ede1d946418fd51949027e3198f130d7a027c63446ab9842219c08c8c111faa3072303c7a50f42181c5ee8c050c0241bc8508c190d6a0512303c7a50abe1e8c17e85550a9a17c489b85d50bf218643038c37187e1d9478946078bb641bc31787651939175e01887a50f42175c3038a770d5607e4612895517c2233c850861711b1255662f89ef106621cc3ea84c31886015c3d085db21421bbc73386b50eb6344465646ab94ee1e843558c0512aa428253bc5ff0c022f92355c7a50f4229dc30b86ab0d6a42846214a77995a1e843b2863312ab1ad406a48cf97ca2f845fe87650ddd181e01887a50f4617dc2ea85f90c2e181c5ee8bfd0eca18cc1ef86bd17d1181e30388670ede18cc35e88cf10c60f7c62348cf87be31c2433cc210ec618cc35e88cc8c0f181c02b8867182230847ea81191839219e67f8867112e320c35e8eb090cf0f8c7ea8379194a108475886bd18d9181e6048c4b19fe3f5462b45d785f60bc410c85d718122f9462986071e2641bc67f876f1852315c7ea8c4a8baf32842ff8f130d7241bc31685d70bb2310c3ad86b910ce015c21882051fce20cc43987d5098623343b7889707c63f541bc8aab18da119429b48cd87be303244bc3df18c5219e5ee8bf90ede3f545f6484b8d5e41cc5fa843f17c921262ed85d91875208618d87b08fff0b4467547eb88b63aba377c5db07463ec2376c48f0bbe1bba349c6010c5d17163bb8fa689e7167c19d8f2f0d32206c76042a185e60a82277c3310ad24a7a234c69315f509961888eae84a7164c2b4881282f70c842be91c082d70ae48044137868a1f0a00bc0450efe1ddc3be875b073a193c00b816b026e05ec0e681c71b8a36f46e68dc71b22177c24792b7005643dc8598825104e130c44a886908d2145a0bdc77d002e05ec129886719a505ee3bb8045073a005c09b877d04a61bb40bd90ed04ca12f67ee8cbe84cb007c1dd87eb1c7e371c8b081c10fc636cc76f90f682f7383c6de8ccb1bf607048768d9d1a4a00748b0882121ed04de3ad877d0eee1dfc022801702d605ec132816b1c060e7409b8d25009e080c25e8253199637ec8318d7305062be40d080031062200c08f84c3231912f670781cd1b3a093c25e84ef257637ea277c60d1e763d3c6b941379c1e0e748768dfb04a6073409b824f097a3d3c60982831ae512f6707802f097a09e47c68d4c84cb1d6c3be8777008a193c00b877f02d605ec1ce83bb07420994831818b19a6389c0e685df091e04dc01590f7104e21a41b4840708d909963ad877d0eee011432780170efe05ac0bd83a107760e7427785df091e09940e686ed196a334c876828300a632c410181a1105a20c44458803112a4634261811f0a2e000c234c5ad08d20da2277c75b0efa1ddc02280170efe05ac0bd83a10776389c71b92bb19c509963ad877d0eee011400b877f02d605ec1d0848f04ca04dc6bb82bd849e2352132c75b0efa1ddc02280170efe05ac0bd848f0bbe0eec132802b049e43dc46a881f104a35f435788cf21da1bbc68385c50f3909961ce8611212632f20bdc19d073a382471f8e3102f6094c66e8e2120c643b444b87ea82f707346d9802b21ee207c357817b20c6388430689ef0f3a07e476e8d3c82f729dc6bf416b873a1124376818b039a071c8599063098605ac0bd8e091c7e36cc6bf802b0506014c87b881f0d5e3f9c0d08e3d0406450c69e417b8766383c6ce92c31ae6212414180530ffe406c77d416b9b7a0ecc6e340178efa308c00b817b02d6371a0bdc17b074e099454681c71b81099613283c1220632fa0bdcdc502d7071c8818a8c802f308c1ce80450bca1dfc3bb877d0eb6005c5468033039a0dec245816b1c6e4a9c46a8f4f1af905ae3be8c23002e)))) (q (q (ReplayFast.packedGroup 6 0x1e8c3cf87a10fc23f247a988bf0faa035435a86330c5a1d6c39285d9133e32924aac6070c2e186483987a30f3e2d6462d8c471fa61af45d589551f9222fc08c863318ae1d6c4cfc269237d2556030804901e201d4593801b010e45645c548e791a6180483980491fce255445b88bf1f9203c44cf82f903f21e84473499f9ea617dc5b48b352282445c0438c7b18a626f483b8061177125560248fe70c0e17dc01f88d3012a072c00087a50abe1e8c17e85550a9a1e7c4aa8617226e314c935842118f61a244728b6b19321dec8df49558c0e267c30c8954933f181c855862292ab181c17c81f90f42188c473c6c301a9237e3d282fb05e21e8430c9143042e1aca469c0950396325204ac001012a0762462c7a30f421d3c3a884c304fe23622f5cf0920ad02564698c2500020ba417882f711ce18f4308863f0c1e0aa404a83590a33297451c82b9149113fe55a8ac915760adc56b409585ee0bc415485eb119a15542ad84ff223a02545f28c5b0a32130c27b88df118902561d5803f012a31d2473c5eb0fe5236682587d491a7000458848d189ce1d3a466c7a50f46417a462c4ab18ad22f63cf875b0eba255460e84ab2435225e55786911555217e024884b917e3f2437141458f4a1e840a24805989630c463d86190c0d1b8e1de90848baf138c3ac451985f60bc410c87a117ca314c142820515462a743908aa489ff317c05bcc43074a2c42000c1bf039200041ce80b70a321b8c8bc84ff05ee0bc4153839d00620bec3d185550f42156c27c85d70eb217dc1bc8617043220144258be51756314c62582830d7208141df8aa1153a311c232850b153d201660883ad181113fe1ce8e65112e181c88e8fd5095a13fc6048be5117a2eaa27fce65112e12b47ea8a7705ee0bc415387a1075213fc402875b0ea6130c466876b17f22e5c7dd8bba900b185c42f8a77118a1abc45b8804918b0ba417b827711a623145c08bf904a228c242fc2f70c2e29dc17882a70e76217c45b86af11a2234e5ee8c1918ba3f9a468cc01118b015c4628fe71771225e62f83a31885218e257871090bf1e8c3d087530eb21d6c30b8805833e18aa371c519016e00041ce81c9037e07342aa855b112e29dc28088630dc6217c4028c5f073a0e8c5d38be1180a363c14184cf0eca16fc4188fbb0a6222645c3872d095e1b2c61d480598b60e8c61f46e38aaa156c280911d1faa122c25686e318422ff45df8b9b1fe63292371c2e905ee09dc53b82f1054e1b8c5ee8ba318122e0c60e80db0eba2012371ca770dc62e845f28b8117f20a1c2678251156d1b8e3b282850dc62eec5bd8bab0bb2094436588d11ffd1b8e3b28d8f1062226437184cf117b315c7f98b8a8dc70a143cf8fbb15aa2adc39686e3172d218e2aa855b0a0229dc17b82f1054e0e742eb884b189644746048be51756316c431828309923eec5698b8b096a1e4244bc05f00020e748654895984a219e3b28cac90c71d8c3b78c208a331464000485f90be0ea41da8c2890bf311c1d18c2c90970eb41d488968baf175c1d183ad1861175e62583b9185114661ce88d889ff176442483df18d9067e35c8ca0816f073464a409f8f4a1e845ec4001839a000404f80b7189d027e00081cd10ce1abc0e48c15037e2fc404f8bb51ea61e8402b860d13de3ffc3ea8fe70f3a07e413f84ff09863fac64540b78002073443386af039230540df8bf1013e2ed43d187a1016e2d94101804f0f3a06847c085f904fe267c64840b7839a06fc0e4800110ce1abc60a8bf1013e2ed47598c22813f1e943d0805320560a0c7f385f90342175c645400190ce3d4c35781c9037e1e9417887a105ee0004153809f0c0241cc28c80b70f4615543d0855b17462d1c02c884b177e067c5d584f900ae1d647f386171771212e5d885550ab61c74142886309f6068c5d582051b262ee228cd0730c0214645d18b4710962efc1428fff03462eac10283d722862ee2425c7a11cca2eac02b89ef0faa3f9c0fc84c31fd62ee228cc6010f4a1e8405bc05320563f4c0d28fe7183230840fc86aa813f06fc17b82f10392000415388671ea600c43d187a11742027c53b8be520ee01544c08bed07122ff426187590c2e212c5fa8b4d086201645f483e90101027e00081bf174207245ee82f705e20a9c433809f117a225446980310aaa156c05b861d17fa14645f684fb147d146602f83d7010102de28c805f0f4a1e8c30385d517c217d45fc876b016e2ff414386cb0e5a130c264839907ae2fb205bc7a30f421d6473284c3016d14663d287a30f4217e42fe86070baa2ff45f085f50eb21d447328bf909861d6c05bcbed091e1462000c1bf0392027c45c888b000217e4300885f14ed000643386af0f461e8400080b720e606940d381f904fe13fc473861d133f13d43ac48e79ea61abc7f381a704fe06940fc90730abe1e8c2aa854d0f42156c47387590c2e23cc77448e789860e244798b5889ff09fc0e484ff11e62d4227fc8670d5e3e044798b70816f00040df81c910ce3d4c17882f709fe2f941c484c311ce267c15480b6933f1e9417d82f10f42185c467c8cf0d65239e4258f0b169902de0df822b17022f940e48867013e22e44458f5300622ff43048bed16a623641f183e917c22fa40148cfd245a2c7420381f5016d23660188f4e89ff06fc0e48bdd013e) (ReplayFast.packedGroup 6 0x2d56193815696a30b0c83d4b4d8b0e3bca5a3c3012146429259ec58309712ce6739814a966b0b4c0c6827896570cc43cd4b27914e395c4ee4b2385a20d6258ecf190b5d2bce0628d4095d3168c2e04adb9cfa181256ac7190f292b262d084f8958f0d047b04abb8afa16842e04ab7a40223b2552d25d075e0f141dd8df69547169c2b14aa187420eb46644a9f8772334253bc5bb0ac529267ff8a3f8d6243da51cc3bd193d28b611a831d235526f6740893c933f0c5c884498183021ffe18a87fe92ab0cc41aa48e78dba03bc5e548df81262f52469c7850e25125624a8368852b0a5484748bd8b92173c3424867850a08140d146ed8bc200ac7bd86ec90bf011c42f48618bba18b242fc01d00ed0afe3b382be9097102c55348498972468425d48058ed63bea1b3c02b06cd1f3e2be88208dc71cec27b46e1984a1dbc64a4681879a42d232bc6010d7a28e2319c6190ba9027e0fc809e812b3f8c74b80948c0f1e943cf86c10d0117de3d282fb05e21e8435480d50c36085a2ebc61b0d6512d61288a2c886f10dc42044298f461e8430f829d0ea10ffe64a875d19510ff634a869915d109a635c804f107101ee3d187a10c3a175a000c00100f6317a0fdc0470dc501ee03d85f100f31e943d19276804315a4950400180022c44010807b03823252010c07b0f4a1e8c1d880790bee181c7ba861f03f609a443387a50f3e18cc35a86bd1e2600846344269876244520fdc07b00f2181c30f87a50f4617dc7ba803f076206f460c8c210d7222f431988b71ea640942188c1124d6303203cc07b037a309413480791952176c00f804b0f461e7c2fa86e31d261f8c3ad888b0e22122c0a24079876217fc0fd8079022107ee924887480f3130c1348c3b0bea01ec1d881fb174e0ccc61f876507621e8c03c8fc9117e3c4c93a8c3686671e8c3d0861f054a1d620fdc4c30f461e842638981186230fc3bc81fa84d30ec42ff807b037a09a4602911519fd09a603d81bd0762012c42585ff19fe30920fdc61f0e9d01ee03d8c00833f1e8c3d08781033d072e3d187a11b7d01ee000807b1621067e30e84e30e9d02563b48f3c80f7234c04a81fb105a222c0cf885f11a607ec35788b700f60ec40cf88331f92012407886010f4a1e7c424862d0d6a072c08c82691671072e46981fb0d5e22dc03d83b10c0218b435a8fb10eb6012404a8e7f10663f2407888730faa130c3d081cb06661d4c30b82c507fe2cd2199c7a50f3e2cf4134c1f51e6d072e3d287a10d52231464e419f812a234c0fd88331f921abc45b807b076209a443987d509860124078819f11ca2ce421483fe833f234c2af85550a9a156c19981cb033e0ffc3e741cb8eb6181c1bf88d3012a072c3d082c5031a10a43a985d90eba188c579923118e1067e0cf83fd15e617641ff8b3887fb0ffc595433391a63ec431985d90d7a31fc0cf8c6c84d317dc3d1879f04d21c641fe84b50dc2321a03dc1fb0d5e22dc4198fc9105a222c4698601012a1e8c3cf833300f621841ad85f70cae09a438c91bf096a1d6c3708c63100a0f0c78946e195522e7232bc6070bee1e942af82fd0aaa153437085d90cae315c63f83c30d7a44dc3198763194901ee03d886190be212402488610dc630ec3b48c3090c31804349862b078a0ef435c880490bf1e8c3cf82690bea1c642458c43028b176c1de901680f711243d1879f00f6195c13491bf0eb60514319839d245101ee30087a30f3e01ec13491bf0eb60514315407b8c0242ac9148c5718960e7403d433383f61abc45b88331f92234c300809507fa0ccc2fb860710be067c370485f8092176432b8c57078603c41e4889316711b8637083c322911b863d2855f05fa15542a68c4718da44dc30c8c7118d21d7435c862a866702541fe81fb0d5e22dc4198fc911a6212419986e107860ef461646e18c0218b437086bd18591b860249084866702541fe81fb0d5e22dc4198fc9105a222c02488d30c021e943cf8333073a0f3c61480f1003e48b459384070be207d434443339092310c1de90170c5e122c3ad85bf0a7107ee02488d303f60e741e183c5077a0ec419990731fce1b840cf8c2911be30da370cc69188e450c5ae419f807e49aa0a2c6b5033e051462f46578bb231b48558c5687fb1e8c3cf82690f0e46fa199cfe7100907ee469809511ce07ec621801f12a907ee04a88d311ce07ec42f804911a6239c45f8fc901e222dc7f3907305f207e461b8b551646021c1998fd3174e018404f89bd18510cce61b87a50f421aac61f41fb909201247f38601034e09fc17c81f90c5a18bc35a875b07fa046432b801f05f208940fd80491fce18040d388610fc63f24445922d0666405a32bc7a30f4230fc4788c3687fb1e8406a8c9886671e7c3d086e90dca1b842e383fd0cae23d41998adb059e2b1a4aac5db0f461e7c13485f50e3246fc245875b06ce3a5c34948e78092234c30080951fce239c4aa8c690d7a267c134826719322e4c2ec801b147318b48348860933f01247f385f70c02069c13f87a50abe0bf42aa854d0f42267c64e913718a601e43f08fc91ea622fc3ea863309861d6c3a9499f80923f9c3d1879f07fe2cd40788fc9117e04643198c990eb646fa214c5f70f4a1e7c134818d167210a4344495591a602543008049034e239c303861712aa0be40fc80790c02)) (q (ReplayFast.packedGroup 6 0x217c1e387e30eb63b7c77183330311027e0008bdb002e2c4403d82a5112a0f1a03dc27f184a00045ed80171622007417887a105ee300415482a720c6317c7ff882d10663b7c7e490f715ee32a4643833309ce062486185dd19290096612800117b6005c588801d05e21e8417b802504fe01ec04f8c01054e04ac0348c5f1ffe20b44198edf1f9243dc57b8ca9190e430c1998fcf1929027e0d7802480f70bc417b82a900ce0aaa012cc25002e2c443d287a30aaa156c012806b00ce317c5e1807b195a140414384cf159a06cc05b83b10baa17a464a407b80d6317c588800117b61e943d187a10c3e17543a885e50eb60f1c64a4025808630943d2855f05fa15542a68c01004a32b404f8c5f00d201ec0e591371786321c2f287950be60a0c64a8aef1885027e0128cad180230943d287a10c1a027c41989ef205607e45e1806116f2082c3558ca0813f30043068025195a30940008bdb002e2c4400e87a30f423f244348af7190e027c65490f7103e1abc4f7902b178601842738b790eb2082c30b8ca0813f1e7c3d087791d0e3fc4114848b1886051464a4025984a00045ed801716220074600804320ce3e0200bcc2505f6155417882f70ab6009402c805d00be016c5bc82171802317c5e182a704060a0c00b8cad0a02133c54e4025984a0bc417b809f004a0afc09c88630efa071c1544863984a027c01282bf0272071c3d182f10f420bdc15482a70c2223421c4c0010f460ba43cf82f707110afe0008bdb0f461e7c121824f19521e0c7f74139804a027c00082e90f461e7c17b8139057e0e262f388631fdd0afe1148cad184a000417482f7195209d40e38c010ec20a1455c42298f461e8463c4139804a027c3d282f70ab63f32012c09f00022f6c61287a305d21e8417b8c950452399462f833302720e243ad8779057e2bd413a8c7518861af41d4802500662b046008d610eb244ec7f04389984a027c1148333027200043d182e90f3e1e8417b87510712172490d86ef9f4e12bc139433380022f6c3cf8243049e09346548b9d0ef245ba09ccc95013e08a47328c5f0bfe00045ed85dd0f3e0ccc1c48fd5188600ac1d18189104e3b7c43488b906ce0d94316848b080e1ad409c4389992a027c1148e6518be309400082e905ee32a413a876b057e2b0c1d48c748667325404f82291cca317c0008bdb184a0ba417b875b0ef20afc57a827518ea310c35e83a900662b044428fe08453325404f8c25112a08a43c683331faa310c3d1879f0dde2e742578389048645c21c4c00107122f6a377c00117b609341c4caf51fba317a199c00103a508a600081d3192a225417482f106b230943d18fdd18be0afc63a82290d7a0ea45568ae715ae08843648a950ce249d215fc2bf1dbe22e43778388857f00045ed8f3f20922e72114cc950002309417482f106b21e8c17b8c750d7a0ea45738ad70d9206a455a83d104e9027e04f8c011fba1e943d185550f42156c11484f70c3e3b8c2ea81c70bda1e52114cc8718be08a415f8c25066632b43b384c5224a2b8215fcc5f190e15542ad8fd1178508a63d287a3075a0e8464a8c430c2a04d62f485d4813f321c612809f178604d462f88cf045104d65e18053184a0a0c17882f7033a0a9c3d287a3026a072c30e82bf0e5b17942ea42bf990e30943d28c950f2a2bbc7ec8c42826b067400085550ab613ec78081d2813f06746438001184a027c4188899026a418c65687670c160a140e987a50f463c0430984c30e5a1b2c65485e70ba904d66128c87013e20cc4398831109a067417882fb18be0afc09a8ca1043210fc76e8b78919f0e9c1d0886798ea0e261ef8c42802f00043d187a1153630ac00b8c78857f06746438c2500022f6c2aa82f105ee156c65682a909ee0a141158b9d049a0afa09ac0570c1a06743d282fb05e21e8430b81a304fe04d446c84c3119d04d630b83a7075a0e8463a8c9518861b1400b81348347185c3d187a111e21d642618389075a005c64a409f813e317c3068fff13de1e7413f81f911e62de204fd063195a182c14288670346027c6504c13805e3d3a608c5c90e9d00960008bdb0bba1e8c3d08e6518be015c2188ca10c2e23143ad8851004a09fc89c8bc2981b11f428e84b69813055c25c84bb007217cc20d8378980b00144364bfd85e60b94139482383da208a528d24b14a12fe62f8927497eb00347e04bf197ee393c79745af8e4246da21bc5970f3211dc2b285af114a393443e87b90f6a134416e843697db10fc71a4be98b461efa5f2c30512a92f86257896697bb0d2c3e24bd3867e2f4a161c2c31dfd2bb62c88aec88d30cec2344bd986823a325e9c2c321e92efe3268792977745ec5dccf19238d1f061a287c0976b0e9470d4bb18fae1eba5d5c3a90786330a5d3c2d51d752e8e087815690c7218c1394b51862a2d425d0c68d24752e6e19b8afa972f47a48e747658eca2e5c72387611bd52e5e3ae876b1be11d966f78e4b0eca39125c9d1b505fd2e2e8f791ec96470c545914b87866a2e0e08d8d14933b4ab422d899c97030ec46624b7b8efa451a5acc34f16b12dc6794835496db11342d94b6986a2478a5b2c31505a233a25b0c3f10a612cb65e983589113493c8fd4499a01a222424c42db85761b9c183889b1d1e23bc16d8b2c96bb09048144b598d4608725a3c331168d) (q (ReplayFast.packedGroup 6 0xeb40008bdb0bba485a03dc3ad0bfe00045ed85dd0eb61dec3178ca9117222dc76f8f5301e641dc21f8b9d17862de4070829f00c220ac0998c010986070c0888b1080f3009462f8077190e0eb42ff80170f4615543d0855b00f2300430d807b1dc60a740e1877b0eb22c4465484c302223fa4472407b8f461e940128c5f00ee321c03c8c011eea186c1d68625002e0acc2aa879f0ab632b427b84c50ec62b8c570878b0e0a1b7437985f3157e2b74621848d09223a3c11882cd159901e61d6800117b6177402b8079195a49bc7f4860880f3015c0008bdb075a17fc2ee8617118a1d6c3498851116e09fc7a981a280ef009462f807b162201e400b80770f0210a4600800117b617740128c5f118a185c90b8ca080f7005c03b8781085230040128c5f0bfe00045ed801d076223142e48617194210c463a807b21c6044203dc00117b61e943cf886f10e63b7c45f8f1110c207ac35a868280ef009462f807716220ec40008bdb195a17fc2ee862500f63ec4430875b07fe1ad40008bdb0f4a1e8c3cf85ed1eca1c440f5848b09562a1c621407b876200045ed804b003a3f2a03bccad002e01dc0e1802518be300402b805b002e00045ed85dd0f4a0bec174807b1cfe328404a8c43027231d481b8b4103ee2a9c8b286c3080e207c45e8186812b016c0008bdb0bba18947ea8ca907fe046441588b901c23b7c04f8b9c80f7009462f83a30256310a03bccad004a317c5e180771802232c03cc3a30752219a03bc1c3002d00963d287a300f6009464a86130269009603d8025190e01dc656801700022f6c31285dd0bfa01e404a8b9d013e3b7c45c814518ea0f0c5888fd507fe1af43154145802e0094643807b00022f6c2ee8095173a027c76f88b900ee32b421085fd00022f6c2ee86250f4a1e7c82d83ff0c561ad46cd409580f600940a28c8680f300045ed85dd00f600946438077195a005c04a8bc300f2027c5ce81458bde18c203cc81f1dbe1abc45c8fd30232300465485f300f1027e0008bdb004e1e8c3cf818901e6090c6548787053102560128c8700f601dc656801700022f6c94484e50b9241643188ca9173a046477380f280f700946438077195a005c621809500f62c4404f8145192a067c76c8bc2833f07ec2fe800117b6178c015879f0fc63f244458edf117e0d9c0c481190c5e122c1218ca90eb61a2a0a2c6130f12498204fc07b162202540008bdb1886178c0158025190e027c64a8fc51786011c03a87e311160d942038025190e005c3c486130f4a1e7c2f28655038a181c34486b5180232840f58838813f01ec5888c75012a00045ed8c430bc600ac0128c8700ee32b42fe86570d7a428460088bf12a23f242728075008e2f0a03dc09500f6027c64a413980022f6c42590371681027e02f800117b6404481b8ca121ae2d0204acc4300022f6c04a8c95077a2c4402f9011194240dc5a090930c42300435c8205104502566218025190e005c309878900f62c441db926118e901ee0e78016804b01dc656855505e20bdc2ad8503004a310c03d8bc309f613244a88c0105620a2c56683b9077632548598b1080f7009403b8cad00f643f464a407b80022f6c62185e30056005c3d1879f0bfa1d8c1dc8095113e3cf46548b9d117209ac4458367091645c2012c07700f618843098c95004a027c1e28b11025700cc7a7409f80ee01ec3108613004a01a4600813902562c42012ccad192a1d8c60085030aaa0bc417b855b178613ec15884c905162b4c7db80250f1501ee2818077195a00045ed85550ab601ec64a85dd013e49bc45b86af028a2f0c27d8fd312a230020a2c07700f6027c034812b162204e460085ef00f104e60008bdb195a32542ee926f11723b7c00e8189048622fc7e488b70d5e17f4281801700922aa40d38b9d04fe42dc01e87151d7a1e2c0b782d6825701a4829409f80f632541e283bf16220f7c63a407b8f4a1e8c09a4077802e0acc03b8c95008a08a403d80170f461e7c1628fef1952297c73c8a5c80f7005c03b8c95033e321c30e90950f4a1e8c02f85d5162217a41dd8c4280ef187403b9093162101de8318bc3002e067c643800117b6007402383c500ee1f84357807b0eb610a40e58c0104fe42fa03dc017033e321c8318bc300022f6c00e83c5008e01dc7e488bf0bba1a4c7ee8c00804b42dc5ce4017804a005c00081da804b009403d8c2500022f6c00b8b1105d20bdc04f8c871b2e32b40958ca904ea1e3c12786cb1586274c37683af1802310c62f85e900f104ae6cb8cad002e2c4404f8c8700022f6c00e87a50f46179c2ea88cd0c2a317c92d8c00813f009404f8cad0efa08a204fc7a505ee156c7e68c25057e009403d801700021e943d182e905ee0e2413a8ac315720a141438c011786185494485d518be17a405b407b984a1d6c03d8229195a1d843b38ca90712321a03dc75b184a00043d182e90f3e1e8417b8c950dc21dac44a8c8719521d4474385c90ddd009600b8b11004a325403d809f18be01e40008bdb184a007413f88050bda32a2012c07b013e317c03c8621004a30940008bdb002e2c4400e82f105ee179c2f48ca9188643dc41388691346321c25892890555027e03d87a50f46027c64a86150e59027e1bf807b184a00045ed8017162200743d1855505e21e8417b855b0762177404f8bc30556) (ReplayFast.packedGroup 6 0x165c7ab4c478b52481c0b64c3f87122264142834f0c321ab2056cc3116ae1dea053c0a7015a005261dd2b3085530de2138b2d00ca023c5ca80d0986b0e345964c238b0a11f46114c31807a4692612c1b10ba91c3623e8585184a1c340828727112612fa616c5a708fa0d449038b3b02da45ac614c5010a3e450a612c58b08fa1c340828c238a3e12ea610c485024603ec8624c1d8d3e04e2415c5691056226a462c583118930662d58428982b2d5c3bd803d181f17bc1be4c0d806646925fdd1cf086a3e525edcc810ca92ec626488e0973b0e4c1ca85c900120de25bcc393231a2de25c5c61d1f692de634f8be896e312bc24e808b0ef52d9e0198b5580be0202127c34f049d2ce62be85c0952b2a542e046e98dd203d2394c2350e512bde2a885530ec1237e1b58af70dba4acc46f8f32966f0ae473a4b2f860e488a3a7c57b0e9d1f36372856f1ebe1812392c725066a046c3e64b2d8b522b12589c3151ef12b7e0a89157021d09ce5ca816c81131c9c0828235063e0b145d7827300022c940448adf1e06342256fc235058a2ebc60d801492532b7c3d785731251218e7298e4d10c52c461a391dc95ef16045e588b101de23b462890bc95eb193423183f6944f0ae415b8a26946328c415a8a52806b00d486f810a95e71bd42ea4aef8ad246248bd422d805608b2573c331060e13bc2b483550ece1db48c1926c95cb1a6457d4429868a0c6c2c3842895c713242628d6695c3371c1458d7e95bb079404848c79fae1a4422a88c695af359c6b684c51ad108b611685e321a92b4e02990049543408c3d840278926009c5504acd8b420e6a561c5690a2a163c228919711352b0634a8af2957f47b45c58e33077a336255cc5a10a4a219239cc5790e712ad62b4919713b92abe18d8d1a955b19643644aab8196032400a8f0322592aa6327803183b200c40e94aa78c36084c80a4aa181b642a254ec5e520252a6e2b983fb0a892a562d281768e7314a439c441f883e104c24d8562950f0034004813294f30cc42c890f0847b0d1c179823d0931297e2cb928c91a30b1c46841f1800207c22d7c5910b5d29760a08b36892b00a424a4a39875e2a822f0c3b514710a8617582a080e7178403947d98af21f620cec51d03390ff62d483fc93a70c5c6754629869e18a21e3c00d078d0b0e19f82c2934715e460645e78bc64af22e2c5e70b89022e20e808a923f0f4c80848db80022f6a41dc67110750a3e1a3828e82ab04fc0aa48d982862fea469cb53186923461a38b1285eb0bd463548cf8bca3afa12bc00104ad22662d38898919b169c462c31b068a10a244fc23d0db510a62148f2091330e243e14897868a478a44ac481097108165b885b0840708146a082031b95221e3cf911890df081457d4867869e0bfa431c91f1f2921862ba8d1884d709ac16b485f86923a522b8c2c50ae121462d1886490970ad41838b2f0f5920e62b786e50a124a72415cea12521208e2b48c0e900b39741aa48019f2a3db48e741a38a26068a3ecc5a10a3a17023dac5690b611e1e1f781cf07d91e0618f920e8ef7162c5aa41ff9c9a213c0ff87ba82c31a640628160840b08241028d1c8ef3077446d4135826a3d8c7e9476b88ce2d9a3b0cf6902a23cca3a8c5790a5617023a7c4610b811ce623385c08e2b357c6ae8d9e8ddf169c85c46ed8b462b3a153c2e1054d1b865988f0e8d271d1c14242d9868e077c10e813f06460bfc11d823d05b21a0e05280ab002918ce227919a8c531a8c3e346098c2641c2303c45108aa26822b8c1a91dfd155622a8916896316b422a8a7914c9126610e9275042d12365508cc2885b17540d2860f07d910a60d987c2884716340d143fd890a048c27d43c78026004492043898e8e1d042ea4367812639ba199c799085a10c43e488f50f690bf661e800d1e9d0bde2c885650fae277216cc1df042e2fe40fb41378b4604da15fc30516722f9214cc8091cae3982142c5a70f7d0a0619087b0849f168c2be87c303661f120f9c6e705764a7207ac57101ea12620f8c1f103e60bfa119c3ad0ec636c4304409d810a02748904229a00207ee33d86690ba906ce30b8f24835f1ce443841a780ca0e520d2c6590c65037e06f82810466200408f41a38aca16c20cfc64f0d9106762d09088830f1d546da874e8117196c0458404830b0c545964145872e173c20241398b4e1cdc3df41358bfa17648454119895a3f1a088c4ad1df902de2b485910f3616c416c87d8813f15a42c88bb0812b00d47d4407b8ade221a03cc03306ed01de15a900880af186c10986b2804b0ff444b401780f201dc64a802518be005c02b807b190d015e00b802518be01dc64a81c5180218340128c5f00ae01e403b8c95002e00045ed87a1039e2c4405b801d075617a47fe8c7508462e745a081ed012a207c35781a51fce07e465086c501a902560008bdb0f461e7c07981851952090c469407b875e073c588407980ee325400b807b00ee32543d287a3012a01e465040958d1a067403b8c950f4a0bec3d182f10f4208641028aaf0d223224555407b838a300203cc60f0e5901de0128c5f002e00045ed85550f42156c2ee8077190e0eb403c8ca100f632b427b84c50ec62b9457082cd0d221a5c3148acc80f701e4650802518be01dc643801700f610a4600802518be01e46508077190e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x16b45c281d7014604fc0b4804300760184324810f01c607c2030c3230162028c2d68b8503ae010c01d8ba30b52018400b8bb705f52e8e2d48b2d174613e25dbc059019636fc59684ad16b719dc01247ef933626644cb897f15de25ca3eac74d0e8a1752012c5ad0c0e11c470d8cd91c060e94012404380c216b45c281d7014602c42c480430c9216a4771867d0cd621ac28046498a422cb2021c5a900c2005c2d68b8503ae028c02182fb165a0f9e77d8e8685f704fc29c84a901e3100c75c40618b5a05fc2d68b8503ae028c191813f02d203c4030800101c60bfc0ef910e84bb078c31d864681e316b407881d782c605fa078c0a30b5a05fc0588061221e0c8c7754061970a075c0818ee7209d010e2d680a3170a07ac12e867702fe016403080430012004408780f1095a2cb2078c5ad0c0e11c470d8cd91c060e94078425d80c200240088b8502fe075e087851f1659028e2d6817f0b5205a40518b8501f62f34191813f0fa9028e5c285ad02fe05a409f80a304ba07c2051cb850b5a05fc2d4816302d202c42c4813f0146075c00b82fb178a100c76742fb81462e3c32441d7971e05fc2d4852709fa13e439d855b176d028e5c280fb179a02c41918f190b5a05fc0b1816900b2018c2d6817f0b522c6c789839d170a02c4191813f03d6130c0518b6303ae19f4335863f0ba9028e2d6817f170a03ec2d48b1b179a010c789839d04e602c4203813f028e07ac17982fb0cee2dac06a864b0c7e2d6c24184f907ba0f9c07880a3022f334c2188ce08147028c678811719d903c66d58cd9022e380a051c0f100321f8c3f780a2968305fc2d4816d05da07da3eac0651e4a3e0c5b141d783ae096446d8b411802317c64a80230faa3d547884f13970a02c42c4813f0b5a005c29c8f1309f13ca60c681f69e4b2e140588589027e01945e284030cee19f433585d50716005c238855c9e333e0c0fb4bb7976e04fc33e8b5a8c93018c02c82d303ae192431e8d909e271564767cecf0abb15742154bb7970a02c45db4f0f82020c8c09f806507163e0c5b191ba9e173a54139402581aa009471a4f05864604fc7c181f718b3000462c419985da06640fb4db19b621dea5c0d1f10bc22e046f94e97976e0bfa54cc33b153130d60528e96948f11f461a9272946b291c15a8a34974715242428ba28c8f3bf401783f28c7718ec32385d484e70d341394c7d890613ea151c323027e048c093816502c6481c1518f83014a31f2048c47d241a040c2d48323027e3f6c1fe84f7024e05940b192071f063b1c05280910da6474277fc1450ac53bee0ef81690b520c8c773848521ce0ff433584f90c3a3bce33e85d49dcf077c5c2832315bd3b8e2ac84851dfa3b3c21546319b7e41241cb8ed50b9218c433b8471157e0092743cdbf221e3a1a76ec67d0cd621ac27d84fd09063b6638c8ec69d9f19dc2384ec7a1a21e2a05bc6e7016d3b0623e86f310d63afe1b892a89d77049c0b192071d633e0c8574ea18b0a11f409f806501a2023c2b187a3002e147c1c591bb20d93a5e05592069d2b077c0c74e939fba450c7464e7f8a0239fc27c4e91805e1dea747c10f002a02943bd4e87a11a043a740c4830db539fe2818e7d8e3a2caa73cc013090a45da739c00b021e1dea733c4051e81063e191818e80ef0c0403b4e659506144c5394e638476221a49cc05f213924de49b893915de25124d6c9ad08b626fa4bac9b5137226dc4ba8aef13092eee4e28bbb131539864bc8bbb12e139767c182fe977311345dc8bf6963b07dc2f29172930716449278985131225744c389830a262bb422d8b1c9cb30b3c75d4e4f86ae0b3c8974dcb9662132a6dfc0110012043a6dac13f03be2b7c07188868e37162c38d4db1827e2f145db81e1110d367e2308d9d86d614a41f74d9b8446281a073c0e7042d365e26587350e5e47f26c8c66b0ba910e621c929a8cf719ec05e8d6d228d1c6e6cb834f064e04fc3cf8c071b22259c37886fd117a2ccc5b7871b06c60904933877a9b230c9c4b386791a361bc46c84d978cf608a48008d9196661cd494d4d6d8e5e2cca635c48118d531162138f6f1e05306e0a082c5031a08d46da8bfd183631140f080fb002935a654e8438829b0c2c0a647d18b9a426a2e3c7d10b8d359e2b485b31d42230a6b0c59b1ead357e3d18f04990332041bd4d5d83c23c0a68ccf071943119c6504cffa12204ba674c0b3206d32f6164906105c6235a654c52f1cc532962bd8461194314bc5744b4987da18745a44c9f8bca2f6a64ec5bf1c112bd61b5852d15e904965e6831f046a0b1c8d38125078e2f1464ccb951edd32461b5853724e1061e5b181869917237c50a47eb861a1faa319d007114d16762ce8695018a3cbc76386329907164422683fb1e5e031434c9194990300342444c7f8cf62cca63dc1df21f61bfc34680bf0c65039e0738067026531c62268699247531b622a869124751ed622a826484a70ce422a80c504a51db642b88a511c60d543da876d10452f9e11a82c517cd31ae07e8f6898d30b3c78f4c578c3a315a616c3891859318e47191cc98bb06cc0d284f68be717cc1ba4c5b863647da62bc39b1d6601942134c538de61e3432090210ba921ae39d886a98a30794781480b84620adc4054c29967611f42d58427185213ea314c74b0c51313e3af87ac9897) (ReplayFast.packedGroup 6 0x13ec7878c968083018c1ce80a1004a345c191813f09c60f241eb83d5079e0104345891d016e16442d888a5115e39343ef809103be028c0a98f7107fe1d9471b8e0f1c8a338c14a85db003e195c6e640a3923a1a2c050897505ae1d944e282f712f102460eb8bf704e1010603180251a2e02fc05080ab00ca3084341816900c60f5c1e48091032e04040204091804a345c05f80a10156308403184e5071616a40328323027e09cc7c18b630122055c2a68b2523760212048c0251a2e02fc05080ab1842018c0328f0480c7018c2d68025064605fc0b18b2d0122028a055d27f0b6222944538e531cae02ac76d8f95133502ae4a0893b128a18144a3406380c616b40558538816f031c5958999132e02dc4b940c7933627244e381f312f902ae2c2847d002e009409f85ad02fe16a42b1808f0cb61012031c0c700c616b401280ab014716b492780a10d1624740518e3f02fe04a47b884fd1cfa265a063c063004a0c8c048c0c70b5a0244055c17f02c62cb2048c0ab017e16b4012924f014202440bf84fd18422e5408c40a181422442063c727249e16b40bf85a902c6308427c84fd0a921c740ab8101172a01ec9098e650142259463889a880c702fc2d680250a06147c92780c701560244031815102fe140c927891d0b2216c445787df0b52056c2808485172a075c19882710d32467a0ebc5911326265c4c88bb912bd056e48e85030e3a136c03d8b2b172a43043f74091822a30d40ad893b128a251c277894880c716b406380a50156009428f924f0a0605fc0b4816318422e5400a807b00b2018c38e8091010a19445b540c7804a147c92783230b5a031c0ab817f0a92151c0b1891d1cfe242a0ddcf7102a727144bc82f71369031e012851f018e0c8c09f85ad02fe054c0eb85a90416077c0dd8eeb0cca000473c8ade837716b40bf85a9123a00949278323037639fc2428ade8417031c28f8e868377266c4ca899912e626442c887ea8333289c51840c7804a147c9278503064616b4063815702fe15242a381631842140478581198e3a01ea063c0fb0202009428f924f0a060c8c09f85ad02fe075c2d48169172a01ec38e85010ab6120c0638f831d2d031e927807b0e3a040402c80630122247404291bb0b9218dc1be862307e21a34224919f24762a62048c23505610216927807b123a260c39183371fbe467a03dc91d16564a2c4af40258cfe16b4012817e80a319f46c840439d620052012c043170a02c42d48e5b004a014403d810301fa19ac75d827302da0bac17690af1d720e441c680850a420242042c6b31d560b5c91b80851afe34f46e38de71c7a082c141895c810b16b427184c11f0e3bca03dc051004a010c72d808500f6031c5c28dbf072e17442e4873b1db1031e03d925500860094028891d00c216a45c285ad09ca05b4194834d0c62467a03dc0b10086396c0128051010a2e146df83230716149c03d80e11d7613d4017803b1d8e031c77581ba818f3a643c281d4810b247403085ad0d1625d416b87ef0662028405180850a71028e16b868b1c7e379c7b88a31131102862898918810b140c27183d5233e1d9433b8fde80a300940218e5b0b522e14058832316362f3407d8ebb04e605b475582ed065242bc5e28391071a01445c781991b21014692a80610b5a247429c8d3d0f36467c6e38ae104162572012cb850162028c2af8b8500a2010c72d85a9004a028c89f9153010a005c0588589064604fc0309255123a0284070816518263bf417f81df16b5028e021802500a202145c280b10b120c8c28185211b7e0184824891d0142038475d811900763bac5ad40a18b5216b40b683290f361c747718500810b2e1405885270abe2e1472d85a90a4e44fc8a980b1064604fc03d80e11d76059412e407b970a36fc29383e680a3010c2d48b8501620c8c5e680fb1d7605b41768f28804b010c72d81590162101c0a381eb01460b5c3f7807b246e009467c8de71a7a388404280a109fe28d402887ed0fea031c2289292804b005c2d48b8501620c8c2d682fb0a72003c0088009024e12b4623827305da07dc33b85ad03d6035401284710c0e01740e68d351b8a38d41348e3280f72e14058807b05b6157e08180fd1d762cb216dc07b0086396c05187ef170a03bc058832300c224744ba85910abe038475d8efd005e0fbc224846324762eec73082db1fbd157e2d48e7f174613f4241848518f2191a03dc0431cb6028c3f78b8501de140c28f8061123a25d4198919f107e1a3445787df0d3201ec0b28eb704e3256c819896a80f716a40b68e7f069a11d44ad807b12d9028e2d68043170a02c41918b1b179a03ec75d8b4100c2247458d80a3242631b433b89168147010c5c2826704e202c42d480fb179a3aec0b683291cb61e6c8cf871d0cee3f7c3b291fb0c4a25fc463898680c315a42b289b6808719fc2d6817f0b5a028c02180610c9201945db85a90b5a2e140eb80b10b12157c39d8fdb1dc613ea5dbc5ad0146010c030864902d22e142908e931d0d192603281d70716149c2afc3e7012302443358ec087cf16a476e4061808616b4051817f00ca16b45c281d70b52018400b82fb07ce0e5c30e916a80c301841f38f1b22d619f47d343e787ce2e12030c169170a02c42c48323027e147c1e783c91d0e10ac0ef8ee70abe3b42021c5ad02fe)) (q (ReplayFast.packedGroup 6 0xc5c36b917d016a3bac28881bd1df22f624b0c79f0b1625824bcc69b113125d64528e4d1cf525ce3e1809b0f8925960328fdd1f6a184c4b2808100020752020c0410cee0352020c3430b5201043e1436f80fe0dbc1f84965862e01947da8f830ba22e4a4b0caa103f5257e6e28e1b1afa232c71c49419c0638cc8eb8e1a91330d1444c48f181aa0d1432c894089c323c430b84e0928f01f4341494181aa44ac10f493b83be02bc0ef867d03562ccc8738042918f0d040ef831704823a145ec84092245219e56381ab008520fe3d08aa2902711f459e47f58716184427e47ef8b4e302a3f6c48307b91d9623e87ed0eca02023f6c033005e12e23b2c05b00be2b123a0c4830e811d5e83e84f887ff05bc1ff877a8e831d1444f46d3862e2e9a138c47d0c9a16a413886d28ddf004c006910f188d1b8e23e86c90dde186437141e183c2101239dc65709f51ca62af86f38cee11aa369c6650da51bbe55686d3a27a1bcc3c546c7a27e175232ec3ed07ea00cc9404657a1fa13da324c5c91b4d191e369917d0f2118c60a18ed08c5306345cc8e6e8c470164874460585aa46a22afc6c9155a1aca2add03515a9149e29382d51d362fcc3298c2b0bea21aa288c5f103ed13fe6af805089eb156c88282fe898315a42b38ab288af0f141dc8cc4832f1bcc0cb443d87f6031421e43ff9b7e3af21f3cabf19b2380c32a861317690f3e062825c8723116c234438987da00cc1fa43298b4e2b3a17dd247125d0b6e195832d12b90a8e4828bf1120102a64ce80d101061444054429581fe3da2144c70f1d7d0a1623e84f700d23f6a0cbc5210e6e1e2c326819684e30e2c37142698a82068a12cc61309f9082e2c886c7206508068c28513156d07ce78d88e71ed5075e2d38628832f148423e85a70e6e1bbc1428e6b09ed04667b88062816f02dc4dc406380c626d2068c5ad04d102de499897d21b62722054c9b9136611a44b2408392c2269c23489a08047008c9134043808602a400a407385122442012c7a103be219a011c5ad02fe01cc2d6817f0b5a009401180d116361c9c04180b681a311f42c28103032d008e2d6817f004601ce08c8024804716b40bf802501a201cc041802283333fb448540838b4e1e848a380bd09b60552011c20b0b5a0094011842701a201cc29c8201182a1dec04181d703322cea0ebc02503e6162c2d6846f06a21e8409f81d709be36c45a588c107e108062d680250046082c068846f1e62451c05e820118420b5c0b2868b1bde378c7b889ac84031d1c2d38f0b2029026e3a087a104e209040f183888107080474340738b5a11bc10580a10545008e01285ad004604640bf40238b5a05fc012802309ce451a011c2db024e04a461a8123004a0d4414a80a10f420c8c09f814703d60bec0808bc51f06020c12c82ff18b2098467c8de71b6638fc011809b1e8a01ca17dc2d702ca379a176c60725690b6e14a80a1004a16b45c2846f228e139c151c0c71c610a562d6820b02fd09c62e485cd0b9609047a1426988e62674718425d8b26204a105cb69004908061a883231b6907ce191813f06a2077c5b1819918fe2cea0ebc65d222106663a0874703f505960b28199146d065e2d387a1027e034405e914724120a8c73c9191084d05960cc8a430576289208cc3510cca19c444c40d1a28e01063a0874700a1009648e80250082242c33a80a30ace243a051cc6d122d010648e85ad02fe0464051801700820094191813f0b52065c23e858502061484906856301a2302438e80fd22d613dc09381651f060e5c17f85d10481065e48d819701460c1c92a809e83770ad44834197823216440128d171322028c4c784570b66229c72b899912e60c343d74119923a028c01280411d9248bc2d68119037611ac0cb41bb823200940dd41979a2e49540cb89b7135e26941ae84571bf906ee68b85031236065e41f815b80f6229a08cc04101460094764922f0b5a264c4c7899106ba115c08c4145858e1ca208cc46b1c0503462c88d1701a249b447d8855018e16ca068c591132225fc19b875716d9028e051891c818f113448740a392160cc448d80410a4e028c18380c710b2395c41186dd0ca61e2a063c35505663a62051c90b0662164448d80251a2e1c743dc808591ea01ee72b914c8083021402085ad004a028c91b8d1700f502162d6817f010a147c02080251a2e16b472d80b70fde031c4be89c9138e2634373884a818f2464483891b15de242205bc58518422ecc3938c35148e1a0a042c041004a0212055c54921b102162d68d17010a028e72d817e8123266c4e489c70c0a26e2042c0a100f724742c885b1115e1f7c48c91fb12fe2b9c4c54063938a1bac4bc404180c60194012813f0b5a010423e858502fe16a403d80170ac6023c0a2407b8b5201940b181030b0a147c7508fdb019209cc75c8c2124063e9461140418b5a028402085390122009468b80bf014202ac2d680410a72058c2d4806300ca0c8c610922f0d06382467c807b00163c2c068407b9a2e02fc05080ab0b5a14e40b1801700ca2e547c1846b1fba01ec5928e3115c20802020c0a100820214048c68b123a06ec71f4085804a345c05f80a10156058c2d48c21010a3c2c827408580c601940128d17017e02840558c210d0601040b18169190e16a41918b951f0601ec592871d010a) (q (ReplayFast.packedGroup 6 0x3e607c8a1701f2242c01181bc81f3008c07c8271050b27f405b8a2084e3008c10fc90b0403088448140f99216008c07c8a17037b08844a940f9920a008c07c81bd1215072e4fe893d139d06f62b38c71044228320cdca1d1fae288a07ccc2f244d03761128a64812f1e5c09d83fb0b1e159c1008b6d114a229c42088091cae15b4653889b1162025c06e80f90dbe1ff423d415386762b9205bc58f1acd02be5c787050ba9020e0418b54806f066c01d80370ef5020e0168e908083008c18b9061010619dc01185ad06ae16b40118041062e0d040418c5503be219c05781791e1202c410f81f103ed02be2d6802300820c5c1a08083050a219c414867d03be02bc62a84f50cfe16a405b8b9521ce231c38985011e363a4a041c023062e418401185ad06ae06f402080830652008c18b834106b2054c05f82710cea072a138c02300820c5c1a0835901060ca40de815310521fdc2d68c5503be13d42d4816f019219d433291bb080a1e8c48e82ff0ac609c44bf898282a70d0418b8f93158e1a344c4867502a506f602082850045020e011831720c2008c2d68357004601040de8829017e16b462a8285062e0d040ef80831e12087c01288870395020e01183170082077c1a084f5096216b423783590b5205bc19b8c7505fe25fc28084fb1d26140c28f8082866f0c5c1a083590f8625fc01241bd804601042d68c5506ae2b1c7c9861b050a0c5c1a0835903be13d40de8eeb0cb21aa43d085a70f8600940aa897e850b0c5c83c4271a532028448c807323f63dc44c58bcb1245072e68b891b123a24dc19e80c704b9054e68b891d0b22031c2d98b9b114e262c803892281a304a43a58c2881074a6404183370b2216c445288a71c9a20247fb8971130a403449140b78142018448c858f0b62229c72b80d108aa05bc03085b1114e20240398921200e25ea020c04102a5026e4b780c51291010601180410b5a0d5a020c0410b5202dc23e82850a3e026c09484fb0e8a1d348dd409b80460a1405b80410a3e09c42d4816f25320c5c1a1867508fa072c0b684730cee0e3448e809b018e16442d9886f114e395c21f4285804602dc0b79299008219d42d68285246e1b4c798891d0b2216c445288a71c9a395c5fb843e8da716b40118041016e0a1491b816f253219d4239891d0b22026c2d8919f114e395c34c843e850b0c5c1a183590b5211f444b85210dc61ca4369877f05091b8e29086350de61b8a369c729072e1dfc27b4527923247ec484443f92d625b48ea895a83971bbc0b1904f03950cde4e389b912fa24cc405898c816f008c2d68357016d026e19b809a816f02dc0a9c5270546247205bc527004601040b7810d00e61b4c0508675016e1a2c21f81528da7008c18b834320c902960c68b010da6074c02e9241014a18a2369c02f17fa30e22e2c0c512d5149e020802308e7169c790867112f10df6019837c872301cc6a941e18ace0e42068c9771136270204dc33b12b9010601183170b5a4184020904f221e034c0a085a9068605bc1ab88f325321b4c04d810901aa03440e5851f03c1072e0a08b2d22d601940e58469a2fa39720f0c023062e0d6415990610b5a48dc303847112ca020c71a853b240a3f7c35c88a90e3a1dca068c5ad01a1020e4c389c323f626fa021c10d00e611a2020c5ad008605e42d680230086026c06a831706ae020c02090610b520d0c0b681e108fa147c239838d9d5648fa0f0c5ad021a034603984690cfe11bc2588d5281370d5c18b90610b4e0d143e187c502f23154377809a808716b401183570106010418b906102de078406a85270cfe2e1406880fd1e36147c081836b00860e3403e83f30b8a241427e80670405149e06a84b11269034603080d083c3169c1a281e088e7080c48244698d16246421fcf711ab10346050927f123a24642d891fb12022294431895c81070104011831720c2225c16a852706b20d0c335892b096211a2020c0230b5a181c2388d3500820d0c8b1404181a248dc04185ad0046181c2388e311a6a458c69a85a902da01042728e35087e386a1abc3170f6d0346011831705aa0d641a185ad0c0e11c4054d1631a69020e4ce8023062e23c48e2893506860d640118931010623c48e281cf0152122c2d68473133a07246d58357246e07ac2d4816d00b6020401980d109ca2502054c5ad249e14e40544083933a008c18b808306b20d141a1893e81072674011835701061d1c49fc0d5126b11a42b389ab12c62b0449f47478b4e07863e187c50e8e4052041c02306ae0b3c2d68c55126248dc4ce8473062e41842d4816f02da4a64091893508fa25cc04181e1132a250a0f0c31720c21e7c2c185630f62196c0f08e4e928716b42398023062e263c7728942932b224c4c7c99d0b5a11cc66c80d11c0613945da4943963a45d42f78abe926b14e4086898e926326740118317112e0b541ac834308d224ae927915d1a2d11a64958999132a11a464189aa9257250c49a8469129124864908931156a24aa4bdd28f12f526664b489350b6e25ba4cac9c3129216744d849918b3a24024c7c0731aa126263fb81df037a06ac775868321ce46ea4c1c0ab0a02147c74948c79df22f648c58db890cf0c5c0ef80af0cfa0d047c98ac710ce186c87386590ba9087e4e982cf062e41841a0917d043e231a4bfc2cf03be) (ReplayFast.packedGroup 6 0x1e7c0ef834d110e2a840fd8499019220a4202856301d609cc1208c39116a096c17a8d030c6e2a5429184db0c0619ec28c845906ba35f471c8287147919ee2278de28c6f16fc23687f507160fca301ce030d761af4706860f1c15171e6eb8cef0816378a2b8c0b5064a093c068c905044a242a05ac91501a202d4343409991fe026448140b5921e245c28880b50b3a241205ac0b50a2305cc48040b5923602d480f844d82ea23fa05ac91d02ea274c00281df062e3c8c09b80250d4a1a9c36b85d50a2202d48da40d19236245448580d1089914e637382bb01f10346068890e837704fc191802481a3245c1128539037615c406889048ae30c1c8e688ed0fba2404481893d06cf05c447f40d18a720c1c8e688ed0fba238c43d85730f4224040a0817110da23fc0a5807318f603442ca891283770894480810b1206241418391cd11de1f7c0ef8171060e242447f900903760d9c5ea4539860e473447787df044a1e841138b2f1206241429c8909035e301448c82bb120d14e647787df11c6394c590816b1226479448c451f8e6e2fa2260c1711201113648e89171236242c4878307239a238c7268fd6830719b433a858b0cc20c9c09f87a106961134260818289ef1fa45d48bce889b198406085c9089913d69338f9d025d11ae1648cea889b1a7c3704275861a3aba0f7c0bd228e185c33d901483d32f140ab41838dc21a7c46c91f723fa357c6c68e7303d105261878315255609dc0c180ef0292203441b81ee84db0d24191814103be11320f1c31d02820d241638235234e3eac13a81e317a209b439e846a89df206c47d8f2a898319843368dca892b0d440738426858744ac356861b058511ee36b802488f3008c489447385e60b9413b446b9aba2c2a22dc235058a2ebc78188d688ab0b340d48aa915561bfc628902c889b357c33891bb15fe30ca21fc631021d0cde56c87211595075e18383310b2213bc573876d10b2393472b8c4f24d9025e3488be28047243c0638023012e10fc085c227122d008e0118329021610fc04b858f066e359c45388af10121f7c49e88ff123a0c0c4aa891b12120ae415a8919180e241a085c10b0ace008c0eb8129087e025c2c78337115e1f7c48e8303243e255438e82b323bd10fe485810b008205bc2c78337114e2024481893d11fd10de18183011299108e0c981da84bb089c4f2410b920216b40bf843704ba16b4211810b0b2610fc04b403b8076075221bc023065209721c6c4831411097612e810b123a09742b385930b66229472691af122d09762ab80230b5a0d0421b891d00461134063833d0cc2159c57d825d0d1a02fc10d838d03520284293444d8082164c48180c7087f359c48d44379e1a4192216c6a11e59108e04d8178881b225c0bf43cf868e3de21c6c1ad18b5036e35080da837306e410d4285835242b437f42498b1622f406041538626318a05bc3110f2e24f404c8807101a323c42788370491026e2c588cc8047243c0638022812f010448140238136008c02082848047026c04b8023112e01040a989c9016e256204bc023012e05bc2c78337114a394c7978900812f010404d84c3012e255c4e289bd125d025e48d809711fd081e033812c83971d5c27b40db8c6e1b2204dc44d01b6008c2b381cb02de026c0a989048137034c2d6809b1a6a11bc3618d411446081c12e89488397010406d8567123a16442d988a71012072c0a9c56702a50d867268bf6823b163c19b40db889a008c46688970b4e23142d6811d0a72162c2358e3102f229bc06d411d823a008c466858b1b4904761ce80da8217116c48b40db889a008c2d388c5112e02840118f311752169c466858b1e4223142d680db0d8611ba06dc1590b4e0d143e184c31b8a38c427384e30dde109c6be8e1b209e1834085811d01b6354a1afc31d18350d5e2b38c7086871e5c54d43378ace2db204ec019013909b61368c588667365c38d43218a0a108a14cc58f0f6909c619f8b128417010448941fd879a2d9a0dec1df0dfd066e1a38570832f177c24a415d8b360cca0adc313053103e6182880481bf196421640dd8a0a10da061c569060e0812011c90f089a008a026c04d027103061908f66809b307434d81968047008c0618271009a13045108a230b22056c2d9404d84e2030c011833701ba01341978593142e159c2d988a5115e394c72687df02ba04546038a0f060201dc9118a11056641040d8920b0335013606f879901ba09c419b832f0b2604f40618a17143e159c10585b3243248ec90f8a0f114a229c301871f0e1a394c43b8a1902ba01341fd80c108f21f2206fc0c30046288a06ec0f9208903062b380c10d2e10341b0835f0b8d030e01180f904e203742b380c313e103761a189f118e227ea061cbf114d1008e13883370046030c2c984c10b66229c72b8a1714420c1c8e640c380460cdc13884c306ae345c533832f0b2616cc4528e5302ba22bc3ef88a71cae4864061813d0f2e0c1c3d68b2f03fa214c366824701bd008e0118a17004609c406e86750379037613880dd00470cdc2c985670b6622bc3ef88a7101209c41ab80230cea3cc44fe81cb14220c0c03b816b141e301c50f402386ae09c450e8227004627f21abc3370ace09c41a1c0c524310cde07c89e704e203e4110802313c909c650980f9149627b42b38339079d)))) (q (q (ReplayFast.packedGroup 6 0x5d4288890302b2241419e859f123223fc484893d0e46201c7298e4d031e3e520acc90305be0c6c83040b58a2205d405a809911fe246c2b688071ca63cbc48240b5915a247203dc915002602d40ac807b121505ae1a381a9059a1cf4880407b921e05ac002835d07ce15cc1b0890900f60ad41928177069a199441d8906864b0acc32781710ce23e8c0c680a50cca0c94579407b860e402403d885886c31154480435d84b60d741f383070ae62424422914c86bb096c0ef834707ce15cc5eb88e3229908262778b2082d70f9c12d816b12320c1c1044159921e056448540df81be295a07ac6eb01e9056648a8013016a24141ae8159120219d448d830702e224a41b088e286bb0e3c0acc35d02b22474480823d8ce210ba0acc90506ba056448e85a3035e458c484823d1a32243211ec3fb089608f21c7cbf112090d761c7867508120f9c0b5c30706622464480817111fe14e4483831d031a401c47a88591f7a05ac5f2891312120acc72d82351f160d72204c905123615cc18389270f5d0e3e1f383070ae60e3c48c890902d6400c42c43e78cea246a1c7c91d237a21c21aec18d1cde18a44738bfc85272cc443840b5922a004c114890f1216240c1ae80b506061bb448e891b066215cc327914d052623bc2cd87df0f721eec1aa871d0d1a0acc588879312121494395891286bb240c2be80b506ba02641c788ff121a15d449e880d10f20fec225840e871f14bc2338a9486bb05ec0b8920b0cda00dc192c6a10c6a06b4216876b03aa0b668cc90b0816b240c05a86ed123a246416c82df91fe26f448d42d986060824260429391ea395c461891a816b240c05a825b0526246404c833102ee23fc43082b305720aec48489070352217a149c1711202096c18189190413082442b903302d6241c5f389088413394c72688e110021c8c0d48908816b240c489825b041202d2147c6f923f902d61988919016a23fa104c1711202244c12d866112321c845a38ab1017e10b4104890684b71bb448e40bb81760e4a11ec43d08861cdc489423b97062812114c90b04022412104c57d018107d65058221143d063e10487bc816b24f46ca8fbc8027245405a8013122e243c0c781f502e6264448241f58f9e17b418d857d0f3e0d040ef89d3000a221c550817309323c248da418f922e063c0fa8a030446285a0fac18f115a1f3c2f686850cb205d405c81f51446088c50641f581321a4467d418f921e0c6c3e785ed0d0a1e7c2be865b02ea02e4227809919ee16ec1a085d3000a0d64793856301d646d2009c0130317245c48580f7844e240a06fcbf11425004e48b8013121d03666ff8e2b0776335a05dc1a704b5004e05a823b0ae2004c06c852f0afa400419286690c76113c8648c150f6217b406f80bb01a1037e06f8e330d7238d205dc5bb03be15f480083250cd218ec297839d045217e48648c1502e205ec3ad813f03d61e7c0c781ad01ee0fcc03e8e8f1e12062c73c821b0262244c0d983e70f26072438a85e30176207c76f86af117218bc69f879d1b9103de0d681df031e18641c7821b1e123a3a06cc3250026432460a835c8027004c06840839216246448e8b47120d004e041813f064a15f433487b10f3e004c60a82df116a47dc3bd844f03ea022c25085bb0b420e740ef83250f3e18fc0d681d3243a0b5c147829312be062c82b40138106077c2be82d901ee16e42df8523027e0c9433487b10bda113c70180d902a207dc7378ee10e2e004c73340d9827e051c19287b10bda07ac3cf877b1aa607d404580291b563d042b187170912090c06c87d30bcd03de04182d903be04fc192857d0cd21ec43cf80f702a207dc7378ec5002603940c584050ac60b5c0b285bb0b8d03de2be817103be04fc19286690f6203dc2e085510b4208f48fc89610d520d1c16b81651bc61aec6f6423d8ef6077c09f86690bda0c943cf870b079e1be411e813101be102417580ed128d03de192857d0ef6022c09f87b10bda16ec7a0871704860c942be877b01161ec409f85bb1e8207ec3cf856303ea0e740b881470cd207ac31f81ad03aa01f41e98f850d06086c06c8e7901d206cc489871507ce00ac2f180bb104a3b7c3fc88b901ee355c6aa926f1ab50f9e64e8e11099235ca16cc1df064a15f433487b10bda22d48fb86f70a520b6411e85c101be154425c815103ee43ec0e481650b8d0b6629483250afa1ec437b866923ee22d40b8813f0bda1e7c2dd83e7094a158c0d68405001e023c16c821b05ae059475e81b30c3231746f38df115c6244a1f3c3250cd247dc3bd84b909021a0c1c7807d0c7e0fca041c1df064a24b4041835d88da243422c8e0306ba2442041c3250afa077c49680830f61062e0ef83471cc5020e09f85ed0f3e11b404185b916e1020e48684590316020c1f342878d2a1a44511423b816a08ec14380d0891b497c552848c850f05dc0a0857d200208a419290c902f619a43d885ed0f3e077c1a68887069a077c2d28141093203240b184050ac603ac12084890e7a06dc29284fd0c323a3212dc6191fba086a11dc23b016908f61fb861307dd08ee12d80d102ee0d242d283250afa001433487b10bda1e7c0ef886d110e357c38b823d047607ec0648b95036e101410c849d0942183c30c8a9508da01fc1f9425b81a205dc2d283250afa001433487b10bda) (ReplayFast.packedGroup 6 0x1304261834d028216b42998a6b0182321c0b380e701223c9c05e914709321a9c5af824909de11bc2c4809d0da909262d6839d08a24ad204ec407190e34f40a384ef0492105c66e809d19f1084658b845a8123090c06284c10986171c63485ad0a6629ac060834d01ce084429c80910982130c2d6853314d613ba048c4c314d616b429987531c82112429d88a5114e393472b891701223f5c19b42498b1208ac61e815701d239b2108c141069a0c7c7938c8714ba162c4b382490aea14e410845c78486031463492268897130c2d685ce853b130c2d6853314d6171a0dbc4c30896362c11391f4836b18fc32585d4830f0d340a08187017903061a684c3084e14e40b68547063e05042d6853314d635fc71084cf1c821d4c688823523fe086c79381b7053a06d40608bc5178d14e683585390435173e50a85370b8f35fc71084cf1c81167e68b8a8518da29522bac1411da5084620a84ee830f451c10886a7030d11362d6846f089915ce45d8908892b0bcc11a849481330264487457183263e845fe4271862a48841388a868acf06b431f81d881cf0bcc073443988fa05042c0883f080210e2260c5450981083606580c9069a05040ed820d03b115161218c69018908361068193244114e610b8e851d06186475644ef9a7a38842198e30893301a424c44d383ca42ba260c243018a16b4489802302f206021acc9d913bd068e23e8f8882f30d346108bcd172a3dbc62340c58982031404284d316ca16b40bc8359062a43340d18321114a394c72684ef13d622ec4fd45198aaa16ca269c4c116a2146221ec4d30879068e0d189f28a33031426180850a3224042778e53114a246c2b492911231146609885ad116a14cc5358f4b1afd10f628c84490b1a130c94885b1150210f44ef45198b1a464c2d98569150113de190858d098629ac2d8856914e113be590890886b30b4418a8bbd05d60d6220dc56706590b0e53682271409068e51e8c6714e5057e6cd8a74818b244c27b84c1120a02140af8085120a068c0118673067216b444b85a71e4225e427780a100c203120afc15f03472fc448e40c5818a48ca0afc0230b5a05e4161858918aa169c44b83450f42057c23e8ef10e4e041420d807b1d69057e01185a70852225c0af856906720314050923282bf010419c8593018a057c72988a503462bac1118a968347068c54044f7810a2402277c5810e1e0dc4753810502f1072e75581ca89a715a42b589e0815f2e3c39b8c1d02721a6c05785d50c821e2a100c20115150b0e09f87a105861fba260c0850aad12962e88ff884831b641204085810a241a250c1d3006246ca24ccc571b262cea23ac8a7064111663218ba4889f15642274457832a48e2042c08502de0c542d68e58889f160464884be85870b0c32f8270889b02e467b85b30132229c4eb8a031f1e299a042c0851215112e2868a5282bb0574268432d8a1a0cb2223c1631a11110e3908918887b140c645443986e60dc4616441188a249ea100c50d13b502164828907010a080433a840f844a245a1afc59112390cb6390879a857316b445a853314d638c2042c085252e080402089130b1a0cb448c891b0ad2010425381d70186247415c835f12110216042840986a603421fdc707020a2cd2042c085122e246c48281e38cea08020a2c5ad1a2502160428905120e05144538e5710461b740f14145828a244c19089110e0e078e0f18200810b245c4848907010a241427b8200810b241448e82010ad2082c04288ba87cf1d243a1921086870d0c1c7c38f08ae03621c7c3b3077e0f04664435d99ae48d41d68ccc86874a1c66a4325807a0de2189c6170ba9042600481088623044c30f821a854f0b8c153416b82d6175216fc40300290a8e1a78679050a346c17182a30cce1752151c6f11e390a162e786a70871096e17f820f056108be1a38284806f17c401b41138cc2132c5678547022507760d284fc831f165c39084d31d3e461a0acc72b1485053e1898311139902de1988adb1f7902d62ca91e080f71f143e1904d0c2e44ac3aa84db2411004e009891500f602d40b980b7120219d43768175123a246c0a4d01f11fd02de48781730cea02dc8b681491202246c2b9859f027a1e64482916312123e541fd84f30d32206440e85450e3a1cac3ed84751226111c2d08525236105264cf891c816f05cc15185110cea246c48c891d016e0b3c95240b78ae6241448386e71e5e205472b9132816b01ec48a80130292243c48180b502ea056405b87ff11fe144449e8811101a21e404c859f11de15d409d891b120e053c89983fb0686244436e841108ea15e429591ac82b302d43ff8175063645743e7916719d619b436e86f10f0a0acc57f86c90892063c0ac89d71456298c8af8a3a82b302640ac418f939a27fc502915f1401056647f8575127a203443c91c28293243c481807b122a05d404c814902e624042268575127a201c40688111ca6393443c8f951f36045419e859f027a1e6448c83fb0a8a103c23a844b086a24343de871d0e42244c2d0852309f5052603d8915002602de12d80b5921e05640ba80b50a22063c482833d0f320264481813d03ba246c47f8573062615b464780b7100e1b7448382d5109e08bc0a4418f8f9e1bc48fe86350cc219b40bd82d5204e3dd430f819f0b7e18120acc90f016a)) (q (ReplayFast.packedGroup 6 0x22412180c50062244c2c684550fd2031c0a28d170b66229472682390ae600d65348d67150900c603084b101120b4c12180c5069a05042c781010062077c18e8f1f031a39bc6858b63206e194c0e981ad03f6345c2d988a71cae032459a80a50069032636e83d10f5202f42cf8a7c8063040403080230b1e16b4258808905a6090c062834d02b2342c01881b902ae31a40ca80c9248206020cac34d042e1bfc21381bf045609e20abc08905a6040403084b10b1e056401881b9048603141a68d0b0b5a055c06492410a8a06020abc089048603141a6810102b2342c16980610962008c2c7803103720204329821d0dfe36843c6403180c2022412180c50dba1c1438086f51a2e16cc4528e4d0062055c0c9cb33017900c616986ff0352066c555877700610566030858f096202241698243018a079c0ac8b99032a1a120acc243018a079c03080890dba1c1438086f511a2345c75685b3114a3934142815780c2008c48981930471040612180c50112018401184b10b5a11bc169820d02b208b4838810102ae194c78a8b7b122608446fe8cd5046f384c0b3c3a51219055e0808243018a02241698159045a076410980bc8203018412180c502820d340448023096216b4237810105a60564116820d20e2059c329815682cf008c2d681db02ce44a438e825f07e20922116c243018a05041a6808900c2008c25885ad08de040410e82170dfe06ac2fb822d084e2d4c1388a87244a0602116c243018a008c90a868d0b5a11bc1698da102ce194c116416783b61e448948b6082b3090c0628c6902cd0406169820d0e0a1c0437a89130baa1e940ac81db0ca61e0c080420d835a18f40ec4145848603143ff81448327008c489858d1a2e16cc4538e57250a246a0bcce311afa131c70d416783be062a085c10b1205055e29889130203084471840cb87563872030c08900c22d3412180c5069a05042d6864f05a6040400b812502f22f3429881570102032c0b381ab03a606540ac879482af2f34169834d02822c640ed81d9035a06ac0ab81598dea09bc0ac410184860314030808905a62d342d6810100fa01fc09281791226055c36e81930a0a24420c9c58d123615a43eb87a882af0f1c64c924082030b4c327834d028240fc58c856703b606ac000819313020c7c1068f6f1712490437a8b6e81f72a3448640618112018412180c5069a2e3405e8b330bca1c145b485ab0b5a0b4c63481950f961e540c0810101f614c41398b9f234504960448243018a0d342d68b230301018604485ad048603141a6806102ae08d41a68141063e049479388d082af0b1c132409d8f0609e2030c08905a6090c06285ad18d201840ef8b451cdd01860448b4d048603142d685c702f2018404e86530c7a14c43c787d10eb1027612180c50b8e2f3403083c7172a3dbc92081ab011205e42d687951ea214c2030c089169a090c0628c690b8e05e4489827b0b1a162418f834d02821c1437a80610ca618f43bb8783002e17545b78401046e09842ba8157014e06ac04e406181122d3412180c50b8e2f3418f834d0282018406480cb17123c9c7b2427b8b5a294428282c280c3022437a8243018a05e403087930eb2300c7964061848603140bc850301122d346348061122616342d888a51c9a242c085823884cb397c0c0425f88a22e02124ca5b14b203745304239940222ec506422d922e24744888909121a159422e8b9a842314142858a588373064c613415984be2dba048cf9102b22a0a044c4c1048603142e38091063e050426185ad0111024604881b90b8e05bc12180c50fd213042c6822d116a345c06382110b650416216831f020a085c10e869d1eea1c3c586422d898629ac484891d111224620dcc5c7063e090c06284c1098605042d681b9011302242998a6b190e0f3c0f2845a8373171c0488673048603140b787e90982130c3a9822d047206d40dc422d8fd213dc108c8a51c9a242c48e85af123106e605d844b02c610b490841b7870224320dac46301b648420c3cd79099e384a0b3c6a10371041617984571d5902763038e4104922b84548826515a1024626084c3048603142d68c690122032404e84b108de0ae40c08163063e116c6be81870ea638e42678e1b0c9241c204ec243018a31a404884c1098616b404e9081030d027612180c518d2024406580c90982130c2d6809d0302116c5e68753172a34242998a6b053a390483586091b262b8471d8e3d0d72290204ec1630123090c06284c1098605042d685c7063e084404885850e4e041404e87a10b5602f48a38427092a009435286a716be234c3aa86d50df6113a04ec5c701221c9c12180c504221304261834d0b5a1d4c04e8d090a72112c06080a7096211bc71c8d7d099e386a060c1ab00fa01b204ec0910982130c12180c50b8e08443a98239020a1c9c18f834d01ce027446981df1d6e063410b83d104f5027612180c502820d342e3831f0982130c10880e71e4e02443a9823918d22c6c04e84c30b5a14e40db82ed18d60dac0da8c3d07e5027612180910916130426185ad0a6e0e741b580c1018a0d342e3821101ce1d4c11c85390139030646d822d1885027612180c502820d3418f8f270982130c2d68537036a0dac0b387270b0a02741f88c3d01d2022c2b1409d8b5a2d3c3934091848603142e38211063e) (q (ReplayFast.packedGroup 6 0x1064828041022601dc0548085020a0cec94c88ff0d322fdc185811d15f623d42aa8e570f5e052e339891a820b044c03b80a9020a021209dc9e1201a29c208ec33b0046243c48980c322ba246c4de8153120639348b68572820b23fc1859299048601cc488814b21b60414403891b122639340118aed01f319cc48b4041822601dc05480851216010408e88fe808302a404280770226010410f867f1235010607c8040823b1a6453c40f9861a15a419d8591121e23fc4858153027609140ff82bf049603e2020c0411216078c48d41138226047410f867700ee242c1ab890e828f03c49284145968e246208ec40f1215044e0b780a8820b05148064103806e278a07ec59303f5030e48c841b121d02a6480890517e201de01b891c808300dc48e891703c2243a01bc031120e02a401b810500822da44898113185e1fa460b891b0422163403b89108083010408581128083041401b8c2f02260104105858d028e03f43f48c17123601de16d8909056a01dc061885b24a22154078811d121d03f608181470416163402081050226245c3f5890f044a03f448241478416040c108891082070414617891a81fb0d442d58b850376040c07e8b9504e631140734145901211d204dc0e5021d00de0548105185e060448d8105028a282c01b8a1f05321fa453d4037806e026a0a2c91b0ad220ac37389130226212c7988908822700dc4854105806e155a054c037244d026e1108a52806f00c4483809b0b56090c01b85ad022610a461788c5096211bc0868390813702a40a28da50136244c199831912022464082846b121105166d28319006e16b40a28147008209a40bf90cd08de04c40c1cf4b1af905fe0c08146828b02a401b8345028e082c2c78555133e252c0a2826f04ea09c20a3cda5028e02a40afc31920f1051e01b814712360a64481414794fa27d453d85690b26475447688550a3105160ef8317000a13fa054c15f015224140428145006e051c603817f145627a42ce8a2e82bf02a4042815e828f02a40428da4815305140548c2f028e23fa054c243006e16b40af817f096202a20bfc14522ba00dc2d68aaf0b0e36942e887351042034c2aa91630f82351469a916707a21864238842507fe3474697839d1196341a0afc15f08f2051421485a71225057e01b85ad02be09a4054c46f01a602a20afc4c3028a00dc2d6867f0b0e369441080d30aaa458c69a84250ef61fec69e8d8b0a1a47d41118a1e828f090c0a2831b006e0d140a38daf182e07bc0bf4147828a36bc60c85ab118a00dc0a380230416057a0a3c243028e04342d684c314d614cc0398d54828b051404281138226267c0c0c04105e50516482891b006e245c12989008227240c48d8299122e00de0ee80370632442201bc1dd063200c40b78345030219d401b809b12ce060c26586a304be044c0a290830c22086472a81d4830707740b781810136060c09880d322c63d2c683418180620604020891305da241a0c0c2c303020ca417941818062241c0ee816f05e63cc4069916316ee2dcc48d8919120224144818909061a475419c818085e70bb448941dd85e607746d242f38b5a0bcc3398023018e36942d580bd118a14cc53586c31c610bce6d288ff0fd202141768913123202140ca8023123624440f98ac312190bb648c882b12350b0e0188906824b130c2d6812481e319342318af506d614b463583ed00be029c79980f120390ae633188851946314a0bfc0bd228e16ac0a087a11686197c8a8910f02fd090635287031ad21e3a0eec7e9182e10bc16a88ce8157478c175824105c21cdc09c81dd01561bf43d8429d85c64a0a0b0c9e3139627440b089ce852b2c847978a1081eb11dc07a428598ae451a13ec69f0d9109ee2a1844084e327e40828a8081bf037c4f640c98ad21e5c2c680c884df290c4158a4482bf057c50d42478a1a277a122c305027609140ff880711c616642da4245848a091c5e541ff86761e640ff42698962004a132c59723b50986281838e818f031c009425f863633aa120c731071903ae07582408493084c49d423995be04320a1c1431cf108b622486330b6508ae1729180843b19cc91742058b220812108cb2706410816198820483f723d440a88a70b622ec47cd414596b20b940a241e79af638bc2638e1883731a643488968835b172422c4195a01a2024453851304d21ba20c6c8bb101e01da0c0c2310ef105fe8268b5c82b31dc494241058a1a04120abc00507b9051635183112535049628689ba820b0cd408d87250a7a421a080c2b32075032609e85b1114a394c19e919f0f363e547cd84cd08763432062d1cf1f2a10d42d94089865e0cd451b403589020a52018c5ad048603140188c6902fd00c604480350486031401887ff0b5a0fec0c0403581120b4c12180c5011200c4383827d024a022412180c5006a1ffc018834d028216b40c0831f177a04141798b6280c3497c2468aa514722a7a01ac0c90202008c25889130b1a018408084b1019202240b7890b05a600c43938f9d0046244c2c68d1701121c1c12180c5069a2ef47cb8ef5248212548ff8ba1006904962238b948203022412180c50062049458a8ec90176181c2d68471122606dc70d40c9916a00c2030cd17089900d601a8a0c8063090c062834d028200c403080a58cca20ea030c0610046) (ReplayFast.packedGroup 6 0x1c64460878a815f09d413785a70a4a056c2bf85c116d206bc60e8ca1015d09d6137827500ee243213ac26f0b4e14940ad857f105e17020adcb69112e05da026c26f23c60bbc8f2851f0b4e1cdc0268579033a11f45d6815a84e30ecc486426f96d21032136cfdb08fa195a07ec0a90e6e147c8f28525118203f2134c73118f909960ef831706820bfa0dcc1b9122d01ae310806b159909861b58012837306e434a896e84bf17144a242558d7a378a129c0011dca44742098ef0849717bc7ae42478122244a122c5a50151087e337821f242108c643280a8845b148c054421f8fe6452a108c7ed2421082e0b880a8840b05cc054420188ca02a2065c3f5019624320ffc3dd1fc107ee908801283e701a46c9414d87e20534486406180c224320f7c4d70a8213520f4c6770025078e18f81e883c304a472d8b2d171645aa0e5c2cb0e7e1cec3c941278282168c3d0851d1de2048c09381a305bd06462df82851c4105ee0c88e4502f6392a0c8c1910eba1da472041919c8e1d7c71d417b8ec638fa0a1cb1f20762ca209cc549255d02be56787a10e6e04e4057817b0d8a1a6c0e58fc30f16050c7a7812d03aa01a48f381910d8d05ee39b813909fa13ec362869b1fba424c241878b0baa17d40ea40ab8afe2ba40b8813f035e168c3d0817b12ce47ac378846d082a10942b1877b01ca36fc244812d0155072e2d380671752072c074812c82df17bc011c3f70046243205ac47711c623a424b80b480cb01946c9415f8f1a139c3ca415d8b0e004a065c15d02be032c0b78cce83bb173460841d79d0243e409741bb881633f485d80c2832b1a2c0868073023235220c6c2c51459060653f8a1d17e227d20bfccbb0dba03bc13c8cb9196e124c25a416f82be0ea466d415f82ba032c1df83a719a1032e1e183c1019505761ae9235078a0ebc70a415ba41230fa0acc3d72169054e5718ddc829b05345c085e1175505365c0814d076e0e7c668414d99920eac6fb41479f6642645f441458aee2e5a092c393231a18645f4407b80f62cc48a240f981f23ef208ec88f14bd044e390833117d5041623e8485021d040e2be828081fb0b4c3c940f9911e099206ec6670f9e17b418d8d1b0a4a21ac30240d99b8235942678dce819319cc00940c787ca3d6a010c0210a35031601085168187008422f40a980422452051c06900b60fc2050c3f507e214a4894409f83be444a04cc5950f7a23dc47c888d0fb609ec2684085a4121aa2009c021002500de01b804080ef0084652801280830d3c8a240379ada4762018c56f02b1008e1a18261004603641db8e0480470f0c931402180620b0c0618099008200dc03b80211236436c2c88023122615ac488858103e6056c208890c804715ac28184c324a2244411688de8043010403b80990a0600dc01189130186246c2c8890f24a226f40a987eb1206393448b88bb0c9a24248b680c70042242a01bc0410132030c06e809f006e244c0508085138900de01b84c314d62a04319843c813f030c06e81950a1a244c488891b010b07cc91b404181520214020831b20f1021605480410682026406280f9010a01dc04f80a10b22244c23e84790b0e15ac3cf85030082028c0a085a90ac6155420084030b66229c404928f01de204c25d83730e12311c5ca920707fa18745624085806e091c10580c9139a0c24123820102060d644e889df046245ec15b851511ea02144ea40f98ce6037601184a6818b1e7c04c8503018a11e42c38913014219e423e80a3028204a42d485631fb610043ea40c98046276a062c099013f130c25340998132030c1858077013e246a04cc0c500ee0264054915d019215ac29340c9a2ba00dc94c82fa813301dc2c880c50152030c2b585b1114e20240a68037019219cc33a80988193457448c85910b62229443d85830f3e245c2db8901028203e4489847d0b52396c2b18555017e0fe43488444818b01dc2c880c3006e15ac2d888a7101201cc94740c3806e23fa054c037244d028e01b8da4810b210c7b582551e3500de042804102be00dc042891d1216030c48d80a30416244c4818023044e245c054852101e22434228864f004102a62b48037123a089c48b82c30082244417b89dd0dd6140c92a88e3109619347298e4d121200845fd83608147021401b891d12160b0c020818d1212028c4818227122e0d8404280c31236242c2b48037123a028c4818227122e02a448884c301fa395c461890f028e0322051c90b006e2474161818d1212030c48d856900820314480826d0145031601b891d058606344848c1f0081030e48580c50416030c48940c5810a242c05491eb122102a601b891d058606344848331060201042b28505040a2cac8cf82b30e3a1a345884085810a00dc48e89190586246c2c891d50ad2075c47188ed121605bc7298e4d10aa031448040858586010401b835f010a01dc06e80a91226008c0b786731202155448b8e510d2216dc8d780bf17c614fc47c88fb1ede04543ed8855088214ec1bf92371ed6030475c40a9923202a407cc7210aaa245c4ba919281bb03744898911004605bc2b28673120216dc48b40dd806e0d7c09289111232159419084770e420cb445280dd05ba21f40ae4085810a082c489890b0187240c011822701f102160428076815305bc3398901067a030a042c1451215))))) (q (q (q (ReplayFast.packedGroup 6 0x12fc38786fb032616ac1a8814100f500d62ac8f890ab20a2420180f50af616ac1a8812709323c0c09280ff112a00d42098eef17b6032a092c4990b560d4461e84150249049e20085ab1a1209cc5a14125819636745ed40f58b561e840a0851d1de2049c0d18d09186d02d662b90991675024e230852906d631ac1f6802300be01fc05380151e66023c2694073815205cc4808013012619dc00980a9012601cc37689051e5e205c44688510a0604dc38e891302e602d40db83e71e9607ba05ac0130af600144288503026e1c74791869f0d361bb41a285a30ce605cc0ba83530cde1ce414985d51eb203d45be831516c501ce00980930ce6246c48e807312261c843ad80a902e602d45a88131024902d64898073123a02d40548175120e0cf473b88fe816b14440544073815205cc4808093016624640548175027a02d448e833d0026024c2cd8145067e0b2c86682e3110a0aac08a8072828b04f405a891d067a02a42cd817302ea3d2c039c8ff00e6402a09ec91d067a024c05489130b3605cc0ba8315164607a43ff82d116a20bac0a78f4b052a058480588150aee03bc72b8bc904ed02d6009809301522474232819f012602a400989130a561a34104890905960ae2059c14b0025024e0c08093122e088c4824093922e02a40c0891302e605d4009857b03661e5c0a2891d0112168c48088ff123204f444e857711da1f740598449061a170428185290ada244404980b4816706cc0c08917015205d40598173028a2474791868d11fe227447588c90112246400986bf0492118465e8182828b07ac0a786911202051447f41b3815208f40d983a9123508f6456891a8367245c0548913016605cc009891d0d222464390891b0f9e19e4480833b08c204940d98bd31c923b0c7429275034a47e4156852906d61e1a0d9c31b01521f3c009857b0366430c71a86bd1c8504963a98124830302a40b981750302240a059c913015208f4009846102ea15ec48b8205022a0604059890111fe240c09e8097123a02242d188ad1232170448d889d0a0614a43cb8577122202d637280b4847b08f417b8205122e02a40ba818104ba1a4448c83a9120223fc481891b061e051212ec089123108f60db91691c4206dc8b48917061a43cc70d423b8cfe062a0c0c181023605dc79181370c2e40520c0c11b02ee3c8c09b8617062e004c028800508f505260ef834710da10fa092cf4b1b11046e48b8901002619fc48e811b1236049405881751216077c15a8e6f120d04960a48176823724740c080d501a6458c6a04089923a08f40548013024a0ec40448175024a1bb40c5408982ee0134489812500821c7401b81af011214ac54e82b305a22404484828d120d022602680131226329404482f3122102261a9804d0026244c09280410e3a00dc2f282a3035e022407a82d117dd02262df812500821c7400986ed0546168c0d7857b009a2ba43a88503047602241a9891318d203d61d6811b114627cc4fc80f513d1046e19a811b04b90eb64e88a3d148a03d4512425d9a2a2442044c089149e28dc4f68b87149908ee52089f514ea2e1c536408984ba02241138a0704762802092c04d122606bc0988013194a034c8b181251e9606dc680423d923a0eb4009823d01520ec633e8036875f334c70d8e230b7e09d4710423d81520eb411e817301a3034448b43ad8152004c1d6817303150eb61a891450e6a1cbc90843678a5e219215ac013060202a448e83310d223f5c6b082b5121219fc60f891b1202211c1b343ab85c240e21d4c0c9063605cc456907901aa458c06983a9050e35021d4c0c9122d03a60748c8c83cf2e14009418783ce061c26484c51ae90e9e1d383a90992133c69443a98ac234021d3cd2d1a76131c68243a58162004a1d1cccb0542334a1d0ccdf0622332a1cfc39f074234cc15f8d2a8743096c16e8d26873f34c469482c31a6d0a3e66e8cdf05ba334a081c28f02050a4e149869b17b90e765af8e8a87231b2433b9099245e05321c7c0711ee62b4a1c6c5a11de10e1609c8ac88707118c009438195a60a2c821437b80120dea0a9cad702a6376c2678de482a7131c0a941818f661a440c04365a00e23d21acc46706b102ce5fa80b319fd0d8639084f286bf1e543c983130d910d763b5852f195219641898bbe86b3148c55d43578c3249e219dc2f706750d0e2308f32867706dc186833a86271b3c18943418c2e3f6219dc33d0e4202663488098867300cc1998376866f0cdc19c8e01054238b219cc2bf0532381a19bce1f1bf209c470b43338af22122089c59702250cb67148e410542384203ac39d00e90ca61ce862c81870e740614321873a0d9218ec3bb12190c661de890c86230ee4486430d88a62432185c3b712190c261da890c85f70f0448642f78a1e2432179c50712190bbe1d8890c85db0ebc48642dd875a243216dc3ab12190b0e1d4890c857f0e9c48642b787462432150c3a112190a661cf890c85030e14486427b8706243213ac3c5121909be1e1890c84b70efc48642498c4e2432073c2eb01cd06b623181ac83770ed40dd4125809a049207cc33101f1031e2f480c68207040c054415b868e096a084c34f0491039e15080e681fb42d494a8022815f17a419240ab80220422026c73701fa09bc292851f23ca056c0578851194a01348268bad0156) (ReplayFast.packedGroup 6 0x2a2035c06b01510d4655c80a8868f3a8c05443458e9e02a209cc1390151051e0a380a886871d4405440dd81ba02a203bc07701510cee59c80a8806f00dc05440a1814202a2020c04101510cd664e80a8865b32a4054431597d202a217fcb7901510bc639c80a885d71e0405442e18dda02a2142c851015106be0d780a8826f04dc05442778f9e02a212bd20f0151095646e80a8849f3c8c05442398b4202a20fbc51d015107a629580a883cf14a405441bd8a4a02a20d5c5790151067629780a882e3168c054415588c202a20a4c5c1015105162de80a8827716ec054411b8afe02a2088c57b015104261388dd0820b0b8405440eb8b7202a2074c13b1465038e3ec80a8819f022413b40b583aa076412b894e813f0d3c64f409b8c1e3b0a049c5630952026a012c1e9015205c405d80a9012606a4191813f004a03ac04f920f23b202a42d187a102a9027e05480b5027e0c8c012834f0b46093c3d08093035606a40ef863123921a0c04f8f16816b02a409f8323004a168c04981a902122e148e48f16812702a419181df02e215fc09f8093016a004c33b80b1170a02ec3d085a3069e009431880eb06c60f7474a81491876043a05dc11b015102d605485bf03ce02a4049817501760b5c0b280b502e2033c29185290d1604c408c8f4b1ad5033e054809302ea02ec16b8165019e0c8c2bf813f01c602c400b85b90aba10640a240e383be24b40a240bb819e079c08280a903be03a429785250a560c8c2bf80b1085608e433585590176038c7e6814c820b02a40f380e90a5636fc292852f019e02d40838f0107320e4432440e9815214bc2958c30819f02a400080b5012605d4067852f07d214a41f5816505ae004c33b80e904aa245a074c68b023237a2067ce950002077c85880810436085c02f81e701520d3c17580111d2a024c0ba810f022214ac28e849f095e059416b87530db60a142f28aff1e91016602f8d9280030c8c00083a51dd5000605480591d2a05d4082809303be05c40e481cd000242c485a819c800302a40e681c90002016474a8175020a244c04980e90646077c0b8813f00fa364c067819d842e0d3c0ce879302a740d460140cf83be085478482ff08d2191c067405981523a54191817104363d3402c920e819f05940a9405981523d3402c80cf214e42c47668343002506760b2819c820b02a404980e90afe16840f3802f020a13e449c85c081d302a419181df02e204c40748c8d0b420384784920f0436085c1788154833b244c098875302a5024e04981e680c30fcc03040938152024c0d7813f03be0d1c1918d5f02e20c5408d4149815215fc09f841514ed024e054813f03be0d1c1918d5f02e2004c87d8e95037a19dc058867d166607dc0be8ec30002185c30781490126067416c832b0b7e41d4083432b8152032c224807a8637367c05443179ade131c6ef43159d1a19c457f417582ea02a2189c5e50ca90c3e3999100860b1b9c3ba87aa84fb18e413e41a5801236b2047c6c9034a0532043c08f010e3aa2181c5ef06f90b9e71f8e270542383a172c25f1a850b8615c82d1193a0c6471d42d184ea0c7470542b98742337215ac2fb057e09c466142ab8bca3a2a0a7c14f0556319413a8b0485570bec12d8b08829f053c5834107827a041a151c6b70bf6030c4418328852b35dc2648e28851f3ebc82441839bf638841888e230306073c2f28ddf1d161d9c1964277993e17941a78e8b04ee1efa146caad06bd0a261958b368447016c11142859bd6375c15b8dde816f27e44fb89f3016e27b20b3c1831c12059c66e42778c1e2eb432a425d8af214a4256849b095648f211ec413007a12cc926423785ce0b9417081d504ae0762111c57901022a1c28e876483df071c10c41eb9efe41ca0d9cda9054216fc6d9401d803a352a0d1cce3063a383a0cfccaf1a720c746914193805628fa0c8cbf51e9d060e1d182ed063a37ea0b3c1671c410606305838082e716fc0544125824a37f466282ed1be50496092831d046d049666682a119a9003e2e48125001e0e5a0b0d0ef00e9053e630826f18ed052e7018cd9063238ca0a2ccc11bae0c2c6f1409d8f1202720a0ce3519c2390c16d92951c4904f609e829905b6332a09eccd3061637ea093d099231a1f1a092c5cb06e2101207fc3050606273207ace3b04de38c205ec0bd1c1238c41858cdc817b02f470182fb199502f6138831d19b102d633f8012806b02a448d801302e200d4230852901e900d63d98089015205c401a86b5002615ec2d587a102820c3405a89130a3a11f47788765080610e44d18eb51d121294055839700f502d618687b3011202a40db8919098602d417b81911c3500d600980a902e2246c01a80bd08c203d646f88fe817b00d400980a901ea1ecc04486b502e616ac1a887a102820c3405a80bd00f62f6c2e5914716860e74436818a817b3bbc450870f228e02f432c831280f70a3c1d782ed05de38ea01ac1410b56004c054857b0f4200d42b180f50f66022435a852909360c342d583510b7e380c1428e1b193e0adc7194035802602a407a87b301121ad401a852900f63bbc18680ff0b920dc41c985bf020f380c66c81671c3503fe05480130f66022435a80350a520c3403d8eef01ea16ac1a88bdb0b7e0a1466c8e3305de0eba03dc035080215642bd8373020e)) (q (ReplayFast.packedGroup 6 0x6ac0058079216a02a207ec0770072080407e864f01510b9e07886b285a317fc19488b70d5e27bc7ff81f904fe1382166c033010201740e9911d0212244a165c20502610b1e23682018402004a084c1f70211002e011800b019509a62e88e6904d10ade94a8166851b01cc05d866b0cfa2262128d0fd02cd00ee03f803a84433c1c15a40f181e20b840098677045106b64858221120903c60098073045a0a1203bc07704a203c4165832d0bda0d72078c1ad07060d0c122817701e2004a11dc23916fd06b6128864d019200e41c1823b02360ad400981ad051a0b342ad42b180d60e6c03482b0851b00e4163828c84ab3c1c0a44251923a08ec1c1811b04160ad4489890918ce240211dc01306a20d8c039824502ed086e1c180da837b034c8278255048a05220c1c1bd1c42060c6fd41bd871a06f20f4c25b1c4106f61c08e08835f26e44cd89c90a1211dc3e6419d9c5238e416d8ce482d700e40198f4f03fa05ac1b3807282d7004c0fe8039006606741188351027209144898089216205dc3278677073e458c21691a50bde1b24556883d037a1a340b582b3035e10dc62541bd8072193c146419d861a00cc01c8f4f06ce00e40bc891282b317f43158f6315a50276122816c807305cc01c8789033a06f40f4809d043646940ac814b033a06f404e81e9043646940ac80390f1208ec18580e8847708ec0de809d02b200e43c48cde847706740de809d03d2086c8d2815900721e2418480e8843706740de80090729027604e8173033a00e43c481b2813b05cc01c8789033a07a404e41d186160c2466f40e9999609bc705409d981a08f201cc1730071026e0e382d9043500e615b890b056e06f448980890f6606740e892950efa00e40f485030662026c3d38307020e09440e681c70c9e003c15680d9122e467447e87df0166082c147809d06aa0a0c1d640b38176062a04dc1bd01121ecc0ce81d1252a1e0c01c80b3122e026c08381c7044a03a4105896705b2086c51040e9837a074415b80b301120cc448b819d00724a54083919d11ea20240e6801303d20a3c04e823b01d10ae67078e27053238da13dd10d0ba909460e88013007206740de805b1e9e0bf481b8bf50692071c2f2863d068e0c3c25141d1833a06f401c81d1029a25440ec41d1837a05640ce8039047906e66be83091b01053e543813104163cd201cc01303d2092c01c817304a206740d9403981d605cc0ce81e9223a06f431280c700722dec32782b903720d340b6814f011209ec48b414f829e07420dcc0d50c4a06e40a042b98c9e00e40b181bd033a07a49268a8716f6031c3be862502e6022448b909701aa09ee3488140815b183c8074039833a07a413d819d03d2493401c81451ffa17a407582b7037a05dc0568b851d96320432787d084a306f40f4819d04a1003e0078d76856f06f403942b5847208b40a4429b8d922ab42f7861b0fe60f74344427b883248ba11ec23d04f60a641848e22847b380c11e8e32846b08d44a891d319350a06221891c83670a6c0d9828105b6337a14dce331c360bbc66c4281858606ca13dce031bf60b0c705423d856e386a067c0cf123902be11e80ae84e306f411c826908021cb212fc6b101e506263ae818884a30e541c985c906f5082615981110c72193c90881650e820ab482a8534806f183c2f29015006e3b0a0d9ce2304de334a0a9c1530ea5065e1238753032d064e81686ab032503fe07f8f56835f27b45278209146d06960988d0905ad064e81685d7055906263658180825b43e43a0812c829f453c10981af01a90496307831281af0ae41688e3b06323822007cd73053235f2005c00b034a3b52005c079173a005c23e82390356053c2b1800f06f20c94004800a80f33c541ba807906ee172406b80ca821308e40d5876481530624054402da2c60e9a015c09f0212071c32782850222052412282390d823d34489802d043600ac710827105ee097c6934109822210ac2a981488057101c140812505420a6404f81cf038e07340848dc31b5600ac2f181931c5e3e04416888b1dbe0da4870829b091633d47fa8d5083271d4c861827f14920cda092c2a104f60a6404f81871af2430c19b81cf038e07340848dc31b56064c815402d813e244c6fd81110292154c12283471e9a00b4040805b024a37f42198d20824b0afc2638d70813f049415a8125013e331c14c8cce832f390471c82bf1c51027e09282db061637d201bc171006e027a027c04f20b906260c4825b066506260c482bf04e237da0c4c37d1bfd060e1888e22804313f40c1875b004207340e38777008a0b9c12885df036628a40158189104e21a41b48197091e3552010c385071a353c71180211c41060e12c8385071a353c7118e2103060082128c75b008a35346b983351b7a124c12888d4871b0adc1508e3a870b37ec19a838185ba382a1bec2a11c290cce05482dd062237ca005c1ab0666053c0058efe861b0c3448b425986260aac12c410986fa0e0415f81088703374c1508dd886fb376c6f082991ba902a60548dfd1bea0b0c70240a98152384c15b8e2a81530a641848e1c810f021c05441b3836602a2111c2230151097612e80a886e74ac40544367870a02a2149c29301510d8e1b380a886b30d64054435d86ba02a2199c33301510ce619c80a880f701ec054435f871a) (q (ReplayFast.packedGroup 6 0x332c00f813519c5007e2e485d1007212ac388853506ea057420c84de8037006c66f8cd9000600e400f8313004e334c7da8cb1086a1b0467040278036337c00180390026007c1898b0f19b2005c1bf8379004e04f200fccd90c1e184c08b401b8006005c007801b18e638cc00f8ffd1aa6004c0248e1b007a38e401486151f723712014c039005222aa01ec01718e6004c0248e1b00721844155802986f2009e11c8210803f000c0078e03020e007c7ee8fb31b8a38e4023838e8037000c013801b0072041c192861306163ed469284350d82383200dc003001e0c3416d8ffd0092353c00d86c11c4a49644498dc119e607040e28da9157a377c0f687e31dbe2a3a013c013061603a40d98003004e069c84c8d3f086a0502013cc930366005c11c84d907b9000e001801d81f602f400e8027005238cc17d8cde805309d412d8cd8804f03ec05e801d01ea337200ed2950472038c0a481111e29000e00180d708420b1a00ccb0f04ea324a001c00306fe059c885800f00aa08040138cdd19f200640148913070a39041558777008a38fc00e8db30382371c8ad9242803b007466e4029990a080411c825909fa094c3bb80451b66007471f402780060dfc0b38201002e003c17684c7161e244c11c825909fa0dcc3bf877719c602bc6598253004e05fa001c201001e000c014804102ce00f401f8d4f1b52013c489829500960aaa027c00f04b213f4025c777004e389a020c00300123b5a014c00300123b5c71040038006388494a800f04020c94014875b21da34f4261823900821e143bb8de71c8213ec7ed84851fba371c027860b04863eec0878d548083130c100832519ba011c71f80411c8201140258dc7038200746d9404b99ba382400f90ed15f234f2020ce3f04020c943ad86cb1fba06046e340038082000c18e82b70472130c0b390ed19620804192800f00961e143bb84fb1fb6121425e8ce519821d6c027860b04863eec0878cb280970c7415b820102ce0c942618b0f0eb6184c00b800f0346123c06288910d5e11b47ee811104e232fc2748ad319c901061008041064a0964155829512250106926910b001e1d6c0148cd319e60dcc00c8913052a1ddc0228e27001e011c100891700e200743f087e71b521abc42681c11b820a0c0d08225058100a66d6924d0826442c00b90ed22064a5411c826d06be01145878b7517fe1fc459f4003840211b41008167064a43b4692800f1996011c3098c41002e04447ee92951b7a130c13884e91c222b4c14588311066200c7e4811f00064582007cbc31782003c6be8201002605540208d81005235dc3098ed7064a411c94a8009007232d411c82711de235fc18e924d1ae500a60078d7d002605540148cb505da0e32014c0411b02003c6be801302aa101c0e681c71ac635940148d7f054235cc885803319ce42c42e18d068083003c6be838d001e35f4009815506220b7413a8d731aee07f465a4029801e05cc6be400f8026003c6b98449005201042f4804b1aee0afc16d8d7f196a3d74071837880970104014800f1ae61124024ced5252a0024071924c808300a40078d731b0209bc1618cb516ce35da014c00f1ae61124020835106da35fc1a28171005236040248cb50d0235dc2198d07122606f42628d890862360c1098d650d7a185c32c83411d86361c03b85d905a101262038351001e35cc1b58041068a00a46c08171089201bc065906b1aca01240258ce7003201d43f087e50d5e220417c80c30d2a1ad40be8d828097003c5ab8d728053003c6b983cb1aee03940078d7300820d140b880ac801f012c014835b08920c2c00790471969012e0ad8cb5005206e41ea8d770862360c025801f00260d442198d0712261b044608aa7070e07e40b08d648373056c009835100520d6c2248345013e05c430480ad1a0e10d46c1415b802600a41f583d9068a35dc0b880ad01cb10c46c1409586a2008c02c83ec8053039404a802881cb36040498ce6812b1af46c04029802603946c085db089206e420380c310fe222c19080291a8e0d442038d81012a341c2198d7700b20a8c6c14095922e19dc04a40e5889206e46c08cb50026007c2038f472176030a049c6bd037501061f08d81079235dc009840707b635f41f18cb5009601046a3801b00ea1f9444086bd018501060f3803d181e0f246bb83db1afa079c11684310866360c683803d01d6051401c8bc1178610641ee809301ca499418f82f52396082c0698d890082056c1234391868a004a1c6c1731afd0e1626784c51afd051e092817104aa038c0a3838484bb08f412e849b02ad0c8e0348f9e816301cc1c181cd002605dc0c580d1064602c477542ef87220e3416e82ef160d0e4663b8b0905da31321c6cc4904ea2c0a1c2c1730072005c29a8383093603ac0bb81b3027e00cc0ff4383847a0e060b9818280030804039818b01a2004c73880011ff50df65f0877a86f7080411e4379836e244a14cc299086210cc69143778d2202221a8c15506a10da604b890086c708145a88fc286bb2ac405b43559216246448d883912210d4608882b48063266c4c9899714aa1b943908030866f08043644335a31a3ecc11c8148866700e4118409f87de027a196c22d06cd0a5614a8e20824b0aac0928314864b184c189430f8462004a17ec02b002501e610081490462) (ReplayFast.packedGroup 6 0x4ec00e406f8472004c075807106d645a40374071847209142a3855109720c8c030406f8276032a02fc00f052a131c1c28e40808f04ec01c82390a8e015403b864f01fa002c0b580468037032c00d817880bb064400e4055848a05c40594053807214d2028c1731c72000c5438f4f19ca06741378fc51c8d013e1318f2724ad012e10082b501b60e6a024c11b027e07747ac40478f260cd406540459b4636aa01fc11b03c500ce00580391e2a17cc3ca401984023e64360816e801700e401f800b0032032c05480330102016c0144019807200fc00580190083060c095800280331124005803f007201ea005c00b22d2000a005c0190082002c0fe805f206e0d1c00940418472006401c854b0291006611c803904d20b4c16a803f003204248bc90930f16172438c879f00062bf4100846d022208e427584150ac5006601f803904020064236400b807e00e4020800b003308e40888149002e000c08284eb0826158c00c8c84801711b400540418072080400e403f85660b54169864f122e0224483890b06020ddc6b0403d807204141288002806f0374009401580fe01f400a402f82960744074402b800a087a00dc02b1c761af40038e21003602fc00183ed06ce003c48984cf04c2244c0398013122e0d140788077005d00ae007800706ce000c1f6801b005602fc039891309921af448b801301e201dc1b58345005f19cc48e824506b9006e0038367005e006c00780371a5e34f468e80550bfe1af4544823310ea21cc6a28835117e363c4f78fbf11ca347c101827f1b0a350a01bc00706ce000c017801b0d7a10cc6e08e210c0241cc0f586af0ede22dc6ef832903921774157402f800e003c71d802b9c46131c489401b800e006c69f84331c45006e0038367001e006c003800306ce244c35e8433122e0a5407886c9155a070c0c981528037006c48940078006001c010c3510025001e0108913001e132400183d3079a0f640038b491c8d001e0108913001e132400183d3079a0f640098095169241ac7088e491b9e014c003402180060f4c1e683d91692000c1ec8e3b079a38242ed83d31c62244c0078e410026025471e831520d61adc48e8dc70e420562001c0290006080448b801f000200840158e0b1aae05cc0c18e3b123e45e485a84911c860c54084869114e500ae10089170d7205cc0c1891f1c1a0c4471e4021805e24e41c040018006411c0148173003e000410080030026071c2038021016201cc0c580d1069a077c01b8218800300a41008003005e071c04089390022004c0b9813b00020dcc27e84f9051e1844241817500a2062a014c01f005208f4001802900be42d48498ef70d2624743648917061a1a4471a40298006411c00f80030026044401483670056052412280b08053000c0e785e5039a004c00f803901d600a401e807301c60a3c0c2803f055619cc7528119057100fe0398205002614042ac834719d219dc146403d805200e400181cf038e004c007803f000605dc01c8111039e071c00f82ab0c2200f485890cf0c4605a401783470ab219cc360921103de1b3c2b882b9097e046201ec61100720aac0018177039e071c0e6801f013a109c1a4834d0ea641fc27080e324d2009c14782091bbd00a600181cf038e04fc0ba8029007a03ac01c80130222005c007841d0ac6136c01fc2ad033224246dd828b1be100f6001801f0052004c105817501d600e41a385590a020aac33b86c11206026c0d6402982ea00e428186250a6a00a41be87271216246448d890705760c12014c0390a6a005c009813f04160b640e682af02ea03ac0e781510082127420080290df632240a380b28053073c01f402785322fb469a401f8052000c013803303fa0204858805d003e073c023803d00960124022404b895a092a024c027000607f41b38378808f000c00f81cf006602040fe80271fe20d9c1bc80459c3607a4711403d807a36a46a78dc11a5e389c0228e22807b00f41618d351aa6371471b8dab008b097c839403d9c8a34fc6e48db71aae03cc30690e4803f000c019808100ba00a4013801f01c6031c0e9401f803e000c01990b103fa00a401382af007a3f54020c279007f0de46a78ddf049a241a01ec01f000600cc85881fd004e003c09c8339022205240b8824502d6244c0cb801b205a458a00fc003006642c40fe90b7010201740148027007a3ff41b384ef12260de400f8e26807b000c040805d03a500a601380030066447477280e3039200f40fe90b1095a244c0e68029050a0de43648aad0326054c14a403d804e44740718003037e3b94019800f03fa42c40e6803d06f21b2433b8aad1bbe37048d98283121247cc0c9403d8006073416681fd037e009c00780291faa0c348bf8de280530c340bc402787be000a00fc00f05e60bdc26383171b820af46d4401b9a7a131c6974003800605cc001800f003618940d9801f005233641848ccb0c4a06cc01c80270a6a130c2718ce51fba0e5c65f8ff10312338a014c00f063209bc7018fb31c7200a40668e36805309bc01380390a6a130c7ee81891b89009e0718392803f006c31281b30006005c00785f90c32188430e8315004e0c641378e0318e638d46e28e39003e38dc569891d0bb21b2c3ae882d02b21a3c45940278c4a06cc30e86210c32005c66c8b0f19c232fc67283090d6e)))) (q (q (ReplayFast.packedGroup 6 0x194419b800700561864004801107350026000800d0ca200ac003801d07ae19dc0a28037009641ac00481d503b209cc8d982c5000e3d2c0074037801a194419b8619008e0b9a019c001001a19cc3378677000a1944023833704020a6c2438f74805f003432881d9046e099c167902e805b000400681b50ce619dc328833705e2002c1008559083a100c20c814d00fa005487c823f0d1603b4634819b007e09ac84f817703a60d34109816c80570004337800d000a1944023801d028a080470d8e230056086c0168f59083a106467980931bf500b6000800d005619cc00382f101e2002c714802d0d16066c123402d800238a4006802b0ca2388c339800712260bc4078800b1c4e1d74031819b012100ae000800d0ca2388c0078673000e244c19b82f101e2002c35a80291c52016430d921b01b204d47134029801a03c40059131231d009e105800d01e2002c48e80df22c607d465580b6802f0034328820107da0e2401e400780020804006822d027213ec00386d70e8a0ad42a7854d065a0e2c1ac83510ca203c4005833700b249141328255069a027452e81f1229e43aa003c017001a0804196838b06a208b41ac86510baa0cdc33880070031005e0068651008d0036000800b040200340648013022208c4337801701c6009c83082c9067e2d4400282e305d21a2c3a08029054e0a740d884db04f500a608884e709ba0aa42008c24804f0004100800d002e038c0098231040a000c2728fc3234a00b200bc073001b0004100800d03560524000802b0566002c0cc802902ee009c00b800d00aa244c0418349046a0de4100800304ba386c0b18d2f086a1b04712402b804e00340148177005601541bc8913005e000c0198fc506ae0cda019c00b1bbe0a7c1408e28805f0004006820103560522015c001004e00340d582010292002c0fb8753048e0142013c001001a005c014817715fa002c1009147006e09f400180e31d66088c3aa8a87020e11fc0ff400d801a244200ec001061d00360098677005e18e4006803300a605140158903083a1b04201801d0402000c083805b039a40c4013804503da33ca015c0010055014e00e800d005e080417e4033803a0034017848b0402014c17e401d891600bc31c909304020072006c001005e122c78a800d00a608c2006c0010006122c0178f15249a198c644800d15fa18e432287f3042100360008009001a002c102803304620d8c09784e70d1604b2017c48b005e3034017837b2126186419b401d803a000c2728052805f01747ee848b005e44740ea402f840200ba02ec20103650166100855e80ab07dc0f0404d82aa0dba019c0330439011e1008aac807b06ac7764037800203c479882930c8a01e41a581270706014c1b8801280670004100833b04ee1bdc25585ed0cc2322404781e70d9240441c1402d9e9e041a005c0010666002a014c001005205d41058013066619cc016891d1202244448c890b12360cf473a8307230e0acc0cc88e3124e2f7c482402d80260b8433b8175045100a610080e3002619cc0ba820b12260de4480890b12360c1c014891d05c20bfc8b180d31a5d00a600080130666246417b8c6706c232ac0148113121204044824029823a46e2005c001040200e403b800b0686193c00180330f26418c0c1401b800200e400d83910015006e0008039005200b40d58343040a080400d80d3006e0b2c026847d01aa004c1a28f77122e458c143819f08263ba200dc01b005a00e4120824e803700a400d8829006f00dc001401b806e000c000802d068608040d58029059611f401b81090036447c1068084806f000401c8390805b0004014803900e6004c0888345040a05240018fc31eee00f4926885d02bd00a6000803900e61cfc3c9878f0bca004c01b834516a2072c13686d10e31006e1159078800308e403982391226011c000801b0052242c0168919237223ec40d833d18ce050c484402d80aa00b40238918805b00a411c89130e4200b202ac24522c500b6558801a805305c448e401b848a2402000c24502ee00040238239003614d409d8239048a0174014402381463e7a00dc01b00a9007e48b80bb01ed006e09d80eb0002194400d89670ce619b411d865d0c321b2200dc001003e194409d80eb047205c42a38aad0d92006c065802300d6364c03286190bde48745ab80090d6608ec33b83ab1a1e46ca00dc13b0ca21b2407582391226016400d401f8ca204ec0758001008e08e41228551026217ac14f82c50d16227c0bd80630d9213c40658787060606d41724001848a05dc2a98551000203ac09d87610025000609d800101d608e485a8913039e09140c8801a800303ac09d8001004601bc009836b0005000609d806f0472244c000860900be08e40008609013e01bc0168651003d00b602385e900d90006023823902e2151c2a8802d03ba430c25b800100db0984745400180de1944000402d80de011c11c8913048a00b40d282d7038a01c403686390ca206dc1c9829480db011c80c806c80e3011c2a38551096e09ac25c406d848a05dc0368013014e1c9a016c06f0472244c016801300e2061c18d830c80e3011c11c8551064a184c1cd8f69058a2bdc055402d8472091431c8651045e0e4c016406f8026091411c8131052e0a4414f806f00ea03ac03840758472184c15840718636) (ReplayFast.packedGroup 5 0x3c400e8753000e19440b18201048e38446e78e471a8a2bc471c40098002003c006801118d2244c2ca80170416001c002834d014a00740b180e701e2002c3a98651066e07cc10d810300121a3417882010d6a00841598023041e48ac0e4804f1722053448182470a060d6c01880ff1b9e391c6a281af03d5008e0008007003a2a1c007800d0ca20cdc0f9801702c60d341788201042e44d40e18133029a00cc6074021801a03c4005801d0ea6001c00b8163001e0d3400880090ca20cdc2398279042e44d45fc90f902650076003801702c60044004800f001a086c078800b03360b1409486ff20a211ca00bc001001e00446348009001a086c3288047000e03c4005820102ee08841758131011601240cd4011801a001c00b8011004204c2008c0130002002c00b820505ae0594006801105e219cc0ca40178022003c0068651066e001c10081a9002e05dc0b1812902421bfc0f981e51e06005402680a103a9005e00781a9001a194416490c7094100460008009001e003400382f10ca2002c100811b0416005c01282b50d1604c45fa85eb035246cc1d580e703aa3eb412b805b03ae06d427a40098002003c003800d05e20384008810d0012082c0d482068023000400380e1001a0bc47fa800f0436194419b82011d3a040c00882c5029e08b41a882b50032046c89340118002001c070800d05e219440088f35224e108a008c001001a0bc40038ff50ca2080408d820b056a366493e802f03b5003e0078011002f0004100800d02360ad4105800705e2194433a8673182a0c9c27a802304ad0046000800f02ea0804006811b056a244c17880130cee009a007c001000e045400682f101e2002c064800f0022244c00b8013123a19dc54989111232063c48d40178002001c08a800d05e203c40058911125e24cc07c892480230084006400f801a19440788201001e08b415a801707160162007c001000e0b2c86382c9001a19445a884a1054a418410282f10016032434583370c36019c17181d703f5002600686510076043a003c013000200340028651008e0cdc00e8145000e080433b866f122600241bf804d0022003c10d80290056030416f8f588053003432880f1042a023402b802d07c602d2007c001001a0bc4008800701e2194419b9131091200a4004837f12260804007802b099e00b46568156805b00343288201029a021c00a40118012003400389130ca20cdc10080110c2e1a84887802b801e133c71c84331a8900460008007122600241bf800d0ce619bc0028651008e00740a282f101e2002c3f985d500b2121c11f8563005a1c743a98cbd11ae0acc1aa4009801a)) (q (ReplayFast.packedGroup 4 0x361b28fd6800f0024006867f000d0036002800d0072140c0048917001e07dc0f38913006a0c340db891d05020cc404c400f9236002400680111206082c00a800f11fe2444637828901de063448440158072010a008c005122e089c004400d800a245c00480f7000a002c004800f0cfe00441a787a10072245c480891b065e005448881f7001a244a00ac03906a639d40cc82bb180a241a008c0050812245a007c0391231002e002801f00130024005890a801b001400087a103ce092464f8127036e0c341c18c4d083e3852005c00b1e6201ca005c073040a24741a88005122e002c48040098012242c48e800d06a201ca006c0050002006c0928205026e1e84088800d029201cc0018eb31eee13b403082ef22350036039813709ce000a005c003022a025a004c90b000a245c1028009022a0da2004c07306a2000a003c10b000b00343288201000e003c19b821b000a0044081801704160d340b180a5001208b41a882b50246006405c854b15ba0052004c01d001e00340088c6901e2002c3a980090332091c6f84009800200343288201001e001c19b81f3001600140088017069a029410d810305e200247f281110bda1c447a08419029a070c000800b001a003c0028011002e0d34052821b02060bc40048fe5022217b43888f410832) (q (ReplayFast.packedGroup 1 0xe0018eb300d23bdc18a400b800e01041954009923a002c105800f0012246c0028917001a23fa007c005122e0024113867f1205000e00083450005) (ReplayFast.packedGroup 0 0x98001000e0d140038009000a000c00540058002001400487b3019d)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok34030 : (runProg 6 (evenMask 217) (s34030,get4 s34030 0) p34030).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1.H4 := by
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
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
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
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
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
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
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
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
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
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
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
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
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
  have Z618 := (m.sepC 12 (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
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
  have Z883 := (m.sepC 17 (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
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
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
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
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1120 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1153 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1157 := (m.upC 22 0 [23, 30, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1310 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1311 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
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
  have Z1363 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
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
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1435 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1438 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1441 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1443 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1448 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1454 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1457 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1475 := (m.upC 28 0 [30, 12] (by decide))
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
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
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
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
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
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1982 := (m.upC 38 0 [39, 34, 46] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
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
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2090 := (m.upC 40 0 [41, 44, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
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
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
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
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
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
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2265 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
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
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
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
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2522 := (m.sepC 49 (by decide))
  have Z2524 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2526 := (m.upC 49 0 [48, 51, 17] (by decide))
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
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2705 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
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
  have Z2789 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2850 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2859 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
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
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3017 := (m.upC 58 0 [62, 50, 26] (by decide))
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
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3043 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3055 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3056 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3060 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3062 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3066 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3068 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3081 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3125 := (m.upC 60 0 [52, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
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
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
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
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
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
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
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
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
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
  have Z3973 := (m.poolC true [7, 11] [16] 0 0 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3975 := (m.poolC true [7, 11] [32] 0 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5879 := (m.poolC false [5] [12, 60] 1 0 (by decide))
  have Z5883 := (m.poolC false [6] [12, 60] 1 0 (by decide))
  have Z5931 := (m.poolC false [51] [12, 60] 1 0 (by decide))
  have Z5939 := (m.poolC false [54] [12, 60] 1 0 (by decide))
  have Z5947 := (m.poolC false [58] [12, 60] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [12] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [12] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 39] [12] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 43] [12] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 51] [12] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 54] [12] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 57] [12] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 63] [12] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 63] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 10] [12] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [12] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 43] [12] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 43] [60] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 54] [12] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 57] [12] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 58] [12] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 58] [60] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 63] [12] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6102 := (m.poolC false [6, 9] [12] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 10] [12] 1 0 (by decide))
  have Z6108 := (m.poolC false [6, 10] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6126 := (m.poolC false [6, 27] [12] 1 0 (by decide))
  have Z6128 := (m.poolC false [6, 27] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 39] [60] 0 1 (by decide))
  have Z6142 := (m.poolC false [6, 43] [12] 1 0 (by decide))
  have Z6144 := (m.poolC false [6, 43] [60] 0 1 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 57] [12] 1 0 (by decide))
  have Z6160 := (m.poolC false [6, 57] [60] 0 1 (by decide))
  have Z6162 := (m.poolC false [6, 58] [12] 1 0 (by decide))
  have Z6164 := (m.poolC false [6, 58] [60] 0 1 (by decide))
  have Z6165 := (m.poolC false [6, 63] [12] 0 0 (by decide))
  have Z6166 := (m.poolC false [6, 63] [12] 1 0 (by decide))
  have Z6167 := (m.poolC false [6, 63] [60] 0 0 (by decide))
  have Z6168 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [9, 33] [12] 1 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6198 := (m.poolC false [9, 34] [12] 1 0 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [9, 39] [12] 1 0 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 54] [12] 1 0 (by decide))
  have Z6220 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6222 := (m.poolC false [9, 57] [12] 1 0 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6226 := (m.poolC false [9, 58] [12] 1 0 (by decide))
  have Z6228 := (m.poolC false [9, 58] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6254 := (m.poolC false [10, 33] [12] 1 0 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6258 := (m.poolC false [10, 34] [12] 1 0 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6262 := (m.poolC false [10, 39] [12] 1 0 (by decide))
  have Z6266 := (m.poolC false [10, 43] [12] 1 0 (by decide))
  have Z6268 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6278 := (m.poolC false [10, 54] [12] 1 0 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6286 := (m.poolC false [10, 58] [12] 1 0 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6290 := (m.poolC false [10, 63] [12] 1 0 (by decide))
  have Z6292 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 43] [12] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 57] [12] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 58] [12] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [12] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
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
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6438 := (m.poolC false [18, 57] [12] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 58] [12] 1 0 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 63] [12] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [27, 33] [12] 1 0 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6498 := (m.poolC false [27, 34] [12] 1 0 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [27, 39] [12] 1 0 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6506 := (m.poolC false [27, 43] [12] 1 0 (by decide))
  have Z6508 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6510 := (m.poolC false [27, 51] [12] 1 0 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [27, 54] [12] 1 0 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6522 := (m.poolC false [27, 57] [12] 1 0 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6526 := (m.poolC false [27, 58] [12] 1 0 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6530 := (m.poolC false [27, 63] [12] 1 0 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6542 := (m.poolC false [33, 43] [12] 1 0 (by decide))
  have Z6544 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6554 := (m.poolC false [33, 54] [12] 1 0 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 57] [12] 1 0 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 58] [12] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 63] [12] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 39] [12] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 43] [12] 1 0 (by decide))
  have Z6576 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 54] [12] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 57] [12] 1 0 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 58] [12] 1 0 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 63] [12] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [39, 43] [12] 1 0 (by decide))
  have Z6604 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6614 := (m.poolC false [39, 54] [12] 1 0 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6618 := (m.poolC false [39, 57] [12] 1 0 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6622 := (m.poolC false [39, 58] [12] 1 0 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6626 := (m.poolC false [39, 63] [12] 1 0 (by decide))
  have Z6628 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6638 := (m.poolC false [43, 54] [12] 1 0 (by decide))
  have Z6640 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6642 := (m.poolC false [43, 57] [12] 1 0 (by decide))
  have Z6644 := (m.poolC false [43, 57] [60] 0 1 (by decide))
  have Z6646 := (m.poolC false [43, 58] [12] 1 0 (by decide))
  have Z6648 := (m.poolC false [43, 58] [60] 0 1 (by decide))
  have Z6650 := (m.poolC false [43, 63] [12] 1 0 (by decide))
  have Z6652 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6662 := (m.poolC false [51, 57] [12] 1 0 (by decide))
  have Z6666 := (m.poolC false [51, 58] [12] 1 0 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6670 := (m.poolC false [51, 63] [12] 1 0 (by decide))
  have Z6672 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [54, 57] [12] 1 0 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [54, 58] [12] 1 0 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6698 := (m.poolC false [54, 63] [12] 1 0 (by decide))
  have Z6700 := (m.poolC false [54, 63] [60] 0 1 (by decide))
  have Z6702 := (m.poolC false [57, 58] [12] 1 0 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6706 := (m.poolC false [57, 63] [12] 1 0 (by decide))
  have Z6708 := (m.poolC false [57, 63] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [58, 63] [12] 1 0 (by decide))
  have Z6712 := (m.poolC false [58, 63] [60] 0 1 (by decide))
  have Z6744 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 63] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 58, 63] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 10, 43] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 10, 58] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 43] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 58] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 43, 51] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 43, 54] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 43, 58] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 57, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 58, 63] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 58, 63] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 63] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [10, 27, 57] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 27, 58] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 63] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 39, 58] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [10, 54, 63] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [10, 57, 58] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [10, 57, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [10, 58, 63] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 43, 58] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 54, 58] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 57, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 58, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 34, 58] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [27, 43, 58] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 54, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 58, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 58, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 58] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 54, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 58, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [39, 43, 58] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [39, 58, 63] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [43, 54, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [43, 57, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [43, 58, 63] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [51, 58, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [54, 58, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [57, 58, 63] [] 0 0 (by decide))
  intro h8 h12 h24 h64 h72 h76 h80 h84 h88 h103 h118 h128
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u12 := negOk (f:=f) (i:=12) (fun eq => h12 ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mp eq))
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := posOk (f:=f) (i:=118) ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mpr h118)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u16 := (R u80 Z777 80)
  have u20 := (R u84 Z989 84)
  have u29 := Z1466
  have u93 := Z1467
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u54 := (R u118 Z2734 118)
  have u17 := (R (R (R (R Z3973 u8 8) u12 12) u72 72) u76 76)
  have u81 := (R (R (R (R Z3974 u8 8) u12 12) u72 72) u76 76)
  have u33 := (R (R (R (R Z3975 u8 8) u12 12) u72 72) u76 76)
  have u97 := (R (R (R (R Z3976 u8 8) u12 12) u72 72) u76 76)
  have u39 := (R (R (R (R (R Z4743 u8 8) u12 12) u72 72) u76 76) u103 103)
  have good : Claims4 f s34030 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3424,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u24 Z1153 24),(R (R Z4954 u12 12) u76 76),(R u24 Z1153 24),(R u24 Z1153 24)⟩,⟨(R u109 Z1905 109),(R (R Z6448 u64 64) u128 128),(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨(R u49 Z2579 49),Z7745,(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨(R (R Z189 u72 72) u76 76),Z3691,(R (R Z189 u72 72) u76 76),(R (R Z189 u72 72) u76 76)⟩,⟨Z1363,(R (R Z5054 u12 12) u76 76),Z1363,Z1363⟩,⟨(R u109 Z2116 109),Z6646,(R u109 Z2116 109),(R u109 Z2116 109)⟩,(R u118 Z2781 118)⟩,⟨⟨Z502,(R (R (R (R Z4734 u8 8) u12 12) u72 72) u76 76),Z502,Z502⟩,⟨(R u29 Z1501 29),Z5990,(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨Z2241,Z7059,Z2241,Z2241⟩,Z2985⟩,⟨⟨(R u80 (R (R Z829 u72 72) u76 76) 80),(R (R Z4839 u8 8) u72 72),(R u80 (R (R Z829 u72 72) u76 76) 80),(R u80 (R (R Z829 u72 72) u76 76) 80)⟩,⟨(R u39 Z1770 39),Z6184,(R u39 Z1770 39),(R u39 Z1770 39)⟩,⟨(R u109 Z2360 109),(R (R Z7387 u64 64) u128 128),(R u109 Z2360 109),(R u109 Z2360 109)⟩,Z3088⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3489,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u24 Z1203 24),(R (R Z4977 u12 12) u76 76),(R u24 Z1203 24),(R u24 Z1203 24)⟩,⟨(R u118 Z1962 118),Z6528,(R u118 Z1962 118),(R u118 Z1962 118)⟩,⟨(R u113 Z2617 113),(R (R Z7781 u64 64) u128 128),(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨(R Z271 u8 8),Z3741,(R Z271 u8 8),(R Z271 u8 8)⟩,⟨Z1400,Z5528,Z1400,Z1400⟩,⟨Z2170,(R (R Z6700 u64 64) u128 128),Z2170,Z2170⟩,Z2820⟩,⟨⟨Z550,(R (R Z4755 u8 8) u72 72),Z550,Z550⟩,⟨(R u93 Z1533 93),Z6062,(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨Z2271,Z7130,Z2271,Z2271⟩,Z3005⟩,⟨⟨(R (R Z957 u17 17) u20 20),(R (R Z4864 u8 8) u72 72),(R (R Z957 u17 17) u20 20),(R (R Z957 u17 17) u20 20)⟩,⟨Z1820,Z6244,Z1820,Z1820⟩,⟨(R u109 Z2409 109),Z7533,(R u109 Z2409 109),(R u109 Z2409 109)⟩,(R u109 (R u93 Z3147 93) 109)⟩⟩,⟨⟨⟨Z87,Z3555,Z87,Z87⟩,⟨(R Z1304 u81 81),(R (R Z4998 u12 12) u76 76),(R Z1304 u81 81),(R Z1304 u81 81)⟩,⟨(R u39 Z1998 39),(R (R Z6566 u64 64) u128 128),(R u39 Z1998 39),(R u39 Z1998 39)⟩,⟨Z2665,(R (R Z7832 u64 64) u128 128),Z2665,Z2665⟩⟩,⟨⟨(R u39 Z315 39),Z3800,(R u39 Z315 39),(R u39 Z315 39)⟩,⟨(R (R Z1438 u12 12) u20 20),Z5613,(R (R Z1438 u12 12) u20 20),(R (R Z1438 u12 12) u20 20)⟩,⟨Z2188,(R (R Z6838 u64 64) u128 128),Z2188,Z2188⟩,(R u118 Z2867 118)⟩,⟨⟨(R u109 (R u93 Z660 93) 109),(R (R Z4777 u8 8) u72 72),(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u93 Z1581 93),(R (R Z6100 u64 64) u128 128),(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u45 Z2302 45),(R (R Z7169 u64 64) u128 128),(R u45 Z2302 45),(R u45 Z2302 45)⟩,Z3037⟩,⟨⟨(R u84 Z1019 84),(R (R Z4899 u8 8) u72 72),(R u84 Z1019 84),(R u84 Z1019 84)⟩,⟨Z1836,(R (R Z6290 u64 64) u128 128),Z1836,Z1836⟩,⟨(R Z2482 u128 128),(R (R Z7604 u64 64) u128 128),(R Z2482 u128 128),(R Z2482 u128 128)⟩,(R Z3259 u128 128)⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3632,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1343,(R (R Z5020 u12 12) u76 76),Z1343,Z1343⟩,⟨Z2067,Z6602,Z2067,Z2067⟩,(R u118 Z2762 118)⟩,⟨⟨(R u65 Z434 65),Z3868,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u93 Z1484 93),Z5776,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨Z2222,(R (R Z6880 u64 64) u128 128),Z2222,Z2222⟩,Z2949⟩,⟨⟨Z750,(R (R Z4816 u8 8) u72 72),Z750,Z750⟩,⟨Z1730,Z6144,Z1730,Z1730⟩,⟨(R u109 Z2326 109),Z7318,(R u109 Z2326 109),(R u109 Z2326 109)⟩,Z3056⟩,⟨⟨(R u93 Z1076 93),(R (R Z4919 u12 12) u76 76),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1858,Z6412,Z1858,Z1858⟩,⟨(R u49 Z2531 49),Z7705,(R u49 Z2531 49),(R u49 Z2531 49)⟩,Z3351⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3452,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u24 Z1158 24),(R (R Z4962 u12 12) u76 76),(R u24 Z1158 24),(R u24 Z1158 24)⟩,⟨Z1931,Z6500,Z1931,Z1931⟩,⟨(R u49 Z2589 49),(R (R Z7753 u64 64) u128 128),(R u49 Z2589 49),(R u49 Z2589 49)⟩⟩,⟨⟨(R u65 Z226 65),Z3715,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1374,Z5148,Z1374,Z1374⟩,⟨(R Z2133 u97 97),Z6658,(R Z2133 u97 97),(R Z2133 u97 97)⟩,(R u118 Z2785 118)⟩,⟨⟨(R Z506 u76 76),(R (R (R (R Z4739 u8 8) u12 12) u72 72) u76 76),(R Z506 u76 76),(R Z506 u76 76)⟩,⟨(R u29 Z1505 29),Z6006,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨Z2245,Z7082,Z2245,Z2245⟩,Z2989⟩,⟨⟨(R (R Z907 u17 17) u20 20),(R (R Z4846 u8 8) u72 72),(R (R Z907 u17 17) u20 20),(R (R Z907 u17 17) u20 20)⟩,⟨(R Z1789 u33 33),Z6198,(R Z1789 u33 33),(R Z1789 u33 33)⟩,⟨(R u109 Z2364 109),(R (R Z7397 u64 64) u128 128),(R u109 Z2364 109),(R u109 Z2364 109)⟩,Z3098⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3496,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u24 (R (R Z1224 u8 8) u20 20) 24),(R (R Z4981 u12 12) u76 76),(R u24 (R (R Z1224 u8 8) u20 20) 24),(R u24 (R (R Z1224 u8 8) u20 20) 24)⟩,⟨(R u118 Z1969 118),Z6536,(R u118 Z1969 118),(R u118 Z1969 118)⟩,⟨Z2649,(R (R Z7796 u64 64) u128 128),Z2649,Z2649⟩⟩,⟨⟨Z283,Z3760,Z283,Z283⟩,⟨Z1408,Z5546,Z1408,Z1408⟩,⟨Z2175,(R (R Z6708 u64 64) u128 128),Z2175,Z2175⟩,(R Z2834 u103 103)⟩,⟨⟨Z557,(R (R Z4759 u8 8) u72 72),Z557,Z557⟩,⟨Z1553,Z6070,Z1553,Z1553⟩,⟨Z2279,Z7138,Z2279,Z2279⟩,Z3017⟩,⟨⟨(R u84 Z967 84),(R (R Z4869 u8 8) u72 72),(R u84 Z967 84),(R u84 Z967 84)⟩,⟨Z1824,Z6258,Z1824,Z1824⟩,⟨(R u109 Z2421 109),(R (R Z7538 u64 64) u128 128),(R u109 Z2421 109),(R u109 Z2421 109)⟩,(R (R Z3179 u54 54) u64 64)⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3581,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1316,(R (R Z5002 u12 12) u76 76),Z1316,Z1316⟩,⟨Z2030,Z6574,Z2030,Z2030⟩,⟨(R u84 Z2669 84),(R (R Z7851 u64 64) u128 128),(R u84 Z2669 84),(R u84 Z2669 84)⟩⟩,⟨⟨Z340,Z3829,Z340,Z340⟩,⟨(R u84 Z1444 84),Z5653,(R u84 Z1444 84),(R u84 Z1444 84)⟩,⟨Z2199,Z6842,Z2199,Z2199⟩,(R (R Z2891 u88 88) u128 128)⟩,⟨⟨(R Z693 u16 16),(R (R Z4783 u8 8) u72 72),(R Z693 u16 16),(R Z693 u16 16)⟩,⟨(R u93 Z1591 93),Z6114,(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u109 Z2314 109),Z7245,(R u109 Z2314 109),(R u109 Z2314 109)⟩,Z3043⟩,⟨⟨(R u84 Z1029 84),(R (R Z4903 u8 8) u72 72),(R u84 Z1029 84),(R u84 Z1029 84)⟩,⟨Z1846,Z6362,Z1846,Z1846⟩,⟨(R u113 Z2506 113),(R (R Z7622 u64 64) u128 128),(R u113 Z2506 113),(R u113 Z2506 113)⟩,Z3317⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3639,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1348,(R (R Z5028 u12 12) u76 76),Z1348,Z1348⟩,⟨(R Z2077 u103 103),Z6616,(R Z2077 u103 103),(R Z2077 u103 103)⟩,(R u118 Z2769 118)⟩,⟨⟨(R u65 Z447 65),Z3876,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u93 Z1488 93),Z5785,(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨Z2229,Z6950,Z2229,Z2229⟩,Z2962⟩,⟨⟨(R u80 Z758 80),(R (R Z4822 u8 8) u72 72),(R u80 Z758 80),(R u80 Z758 80)⟩,⟨(R Z1737 u33 33),Z6156,(R Z1737 u33 33),(R Z1737 u33 33)⟩,⟨(R u45 Z2332 45),Z7346,(R u45 Z2332 45),(R u45 Z2332 45)⟩,Z3066⟩,⟨⟨(R Z1091 u81 81),(R (R Z4924 u12 12) u76 76),(R Z1091 u81 81),(R Z1091 u81 81)⟩,⟨Z1862,Z6420,Z1862,Z1862⟩,⟨(R u113 Z2551 113),Z7720,(R u113 Z2551 113),(R u113 Z2551 113)⟩,Z3357⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3458,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1190,(R (R Z4967 u12 12) u76 76),Z1190,Z1190⟩,⟨(R Z1949 u54 54),Z6508,(R Z1949 u54 54),(R Z1949 u54 54)⟩,⟨(R u113 Z2603 113),(R (R Z7768 u64 64) u128 128),(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨Z244,Z3725,Z244,Z244⟩,⟨Z1389,Z5444,Z1389,Z1389⟩,⟨Z2151,Z6668,Z2151,Z2151⟩,(R u39 Z2795 39)⟩,⟨⟨Z510,(R (R (R (R Z4744 u8 8) u12 12) u72 72) u76 76),Z510,Z510⟩,⟨(R u29 Z1509 29),(R (R Z6028 u64 64) u128 128),(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨Z2253,Z7088,Z2253,Z2253⟩,Z2993⟩,⟨⟨(R u84 Z922 84),(R (R Z4850 u8 8) u72 72),(R u84 Z922 84),(R u84 Z922 84)⟩,⟨Z1811,Z6218,Z1811,Z1811⟩,⟨(R u45 Z2385 45),(R (R Z7500 u64 64) u128 128),(R u45 Z2385 45),(R u45 Z2385 45)⟩,Z3102⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3503,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u29 Z1255 29),(R (R Z4988 u12 12) u76 76),(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨(R u39 Z1983 39),Z6544,(R u39 Z1983 39),(R u39 Z1983 39)⟩,⟨(R Z2653 u20 20),(R (R Z7802 u64 64) u128 128),(R Z2653 u20 20),(R Z2653 u20 20)⟩⟩,⟨⟨Z293,Z3765,Z293,Z293⟩,⟨Z1412,Z5555,Z1412,Z1412⟩,⟨Z2179,(R (R Z6747 u64 64) u128 128),Z2179,Z2179⟩,(R Z2838 u103 103)⟩,⟨⟨(R Z561 u76 76),(R (R Z4766 u8 8) u72 72),(R Z561 u76 76),(R Z561 u76 76)⟩,⟨(R u29 Z1557 29),Z6078,(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R Z2290 u76 76),Z7145,(R Z2290 u76 76),(R Z2290 u76 76)⟩,Z3028⟩,⟨⟨(R u84 Z971 84),(R (R Z4875 u8 8) u72 72),(R u84 Z971 84),(R u84 Z971 84)⟩,⟨Z1828,Z6268,Z1828,Z1828⟩,⟨(R (R Z2458 u16 16) u64 64),Z7550,(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩,(R Z3207 u128 128)⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3595,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z1323,(R (R Z5007 u12 12) u76 76),Z1323,Z1323⟩,⟨(R u39 Z2035 39),Z6586,(R u39 Z2035 39),(R u39 Z2035 39)⟩,(R u84 Z2673 84)⟩,⟨⟨(R (R Z349 u72 72) u103 103),Z3849,(R (R Z349 u72 72) u103 103),(R (R Z349 u72 72) u103 103)⟩,⟨Z1452,Z5670,Z1452,Z1452⟩,⟨Z2210,Z6850,Z2210,Z2210⟩,(R u113 Z2927 113)⟩,⟨⟨(R u80 Z708 80),(R (R Z4803 u8 8) u72 72),(R u80 Z708 80),(R u80 Z708 80)⟩,⟨(R u93 Z1595 93),Z6128,(R u93 Z1595 93),(R u93 Z1595 93)⟩,⟨(R u109 Z2318 109),Z7265,(R u109 Z2318 109),(R u109 Z2318 109)⟩,Z3047⟩,⟨⟨(R (R u84 Z1036 84) u88 88),(R (R Z4909 u12 12) u76 76),(R (R u84 Z1036 84) u88 88),(R (R u84 Z1036 84) u88 88)⟩,⟨Z1850,Z6378,Z1850,Z1850⟩,⟨(R u113 Z2512 113),Z7688,(R u113 Z2512 113),(R u113 Z2512 113)⟩,Z3325⟩⟩,⟨⟨⟨(R (R (R Z162 u8 8) u12 12) u20 20),Z3647,(R (R (R Z162 u8 8) u12 12) u20 20),(R (R (R Z162 u8 8) u12 12) u20 20)⟩,⟨Z1353,(R (R Z5040 u12 12) u76 76),Z1353,Z1353⟩,⟨(R (R Z2081 u72 72) u103 103),Z6624,(R (R Z2081 u72 72) u103 103),(R (R Z2081 u72 72) u103 103)⟩,(R u118 Z2773 118)⟩,⟨⟨Z466,Z3880,Z466,Z466⟩,⟨(R u93 Z1492 93),Z5931,(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨Z2233,(R (R Z7000 u64 64) u128 128),Z2233,Z2233⟩,Z2973⟩,⟨⟨(R u80 Z807 80),(R (R Z4826 u8 8) u72 72),(R u80 Z807 80),(R u80 Z807 80)⟩,⟨Z1755,Z6164,Z1755,Z1755⟩,⟨(R u45 Z2336 45),Z7354,(R u45 Z2336 45),(R u45 Z2336 45)⟩,(R Z3075 u64 64)⟩,⟨⟨(R u118 Z1128 118),(R (R Z4928 u12 12) u76 76),(R u118 Z1128 118),(R u118 Z1128 118)⟩,⟨Z1867,Z6428,Z1867,Z1867⟩,⟨(R u118 (R u113 Z2555 113) 118),(R (R Z7732 u64 64) u128 128),(R u118 (R u113 Z2555 113) 118),(R u118 (R u113 Z2555 113) 118)⟩,Z3375⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z3464,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R Z1196 u88 88),(R (R Z4972 u12 12) u76 76),(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨(R u118 Z1956 118),Z6520,(R u118 Z1956 118),(R u118 Z1956 118)⟩,⟨(R u113 Z2613 113),Z7774,(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨Z267,Z3733,Z267,Z267⟩,⟨Z1393,Z5521,Z1393,Z1393⟩,⟨Z2159,Z6692,Z2159,Z2159⟩,(R u39 Z2807 39)⟩,⟨⟨Z528,(R (R (R (R Z4748 u8 8) u12 12) u72 72) u76 76),Z528,Z528⟩,⟨(R u93 Z1529 93),Z6046,(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨(R Z2266 u12 12),Z7093,(R Z2266 u12 12),(R Z2266 u12 12)⟩,Z2997⟩,⟨⟨Z927,(R (R Z4857 u8 8) u72 72),Z927,Z927⟩,⟨(R Z1815 u97 97),Z6226,(R Z1815 u97 97),(R Z1815 u97 97)⟩,⟨(R u45 Z2395 45),Z7522,(R u45 Z2395 45),(R u45 Z2395 45)⟩,(R u45 (R u29 Z3121 29) 45)⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3545,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u93 Z1287 93),(R (R Z4992 u12 12) u76 76),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R u39 Z1990 39),Z6558,(R u39 Z1990 39),(R u39 Z1990 39)⟩,⟨(R u84 Z2661 84),(R (R Z7817 u64 64) u128 128),(R u84 Z2661 84),(R u84 Z2661 84)⟩⟩,⟨⟨(R Z297 u72 72),Z3794,(R Z297 u72 72),(R Z297 u72 72)⟩,⟨Z1420,Z5595,Z1420,Z1420⟩,⟨Z2184,Z6799,Z2184,Z2184⟩,(R u24 Z2847 24)⟩,⟨⟨Z618,(R (R Z4772 u8 8) u72 72),Z618,Z618⟩,⟨(R u29 Z1567 29),Z6092,(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R Z2294 u76 76),Z7154,(R Z2294 u76 76),(R Z2294 u76 76)⟩,Z3032⟩,⟨⟨Z981,(R (R Z4888 u8 8) u72 72),Z981,Z981⟩,⟨Z1832,Z6280,Z1832,Z1832⟩,⟨(R u80 Z2468 80),Z7562,(R u80 Z2468 80),(R u80 Z2468 80)⟩,(R Z3234 u64 64)⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3615,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1336,(R (R Z5014 u12 12) u76 76),Z1336,Z1336⟩,⟨Z2042,Z6594,Z2042,Z2042⟩,(R u118 (R u113 Z2708 113) 118)⟩,⟨⟨Z406,Z3857,Z406,Z406⟩,⟨(R u29 Z1468 29),Z5740,(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨Z2217,(R (R Z6862 u64 64) u128 128),Z2217,Z2217⟩,(R u113 Z2939 113)⟩,⟨⟨Z724,(R (R Z4812 u8 8) u72 72),Z724,Z724⟩,⟨(R (R Z1654 u88 88) u128 128),Z6136,(R (R Z1654 u88 88) u128 128),(R (R Z1654 u88 88) u128 128)⟩,⟨(R u109 Z2322 109),(R (R Z7291 u64 64) u128 128),(R u109 Z2322 109),(R u109 Z2322 109)⟩,Z3051⟩,⟨⟨(R (R u84 Z1040 84) u88 88),(R (R Z4914 u12 12) u76 76),(R (R u84 Z1040 84) u88 88),(R (R u84 Z1040 84) u88 88)⟩,⟨Z1854,(R (R Z6398 u64 64) u128 128),Z1854,Z1854⟩,⟨(R u49 Z2524 49),Z7697,(R u49 Z2524 49),(R u49 Z2524 49)⟩,Z3333⟩⟩,⟨⟨⟨(R (R (R Z166 u8 8) u12 12) u20 20),Z3675,(R (R (R Z166 u8 8) u12 12) u20 20),(R (R (R Z166 u8 8) u12 12) u20 20)⟩,⟨Z1357,(R (R Z5047 u12 12) u76 76),Z1357,Z1357⟩,⟨(R u45 Z2090 45),Z6638,(R u45 Z2090 45),(R u45 Z2090 45)⟩,(R u118 Z2777 118)⟩,⟨⟨(R Z483 u12 12),Z3884,(R Z483 u12 12),(R Z483 u12 12)⟩,⟨(R u93 Z1496 93),Z5958,(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨Z2237,(R (R Z7021 u64 64) u128 128),Z2237,Z2237⟩,Z2979⟩,⟨⟨(R u80 (R (R Z825 u72 72) u76 76) 80),(R (R Z4835 u8 8) u72 72),(R u80 (R (R Z825 u72 72) u76 76) 80),(R u80 (R (R Z825 u72 72) u76 76) 80)⟩,⟨(R Z1761 u97 97),(R (R Z6168 u64 64) u128 128),(R Z1761 u97 97),(R Z1761 u97 97)⟩,⟨(R u109 Z2356 109),Z7370,(R u109 Z2356 109),(R u109 Z2356 109)⟩,Z3081⟩,⟨⟨Z1148,(R (R Z4935 u12 12) u76 76),Z1148,Z1148⟩,⟨Z1871,Z6440,Z1871,Z1871⟩,⟨Z2575,Z7738,Z2575,Z2575⟩,Z3417⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3427,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u24 Z1154 24),(R (R Z4957 u12 12) u76 76),(R u24 Z1154 24),(R u24 Z1154 24)⟩,⟨(R u109 Z1906 109),Z6494,(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨(R u49 Z2586 49),(R (R Z7747 u64 64) u128 128),(R u49 Z2586 49),(R u49 Z2586 49)⟩⟩,⟨⟨Z194,Z3694,Z194,Z194⟩,⟨Z1368,(R (R Z5055 u12 12) u76 76),Z1368,Z1368⟩,⟨(R u109 Z2121 109),Z6648,(R u109 Z2121 109),(R u109 Z2121 109)⟩,(R u118 Z2782 118)⟩,⟨⟨Z503,(R (R (R (R Z4736 u8 8) u12 12) u72 72) u76 76),Z503,Z503⟩,⟨(R u29 Z1502 29),Z5994,(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨Z2242,Z7061,Z2242,Z2242⟩,Z2986⟩,⟨⟨Z883,(R (R Z4840 u8 8) u72 72),Z883,Z883⟩,⟨Z1773,Z6192,Z1773,Z1773⟩,⟨(R u109 Z2361 109),(R (R Z7394 u64 64) u128 128),(R u109 Z2361 109),(R u109 Z2361 109)⟩,Z3092⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3491,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u24 Z1205 24),(R (R Z4978 u12 12) u76 76),(R u24 Z1205 24),(R u24 Z1205 24)⟩,⟨Z1963,(R (R Z6530 u64 64) u128 128),Z1963,Z1963⟩,⟨Z2626,(R (R Z7786 u64 64) u128 128),Z2626,Z2626⟩⟩,⟨⟨(R Z273 u8 8),Z3756,(R Z273 u8 8),(R Z273 u8 8)⟩,⟨Z1402,Z5529,Z1402,Z1402⟩,⟨Z2171,Z6702,Z2171,Z2171⟩,Z2822⟩,⟨⟨Z551,(R (R Z4756 u8 8) u72 72),Z551,Z551⟩,⟨(R u93 Z1534 93),Z6064,(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨Z2273,Z7133,Z2273,Z2273⟩,Z3006⟩,⟨⟨(R (R Z958 u17 17) u20 20),(R (R Z4865 u8 8) u72 72),(R (R Z958 u17 17) u20 20),(R (R Z958 u17 17) u20 20)⟩,⟨Z1821,Z6252,Z1821,Z1821⟩,⟨(R u109 Z2411 109),Z7535,(R u109 Z2411 109),(R u109 Z2411 109)⟩,(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨⟨Z88,Z3564,Z88,Z88⟩,⟨Z1307,(R (R Z4999 u12 12) u76 76),Z1307,Z1307⟩,⟨(R u39 Z1999 39),(R (R Z6568 u64 64) u128 128),(R u39 Z1999 39),(R u39 Z1999 39)⟩,⟨Z2666,(R (R Z7839 u64 64) u128 128),Z2666,Z2666⟩⟩,⟨⟨Z317,Z3803,Z317,Z317⟩,⟨Z1440,Z5614,Z1440,Z1440⟩,⟨Z2189,Z6839,Z2189,Z2189⟩,(R u118 Z2869 118)⟩,⟨⟨(R u109 (R u93 Z663 93) 109),(R (R Z4780 u8 8) u72 72),(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u93 Z1582 93),Z6102,(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u45 Z2306 45),(R (R Z7171 u64 64) u128 128),(R u45 Z2306 45),(R u45 Z2306 45)⟩,Z3038⟩,⟨⟨(R u84 Z1023 84),(R (R Z4900 u8 8) u72 72),(R u84 Z1023 84),(R u84 Z1023 84)⟩,⟨Z1837,(R (R Z6292 u64 64) u128 128),Z1837,Z1837⟩,⟨(R u49 Z2490 49),Z7605,(R u49 Z2490 49),(R u49 Z2490 49)⟩,(R Z3260 u128 128)⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3633,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1344,(R (R Z5022 u12 12) u76 76),Z1344,Z1344⟩,⟨Z2068,Z6604,Z2068,Z2068⟩,(R u118 Z2763 118)⟩,⟨⟨(R u65 Z440 65),Z3873,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u93 Z1485 93),Z5777,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨Z2223,(R (R Z6882 u64 64) u128 128),Z2223,Z2223⟩,Z2953⟩,⟨⟨(R u80 Z755 80),(R (R Z4817 u8 8) u72 72),(R u80 Z755 80),(R u80 Z755 80)⟩,⟨(R Z1734 u33 33),Z6146,(R Z1734 u33 33),(R Z1734 u33 33)⟩,⟨(R u109 Z2328 109),(R (R Z7319 u64 64) u128 128),(R u109 Z2328 109),(R u109 Z2328 109)⟩,Z3060⟩,⟨⟨(R u93 Z1077 93),(R (R Z4920 u12 12) u76 76),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1859,Z6414,Z1859,Z1859⟩,⟨(R u49 Z2532 49),(R (R Z7711 u64 64) u128 128),(R u49 Z2532 49),(R u49 Z2532 49)⟩,Z3352⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3454,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1167,(R (R Z4963 u12 12) u76 76),Z1167,Z1167⟩,⟨Z1937,Z6502,Z1937,Z1937⟩,⟨(R u49 Z2590 49),(R (R Z7758 u64 64) u128 128),(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨(R u65 Z227 65),Z3716,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1380,Z5180,Z1380,Z1380⟩,⟨Z2136,Z6660,Z2136,Z2136⟩,(R u118 Z2786 118)⟩,⟨⟨(R Z507 u76 76),(R (R (R (R Z4740 u8 8) u12 12) u72 72) u76 76),(R Z507 u76 76),(R Z507 u76 76)⟩,⟨(R u29 Z1506 29),Z6014,(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨Z2247,Z7084,Z2247,Z2247⟩,Z2990⟩,⟨⟨(R Z908 u17 17),(R (R Z4847 u8 8) u72 72),(R Z908 u17 17),(R Z908 u17 17)⟩,⟨Z1799,Z6200,Z1799,Z1799⟩,⟨(R u109 Z2365 109),Z7492,(R u109 Z2365 109),(R u109 Z2365 109)⟩,(R Z3099 u128 128)⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3498,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u24 (R (R Z1226 u8 8) u20 20) 24),(R (R Z4982 u12 12) u76 76),(R u24 (R (R Z1226 u8 8) u20 20) 24),(R u24 (R (R Z1226 u8 8) u20 20) 24)⟩,⟨Z1972,Z6538,Z1972,Z1972⟩,⟨(R Z2650 u20 20),Z7797,(R Z2650 u20 20),(R Z2650 u20 20)⟩⟩,⟨⟨Z290,Z3762,Z290,Z290⟩,⟨Z1409,Z5547,Z1409,Z1409⟩,⟨Z2176,(R (R Z6710 u64 64) u128 128),Z2176,Z2176⟩,Z2835⟩,⟨⟨Z558,(R (R Z4761 u8 8) u72 72),Z558,Z558⟩,⟨(R u29 Z1554 29),Z6072,(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨Z2280,Z7139,Z2280,Z2280⟩,Z3018⟩,⟨⟨(R u84 Z968 84),(R (R Z4872 u8 8) u72 72),(R u84 Z968 84),(R u84 Z968 84)⟩,⟨Z1825,Z6260,Z1825,Z1825⟩,⟨(R u109 Z2424 109),(R (R Z7545 u64 64) u128 128),(R u109 Z2424 109),(R u109 Z2424 109)⟩,(R (R Z3180 u54 54) u64 64)⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3582,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1317,(R (R Z5003 u12 12) u76 76),Z1317,Z1317⟩,⟨(R u39 Z2031 39),Z6576,(R u39 Z2031 39),(R u39 Z2031 39)⟩,⟨(R u84 Z2670 84),(R (R Z7852 u64 64) u128 128),(R u84 Z2670 84),(R u84 Z2670 84)⟩⟩,⟨⟨Z343,Z3830,Z343,Z343⟩,⟨Z1446,Z5660,Z1446,Z1446⟩,⟨Z2204,(R (R Z6847 u64 64) u128 128),Z2204,Z2204⟩,(R u49 Z2895 49)⟩,⟨⟨(R Z694 u16 16),(R (R Z4799 u8 8) u72 72),(R Z694 u16 16),(R Z694 u16 16)⟩,⟨(R u93 Z1592 93),Z6118,(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R u109 Z2315 109),(R (R Z7247 u64 64) u128 128),(R u109 Z2315 109),(R u109 Z2315 109)⟩,Z3044⟩,⟨⟨(R u84 Z1030 84),(R (R Z4904 u12 12) u76 76),(R u84 Z1030 84),(R u84 Z1030 84)⟩,⟨Z1847,Z6366,Z1847,Z1847⟩,⟨(R u113 Z2507 113),(R (R Z7629 u64 64) u128 128),(R u113 Z2507 113),(R u113 Z2507 113)⟩,Z3318⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3641,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1349,(R (R Z5036 u12 12) u76 76),Z1349,Z1349⟩,⟨(R (R Z2078 u72 72) u103 103),Z6618,(R (R Z2078 u72 72) u103 103),(R (R Z2078 u72 72) u103 103)⟩,(R u118 Z2770 118)⟩,⟨⟨(R u65 Z452 65),Z3877,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨(R u93 Z1489 93),Z5848,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨Z2230,Z6951,Z2230,Z2230⟩,Z2965⟩,⟨⟨Z768,(R (R Z4823 u8 8) u72 72),Z768,Z768⟩,⟨Z1749,Z6158,Z1749,Z1749⟩,⟨(R u45 Z2333 45),Z7350,(R u45 Z2333 45),(R u45 Z2333 45)⟩,Z3067⟩,⟨⟨Z1095,(R (R Z4925 u12 12) u76 76),Z1095,Z1095⟩,⟨Z1864,Z6422,Z1864,Z1864⟩,⟨(R u113 Z2552 113),(R (R Z7722 u64 64) u128 128),(R u113 Z2552 113),(R u113 Z2552 113)⟩,Z3359⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3460,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1193,(R (R Z4968 u12 12) u76 76),Z1193,Z1193⟩,⟨Z1951,Z6510,Z1951,Z1951⟩,⟨(R u113 Z2604 113),Z7769,(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨Z247,Z3726,Z247,Z247⟩,⟨Z1390,Z5462,Z1390,Z1390⟩,⟨Z2152,(R (R Z6670 u64 64) u128 128),Z2152,Z2152⟩,Z2796⟩,⟨⟨(R Z511 u76 76),(R (R (R (R Z4745 u8 8) u12 12) u72 72) u76 76),(R Z511 u76 76),(R Z511 u76 76)⟩,⟨(R u29 Z1510 29),Z6030,(R u29 Z1510 29),(R u29 Z1510 29)⟩,⟨Z2254,Z7089,Z2254,Z2254⟩,Z2994⟩,⟨⟨(R u84 Z923 84),(R (R Z4852 u8 8) u72 72),(R u84 Z923 84),(R u84 Z923 84)⟩,⟨(R (R Z1812 u97 97) u103 103),Z6220,(R (R Z1812 u97 97) u103 103),(R (R Z1812 u97 97) u103 103)⟩,⟨(R u45 Z2386 45),Z7513,(R u45 Z2386 45),(R u45 Z2386 45)⟩,(R Z3103 u128 128)⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3505,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R Z1278 u17 17),(R (R Z4989 u12 12) u76 76),(R Z1278 u17 17),(R Z1278 u17 17)⟩,⟨(R u39 Z1984 39),Z6546,(R u39 Z1984 39),(R u39 Z1984 39)⟩,⟨(R Z2654 u20 20),(R (R Z7807 u64 64) u128 128),(R Z2654 u20 20),(R Z2654 u20 20)⟩⟩,⟨⟨(R Z294 u72 72),Z3767,(R Z294 u72 72),(R Z294 u72 72)⟩,⟨Z1413,Z5557,Z1413,Z1413⟩,⟨Z2180,(R (R Z6763 u64 64) u128 128),Z2180,Z2180⟩,(R Z2839 u103 103)⟩,⟨⟨(R Z562 u76 76),(R (R Z4767 u8 8) u72 72),(R Z562 u76 76),(R Z562 u76 76)⟩,⟨(R u29 Z1564 29),Z6086,(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R Z2291 u76 76),Z7146,(R Z2291 u76 76),(R Z2291 u76 76)⟩,Z3029⟩,⟨⟨(R u84 Z972 84),(R (R Z4885 u8 8) u72 72),(R u84 Z972 84),(R u84 Z972 84)⟩,⟨Z1829,Z6270,Z1829,Z1829⟩,⟨(R (R Z2459 u16 16) u64 64),(R (R Z7551 u64 64) u128 128),(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩,Z3211⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3596,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨Z1327,(R (R Z5009 u12 12) u76 76),Z1327,Z1327⟩,⟨(R u39 Z2036 39),Z6588,(R u39 Z2036 39),(R u39 Z2036 39)⟩,(R u84 Z2674 84)⟩,⟨⟨(R (R Z350 u72 72) u103 103),Z3850,(R (R Z350 u72 72) u103 103),(R (R Z350 u72 72) u103 103)⟩,⟨(R u84 Z1454 84),Z5695,(R u84 Z1454 84),(R u84 Z1454 84)⟩,⟨Z2212,(R (R Z6855 u64 64) u128 128),Z2212,Z2212⟩,(R u113 Z2928 113)⟩,⟨⟨(R u80 Z710 80),(R (R Z4804 u8 8) u72 72),(R u80 Z710 80),(R u80 Z710 80)⟩,⟨Z1606,Z6130,Z1606,Z1606⟩,⟨(R u109 Z2319 109),(R (R Z7271 u64 64) u128 128),(R u109 Z2319 109),(R u109 Z2319 109)⟩,Z3048⟩,⟨⟨(R (R u84 Z1037 84) u88 88),(R (R Z4910 u12 12) u76 76),(R (R u84 Z1037 84) u88 88),(R (R u84 Z1037 84) u88 88)⟩,⟨Z1851,Z6386,Z1851,Z1851⟩,⟨(R u113 Z2515 113),Z7689,(R u113 Z2515 113),(R u113 Z2515 113)⟩,Z3326⟩⟩,⟨⟨⟨(R (R Z163 u8 8) u12 12),Z3649,(R (R Z163 u8 8) u12 12),(R (R Z163 u8 8) u12 12)⟩,⟨Z1354,(R (R Z5041 u12 12) u76 76),Z1354,Z1354⟩,⟨(R Z2082 u72 72),(R (R Z6626 u64 64) u128 128),(R Z2082 u72 72),(R Z2082 u72 72)⟩,(R u118 Z2774 118)⟩,⟨⟨Z469,Z3881,Z469,Z469⟩,⟨(R u93 Z1493 93),Z5939,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨Z2234,(R (R Z7008 u64 64) u128 128),Z2234,Z2234⟩,Z2975⟩,⟨⟨(R u80 Z813 80),(R (R Z4827 u8 8) u72 72),(R u80 Z813 80),(R u80 Z813 80)⟩,⟨Z1756,(R (R Z6165 u64 64) u128 128),Z1756,Z1756⟩,⟨(R u45 Z2337 45),(R (R Z7361 u64 64) u128 128),(R u45 Z2337 45),(R u45 Z2337 45)⟩,(R Z3077 u64 64)⟩,⟨⟨(R u118 Z1139 118),(R (R Z4930 u12 12) u76 76),(R u118 Z1139 118),(R u118 Z1139 118)⟩,⟨Z1868,Z6434,Z1868,Z1868⟩,⟨(R u113 Z2556 113),Z7733,(R u113 Z2556 113),(R u113 Z2556 113)⟩,Z3378⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z3465,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R Z1197 u88 88),(R (R Z4973 u12 12) u76 76),(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨Z1957,Z6522,Z1957,Z1957⟩,⟨(R u113 Z2614 113),(R (R Z7775 u64 64) u128 128),(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨(R Z268 u8 8),Z3735,(R Z268 u8 8),(R Z268 u8 8)⟩,⟨Z1394,Z5522,Z1394,Z1394⟩,⟨Z2164,Z6694,Z2164,Z2164⟩,Z2815⟩,⟨⟨Z531,(R (R (R (R Z4749 u8 8) u12 12) u72 72) u76 76),Z531,Z531⟩,⟨(R u93 Z1530 93),Z6050,(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨(R Z2268 u12 12),(R (R Z7094 u64 64) u128 128),(R Z2268 u12 12),(R Z2268 u12 12)⟩,Z2998⟩,⟨⟨(R Z934 u81 81),(R (R Z4858 u8 8) u72 72),(R Z934 u81 81),(R Z934 u81 81)⟩,⟨(R (R Z1817 u97 97) u103 103),Z6228,(R (R Z1817 u97 97) u103 103),(R (R Z1817 u97 97) u103 103)⟩,⟨(R u45 (R u39 Z2396 39) 45),Z7525,(R u45 (R u39 Z2396 39) 45),(R u45 (R u39 Z2396 39) 45)⟩,(R u45 (R u29 Z3124 29) 45)⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3546,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u93 Z1292 93),(R (R Z4993 u12 12) u76 76),(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨(R u39 Z1993 39),Z6560,(R u39 Z1993 39),(R u39 Z1993 39)⟩,⟨Z2662,(R (R Z7822 u64 64) u128 128),Z2662,Z2662⟩⟩,⟨⟨Z298,Z3795,Z298,Z298⟩,⟨Z1426,Z5598,Z1426,Z1426⟩,⟨Z2185,Z6803,Z2185,Z2185⟩,(R u24 Z2850 24)⟩,⟨⟨(R u45 (R u29 Z628 29) 45),(R (R Z4773 u8 8) u72 72),(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨(R u29 Z1568 29),Z6094,(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R u45 Z2297 45),Z7156,(R u45 Z2297 45),(R u45 Z2297 45)⟩,Z3033⟩,⟨⟨(R Z988 u81 81),(R (R Z4891 u8 8) u72 72),(R Z988 u81 81),(R Z988 u81 81)⟩,⟨Z1833,Z6284,Z1833,Z1833⟩,⟨(R u80 Z2470 80),(R (R Z7587 u64 64) u128 128),(R u80 Z2470 80),(R u80 Z2470 80)⟩,(R Z3235 u64 64)⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3618,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1337,(R (R Z5015 u12 12) u76 76),Z1337,Z1337⟩,⟨Z2044,Z6596,Z2044,Z2044⟩,(R u118 (R u113 Z2713 113) 118)⟩,⟨⟨(R u1 Z408 1),Z3860,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R u29 Z1473 29),Z5752,(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨Z2218,Z6863,Z2218,Z2218⟩,Z2942⟩,⟨⟨(R Z746 u16 16),(R (R Z4813 u8 8) u72 72),(R Z746 u16 16),(R Z746 u16 16)⟩,⟨Z1712,Z6138,Z1712,Z1712⟩,⟨(R u109 Z2323 109),(R (R Z7292 u64 64) u128 128),(R u109 Z2323 109),(R u109 Z2323 109)⟩,Z3052⟩,⟨⟨(R (R u84 Z1041 84) u88 88),(R (R Z4915 u12 12) u76 76),(R (R u84 Z1041 84) u88 88),(R (R u84 Z1041 84) u88 88)⟩,⟨Z1855,(R (R Z6400 u64 64) u128 128),Z1855,Z1855⟩,⟨(R u49 Z2525 49),Z7698,(R u49 Z2525 49),(R u49 Z2525 49)⟩,Z3335⟩⟩,⟨⟨⟨(R (R (R Z167 u8 8) u12 12) u20 20),Z3680,(R (R (R Z167 u8 8) u12 12) u20 20),(R (R (R Z167 u8 8) u12 12) u20 20)⟩,⟨Z1358,(R (R Z5051 u12 12) u76 76),Z1358,Z1358⟩,⟨(R Z2107 u33 33),Z6640,(R Z2107 u33 33),(R Z2107 u33 33)⟩,(R u118 Z2778 118)⟩,⟨⟨Z491,Z3885,Z491,Z491⟩,⟨(R u93 Z1497 93),Z5962,(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨Z2238,(R (R Z7033 u64 64) u128 128),Z2238,Z2238⟩,Z2982⟩,⟨⟨(R u80 (R Z826 u76 76) 80),(R (R Z4836 u8 8) u72 72),(R u80 (R Z826 u76 76) 80),(R u80 (R Z826 u76 76) 80)⟩,⟨(R Z1762 u97 97),Z6172,(R Z1762 u97 97),(R Z1762 u97 97)⟩,⟨(R u109 Z2357 109),Z7375,(R u109 Z2357 109),(R u109 Z2357 109)⟩,Z3082⟩,⟨⟨(R u24 Z1149 24),(R (R Z4936 u12 12) u76 76),(R u24 Z1149 24),(R u24 Z1149 24)⟩,⟨(R u45 (R u39 Z1873 39) 45),Z6442,(R u45 (R u39 Z1873 39) 45),(R u45 (R u39 Z1873 39) 45)⟩,⟨(R u49 Z2576 49),(R (R Z7740 u64 64) u128 128),(R u49 Z2576 49),(R u49 Z2576 49)⟩,Z3418⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3430,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R u24 Z1155 24),(R (R Z4959 u12 12) u76 76),(R u24 Z1155 24),(R u24 Z1155 24)⟩,⟨(R (R Z1920 u97 97) u103 103),Z6496,(R (R Z1920 u97 97) u103 103),(R (R Z1920 u97 97) u103 103)⟩,⟨(R u49 Z2587 49),Z7748,(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨(R u1 Z195 1),Z3706,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1369,(R (R Z5056 u12 12) u76 76),Z1369,Z1369⟩,⟨(R u109 Z2122 109),(R (R Z6650 u64 64) u128 128),(R u109 Z2122 109),(R u109 Z2122 109)⟩,(R u118 Z2783 118)⟩,⟨⟨Z504,(R (R (R (R Z4737 u8 8) u12 12) u72 72) u76 76),Z504,Z504⟩,⟨(R u29 Z1503 29),Z5998,(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨Z2243,Z7066,Z2243,Z2243⟩,Z2987⟩,⟨⟨(R (R Z904 u17 17) u20 20),(R (R Z4842 u8 8) u72 72),(R (R Z904 u17 17) u20 20),(R (R Z904 u17 17) u20 20)⟩,⟨Z1774,Z6194,Z1774,Z1774⟩,⟨(R u109 Z2362 109),Z7395,(R u109 Z2362 109),(R u109 Z2362 109)⟩,Z3093⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3493,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u24 Z1210 24),(R (R Z4979 u12 12) u76 76),(R u24 Z1210 24),(R u24 Z1210 24)⟩,⟨(R u118 Z1966 118),(R (R Z6532 u64 64) u128 128),(R u118 Z1966 118),(R u118 Z1966 118)⟩,⟨Z2628,(R (R Z7793 u64 64) u128 128),Z2628,Z2628⟩⟩,⟨⟨Z281,Z3758,Z281,Z281⟩,⟨Z1406,Z5531,Z1406,Z1406⟩,⟨Z2172,Z6704,Z2172,Z2172⟩,Z2828⟩,⟨⟨Z555,(R (R Z4757 u8 8) u72 72),Z555,Z555⟩,⟨(R u93 Z1535 93),Z6066,(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨Z2274,(R (R Z7136 u64 64) u128 128),Z2274,Z2274⟩,Z3009⟩,⟨⟨(R (R Z959 u17 17) u20 20),(R (R Z4866 u8 8) u72 72),(R (R Z959 u17 17) u20 20),(R (R Z959 u17 17) u20 20)⟩,⟨Z1822,Z6254,Z1822,Z1822⟩,⟨(R u109 Z2412 109),Z7536,(R u109 Z2412 109),(R u109 Z2412 109)⟩,(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3566,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1310,(R (R Z5000 u12 12) u76 76),Z1310,Z1310⟩,⟨(R u39 Z2001 39),Z6570,(R u39 Z2001 39),(R u39 Z2001 39)⟩,⟨(R u84 Z2667 84),(R (R Z7841 u64 64) u128 128),(R u84 Z2667 84),(R u84 Z2667 84)⟩⟩,⟨⟨(R u39 Z320 39),Z3823,(R u39 Z320 39),(R u39 Z320 39)⟩,⟨(R u84 Z1441 84),Z5615,(R u84 Z1441 84),(R u84 Z1441 84)⟩,⟨Z2197,Z6840,Z2197,Z2197⟩,Z2872⟩,⟨⟨(R u109 (R u93 Z664 93) 109),(R (R Z4781 u8 8) u72 72),(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u93 Z1583 93),Z6106,(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨(R u45 Z2312 45),(R (R Z7172 u64 64) u128 128),(R u45 Z2312 45),(R u45 Z2312 45)⟩,Z3041⟩,⟨⟨(R u84 Z1024 84),(R (R Z4901 u8 8) u72 72),(R u84 Z1024 84),(R u84 Z1024 84)⟩,⟨Z1838,Z6350,Z1838,Z1838⟩,⟨(R u49 Z2496 49),(R (R Z7611 u64 64) u128 128),(R u49 Z2496 49),(R u49 Z2496 49)⟩,(R Z3261 u128 128)⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3635,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1345,(R (R Z5025 u12 12) u76 76),Z1345,Z1345⟩,⟨Z2070,Z6606,Z2070,Z2070⟩,(R u118 Z2764 118)⟩,⟨⟨(R u65 Z441 65),Z3874,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u93 Z1486 93),Z5778,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨Z2224,(R (R Z6883 u64 64) u128 128),Z2224,Z2224⟩,Z2958⟩,⟨⟨(R u80 Z756 80),(R (R Z4819 u8 8) u72 72),(R u80 Z756 80),(R u80 Z756 80)⟩,⟨(R Z1735 u33 33),Z6148,(R Z1735 u33 33),(R Z1735 u33 33)⟩,⟨(R u45 Z2330 45),(R (R Z7331 u64 64) u128 128),(R u45 Z2330 45),(R u45 Z2330 45)⟩,Z3061⟩,⟨⟨(R u93 Z1082 93),(R (R Z4922 u12 12) u76 76),(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1860,Z6416,Z1860,Z1860⟩,⟨(R u118 (R u113 Z2549 113) 118),Z7716,(R u118 (R u113 Z2549 113) 118),(R u118 (R u113 Z2549 113) 118)⟩,Z3353⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3455,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1186,(R (R Z4965 u12 12) u76 76),Z1186,Z1186⟩,⟨(R Z1945 u54 54),Z6504,(R Z1945 u54 54),(R Z1945 u54 54)⟩,⟨(R u49 Z2591 49),(R (R Z7765 u64 64) u128 128),(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨(R u65 Z232 65),Z3719,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1383,Z5225,Z1383,Z1383⟩,⟨Z2147,Z6662,Z2147,Z2147⟩,Z2787⟩,⟨⟨(R Z508 u76 76),(R (R (R (R Z4741 u8 8) u12 12) u72 72) u76 76),(R Z508 u76 76),(R Z508 u76 76)⟩,⟨(R u29 Z1507 29),Z6018,(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨Z2248,Z7085,Z2248,Z2248⟩,Z2991⟩,⟨⟨(R u84 Z920 84),(R (R Z4848 u8 8) u72 72),(R u84 Z920 84),(R u84 Z920 84)⟩,⟨Z1800,Z6202,Z1800,Z1800⟩,⟨(R u45 Z2383 45),Z7494,(R u45 Z2383 45),(R u45 Z2383 45)⟩,(R Z3100 u128 128)⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3500,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u24 (R (R Z1227 u8 8) u20 20) 24),(R (R Z4984 u12 12) u76 76),(R u24 (R (R Z1227 u8 8) u20 20) 24),(R u24 (R (R Z1227 u8 8) u20 20) 24)⟩,⟨(R u39 Z1978 39),Z6540,(R u39 Z1978 39),(R u39 Z1978 39)⟩,⟨(R Z2651 u20 20),Z7800,(R Z2651 u20 20),(R Z2651 u20 20)⟩⟩,⟨⟨Z291,Z3763,Z291,Z291⟩,⟨Z1410,Z5548,Z1410,Z1410⟩,⟨Z2177,(R (R Z6712 u64 64) u128 128),Z2177,Z2177⟩,(R Z2836 u103 103)⟩,⟨⟨(R Z559 u76 76),(R (R Z4764 u8 8) u72 72),(R Z559 u76 76),(R Z559 u76 76)⟩,⟨(R u29 Z1555 29),Z6074,(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨Z2282,Z7143,Z2282,Z2282⟩,Z3023⟩,⟨⟨(R u84 Z969 84),(R (R Z4873 u8 8) u72 72),(R u84 Z969 84),(R u84 Z969 84)⟩,⟨Z1826,Z6262,Z1826,Z1826⟩,⟨Z2435,Z7546,Z2435,Z2435⟩,(R Z3181 u64 64)⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3585,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨Z1321,(R (R Z5005 u12 12) u76 76),Z1321,Z1321⟩,⟨(R u39 Z2032 39),Z6578,(R u39 Z2032 39),(R u39 Z2032 39)⟩,Z2671⟩,⟨⟨(R Z347 u72 72),Z3843,(R Z347 u72 72),(R Z347 u72 72)⟩,⟨(R u84 Z1448 84),Z5666,(R u84 Z1448 84),(R u84 Z1448 84)⟩,⟨Z2205,Z6848,Z2205,Z2205⟩,(R u49 Z2902 49)⟩,⟨⟨(R Z695 u16 16),(R (R Z4800 u8 8) u72 72),(R Z695 u16 16),(R Z695 u16 16)⟩,⟨(R u93 Z1593 93),Z6120,(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u109 Z2316 109),(R (R Z7256 u64 64) u128 128),(R u109 Z2316 109),(R u109 Z2316 109)⟩,Z3045⟩,⟨⟨(R u84 Z1031 84),(R (R Z4906 u12 12) u76 76),(R u84 Z1031 84),(R u84 Z1031 84)⟩,⟨Z1848,Z6368,Z1848,Z1848⟩,⟨(R u113 Z2508 113),(R (R Z7631 u64 64) u128 128),(R u113 Z2508 113),(R u113 Z2508 113)⟩,Z3319⟩⟩,⟨⟨⟨Z139,Z3642,Z139,Z139⟩,⟨Z1350,(R (R Z5038 u12 12) u76 76),Z1350,Z1350⟩,⟨(R (R Z2079 u72 72) u103 103),Z6620,(R (R Z2079 u72 72) u103 103),(R (R Z2079 u72 72) u103 103)⟩,(R u118 Z2771 118)⟩,⟨⟨Z455,Z3878,Z455,Z455⟩,⟨(R u93 Z1490 93),Z5879,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨Z2231,(R (R Z6958 u64 64) u128 128),Z2231,Z2231⟩,Z2967⟩,⟨⟨Z776,(R (R Z4824 u8 8) u72 72),Z776,Z776⟩,⟨Z1750,Z6160,Z1750,Z1750⟩,⟨(R u45 Z2334 45),Z7351,(R u45 Z2334 45),(R u45 Z2334 45)⟩,Z3068⟩,⟨⟨(R u24 Z1107 24),(R (R Z4926 u12 12) u76 76),(R u24 Z1107 24),(R u24 Z1107 24)⟩,⟨Z1865,Z6424,Z1865,Z1865⟩,⟨(R u118 (R u113 Z2553 113) 118),(R (R Z7729 u64 64) u128 128),(R u118 (R u113 Z2553 113) 118),(R u118 (R u113 Z2553 113) 118)⟩,Z3372⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u81 81) u97 97),Z3462,(R (R (R u65 Z34 65) u81 81) u97 97),(R (R (R u65 Z34 65) u81 81) u97 97)⟩,⟨Z1194,(R (R Z4969 u12 12) u76 76),Z1194,Z1194⟩,⟨(R u118 Z1953 118),Z6512,(R u118 Z1953 118),(R u118 Z1953 118)⟩,⟨(R u113 Z2605 113),Z7770,(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨Z255,Z3729,Z255,Z255⟩,⟨Z1391,Z5470,Z1391,Z1391⟩,⟨Z2156,(R (R Z6672 u64 64) u128 128),Z2156,Z2156⟩,(R u39 Z2797 39)⟩,⟨⟨Z512,(R (R (R (R Z4746 u8 8) u12 12) u72 72) u76 76),Z512,Z512⟩,⟨(R u93 Z1527 93),Z6034,(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨Z2259,Z7091,Z2259,Z2259⟩,Z2995⟩,⟨⟨(R u84 Z924 84),(R (R Z4855 u8 8) u72 72),(R u84 Z924 84),(R u84 Z924 84)⟩,⟨(R (R Z1813 u97 97) u103 103),Z6222,(R (R Z1813 u97 97) u103 103),(R (R Z1813 u97 97) u103 103)⟩,⟨(R u45 (R u39 Z2393 39) 45),Z7515,(R u45 (R u39 Z2393 39) 45),(R u45 (R u39 Z2393 39) 45)⟩,(R Z3104 u128 128)⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3506,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u93 Z1281 93),(R (R Z4990 u12 12) u76 76),(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨(R u39 Z1987 39),Z6554,(R u39 Z1987 39),(R u39 Z1987 39)⟩,⟨Z2659,(R (R Z7814 u64 64) u128 128),Z2659,Z2659⟩⟩,⟨⟨(R Z295 u72 72),Z3773,(R Z295 u72 72),(R Z295 u72 72)⟩,⟨Z1414,Z5588,Z1414,Z1414⟩,⟨Z2182,(R (R Z6778 u64 64) u128 128),Z2182,Z2182⟩,Z2840⟩,⟨⟨(R Z563 u76 76),(R (R Z4770 u8 8) u72 72),(R Z563 u76 76),(R Z563 u76 76)⟩,⟨(R u29 Z1565 29),Z6088,(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R Z2292 u76 76),(R (R Z7151 u64 64) u128 128),(R Z2292 u76 76),(R Z2292 u76 76)⟩,Z3030⟩,⟨⟨Z979,(R (R Z4886 u8 8) u72 72),Z979,Z979⟩,⟨Z1830,Z6272,Z1830,Z1830⟩,⟨(R (R Z2460 u16 16) u64 64),Z7553,(R (R Z2460 u16 16) u64 64),(R (R Z2460 u16 16) u64 64)⟩,(R Z3232 u64 64)⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3613,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨Z1330,(R (R Z5010 u12 12) u76 76),Z1330,Z1330⟩,⟨(R u39 Z2038 39),Z6590,(R u39 Z2038 39),(R u39 Z2038 39)⟩,Z2675⟩,⟨⟨(R (R Z351 u72 72) u103 103),Z3854,(R (R Z351 u72 72) u103 103),(R (R Z351 u72 72) u103 103)⟩,⟨(R u84 Z1457 84),Z5696,(R u84 Z1457 84),(R u84 Z1457 84)⟩,⟨Z2213,Z6856,Z2213,Z2213⟩,(R u113 Z2933 113)⟩,⟨⟨(R u80 Z712 80),(R (R Z4809 u8 8) u72 72),(R u80 Z712 80),(R u80 Z712 80)⟩,⟨(R (R Z1629 u16 16) u64 64),Z6132,(R (R Z1629 u16 16) u64 64),(R (R Z1629 u16 16) u64 64)⟩,⟨(R u109 Z2320 109),(R (R Z7277 u64 64) u128 128),(R u109 Z2320 109),(R u109 Z2320 109)⟩,Z3049⟩,⟨⟨(R (R u84 Z1038 84) u88 88),(R (R Z4911 u12 12) u76 76),(R (R u84 Z1038 84) u88 88),(R (R u84 Z1038 84) u88 88)⟩,⟨Z1852,Z6390,Z1852,Z1852⟩,⟨(R u113 (R (R Z2521 u81 81) u97 97) 113),Z7690,(R u113 (R (R Z2521 u81 81) u97 97) 113),(R u113 (R (R Z2521 u81 81) u97 97) 113)⟩,Z3328⟩⟩,⟨⟨⟨(R (R Z164 u8 8) u20 20),Z3651,(R (R Z164 u8 8) u20 20),(R (R Z164 u8 8) u20 20)⟩,⟨Z1355,(R (R Z5043 u12 12) u76 76),Z1355,Z1355⟩,⟨Z2083,(R (R Z6628 u64 64) u128 128),Z2083,Z2083⟩,(R u118 Z2775 118)⟩,⟨⟨Z478,Z3882,Z478,Z478⟩,⟨(R u93 Z1494 93),Z5947,(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨Z2235,Z7009,Z2235,Z2235⟩,Z2976⟩,⟨⟨(R u80 Z819 80),(R (R Z4831 u8 8) u72 72),(R u80 Z819 80),(R u80 Z819 80)⟩,⟨(R Z1759 u97 97),(R (R Z6166 u64 64) u128 128),(R Z1759 u97 97),(R Z1759 u97 97)⟩,⟨(R u45 Z2338 45),Z7362,(R u45 Z2338 45),(R u45 Z2338 45)⟩,(R Z3078 u64 64)⟩,⟨⟨(R u118 Z1140 118),(R (R Z4933 u12 12) u76 76),(R u118 Z1140 118),(R u118 Z1140 118)⟩,⟨Z1869,Z6436,Z1869,Z1869⟩,⟨(R u113 Z2557 113),Z7734,(R u113 Z2557 113),(R u113 Z2557 113)⟩,Z3382⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z3467,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R Z1198 u88 88),(R (R Z4975 u12 12) u76 76),(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨(R u118 Z1960 118),Z6524,(R u118 Z1960 118),(R u118 Z1960 118)⟩,⟨(R u113 Z2615 113),Z7776,(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨(R Z269 u8 8),Z3738,(R Z269 u8 8),(R Z269 u8 8)⟩,⟨Z1395,Z5526,Z1395,Z1395⟩,⟨Z2165,Z6696,Z2165,Z2165⟩,Z2817⟩,⟨⟨(R Z534 u12 12),(R (R (R (R Z4750 u8 8) u12 12) u72 72) u76 76),(R Z534 u12 12),(R Z534 u12 12)⟩,⟨(R u93 Z1531 93),Z6052,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨Z2269,(R (R Z7106 u64 64) u128 128),Z2269,Z2269⟩,Z2999⟩,⟨⟨Z936,(R (R Z4859 u8 8) u72 72),Z936,Z936⟩,⟨Z1818,(R (R Z6232 u64 64) u128 128),Z1818,Z1818⟩,⟨(R u45 (R u39 Z2397 39) 45),(R (R Z7530 u64 64) u128 128),(R u45 (R u39 Z2397 39) 45),(R u45 (R u39 Z2397 39) 45)⟩,(R u45 (R u29 Z3125 29) 45)⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3547,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u93 Z1293 93),(R (R Z4995 u12 12) u76 76),(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨(R u39 Z1995 39),Z6562,(R u39 Z1995 39),(R u39 Z1995 39)⟩,⟨(R u84 Z2663 84),(R (R Z7829 u64 64) u128 128),(R u84 Z2663 84),(R u84 Z2663 84)⟩⟩,⟨⟨(R Z299 u72 72),Z3797,(R Z299 u72 72),(R Z299 u72 72)⟩,⟨(R Z1435 u20 20),Z5610,(R Z1435 u20 20),(R Z1435 u20 20)⟩,⟨Z2186,(R (R Z6805 u64 64) u128 128),Z2186,Z2186⟩,(R u24 Z2859 24)⟩,⟨⟨(R u45 (R u29 Z634 29) 45),(R (R Z4774 u8 8) u72 72),(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨(R u29 Z1569 29),Z6096,(R u29 Z1569 29),(R u29 Z1569 29)⟩,⟨(R u45 Z2298 45),(R (R Z7157 u64 64) u128 128),(R u45 Z2298 45),(R u45 Z2298 45)⟩,Z3034⟩,⟨⟨(R u84 Z1017 84),(R (R Z4895 u8 8) u72 72),(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨Z1834,Z6286,Z1834,Z1834⟩,⟨(R u80 Z2474 80),(R (R Z7596 u64 64) u128 128),(R u80 Z2474 80),(R u80 Z2474 80)⟩,Z3237⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3619,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1341,(R (R Z5018 u12 12) u76 76),Z1341,Z1341⟩,⟨Z2047,(R (R Z6598 u64 64) u128 128),Z2047,Z2047⟩,(R u113 Z2719 113)⟩,⟨⟨(R u1 Z415 1),Z3861,(R u1 Z415 1),(R u1 Z415 1)⟩,⟨(R u29 Z1475 29),Z5768,(R u29 Z1475 29),(R u29 Z1475 29)⟩,⟨Z2219,(R (R Z6868 u64 64) u128 128),Z2219,Z2219⟩,Z2946⟩,⟨⟨(R Z747 u16 16),(R (R Z4814 u8 8) u72 72),(R Z747 u16 16),(R Z747 u16 16)⟩,⟨Z1723,Z6140,Z1723,Z1723⟩,⟨(R u109 Z2324 109),Z7311,(R u109 Z2324 109),(R u109 Z2324 109)⟩,Z3054⟩,⟨⟨(R u29 Z1044 29),(R (R Z4917 u12 12) u76 76),(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z1856,Z6408,Z1856,Z1856⟩,⟨(R u49 Z2526 49),Z7703,(R u49 Z2526 49),(R u49 Z2526 49)⟩,Z3337⟩⟩,⟨⟨⟨(R u84 Z177 84),Z3684,(R u84 Z177 84),(R u84 Z177 84)⟩,⟨Z1359,(R (R Z5052 u12 12) u76 76),Z1359,Z1359⟩,⟨(R u109 Z2110 109),Z6642,(R u109 Z2110 109),(R u109 Z2110 109)⟩,(R u118 Z2779 118)⟩,⟨⟨Z492,Z3886,Z492,Z492⟩,⟨(R u93 Z1498 93),Z5974,(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨Z2239,Z7039,Z2239,Z2239⟩,Z2983⟩,⟨⟨(R u80 (R Z827 u72 72) 80),(R (R Z4837 u8 8) u72 72),(R u80 (R Z827 u72 72) 80),(R u80 (R Z827 u72 72) 80)⟩,⟨(R Z1763 u97 97),Z6178,(R Z1763 u97 97),(R Z1763 u97 97)⟩,⟨(R u109 Z2358 109),(R (R Z7376 u64 64) u128 128),(R u109 Z2358 109),(R u109 Z2358 109)⟩,Z3086⟩,⟨⟨(R u24 Z1151 24),(R (R Z4952 u12 12) u76 76),(R u24 Z1151 24),(R u24 Z1151 24)⟩,⟨(R u45 Z1879 45),Z6444,(R u45 Z1879 45),(R u45 Z1879 45)⟩,⟨(R u49 Z2577 49),Z7741,(R u49 Z2577 49),(R u49 Z2577 49)⟩,Z3420⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R u1 Z18 1) u17 17) u33 33),Z3451,(R (R (R u1 Z18 1) u17 17) u33 33),(R (R (R u1 Z18 1) u17 17) u33 33)⟩,⟨(R u24 Z1157 24),(R (R Z4960 u12 12) u76 76),(R u24 Z1157 24),(R u24 Z1157 24)⟩,⟨Z1924,Z6498,Z1924,Z1924⟩,⟨(R u49 Z2588 49),Z7751,(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨(R u65 Z221 65),Z3710,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1370,Z5105,Z1370,Z1370⟩,⟨(R u109 Z2128 109),(R (R Z6652 u64 64) u128 128),(R u109 Z2128 109),(R u109 Z2128 109)⟩,(R u118 Z2784 118)⟩,⟨⟨Z505,(R (R (R (R Z4738 u8 8) u12 12) u72 72) u76 76),Z505,Z505⟩,⟨(R u29 Z1504 29),Z6002,(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨Z2244,(R (R Z7067 u64 64) u128 128),Z2244,Z2244⟩,Z2988⟩,⟨⟨(R (R Z906 u17 17) u20 20),(R (R Z4845 u8 8) u72 72),(R (R Z906 u17 17) u20 20),(R (R Z906 u17 17) u20 20)⟩,⟨(R u39 Z1782 39),Z6196,(R u39 Z1782 39),(R u39 Z1782 39)⟩,⟨(R u109 Z2363 109),(R (R Z7396 u64 64) u128 128),(R u109 Z2363 109),(R u109 Z2363 109)⟩,Z3094⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3495,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u24 Z1216 24),(R (R Z4980 u12 12) u76 76),(R u24 Z1216 24),(R u24 Z1216 24)⟩,⟨(R u118 Z1967 118),Z6534,(R u118 Z1967 118),(R u118 Z1967 118)⟩,⟨Z2645,(R (R Z7795 u64 64) u128 128),Z2645,Z2645⟩⟩,⟨⟨Z282,Z3759,Z282,Z282⟩,⟨Z1407,Z5542,Z1407,Z1407⟩,⟨Z2174,(R (R Z6706 u64 64) u128 128),Z2174,Z2174⟩,Z2831⟩,⟨⟨Z556,(R (R Z4758 u8 8) u72 72),Z556,Z556⟩,⟨(R u93 Z1536 93),Z6068,(R u93 Z1536 93),(R u93 Z1536 93)⟩,⟨Z2276,Z7137,Z2276,Z2276⟩,Z3012⟩,⟨⟨(R (R Z960 u17 17) u20 20),(R (R Z4867 u8 8) u72 72),(R (R Z960 u17 17) u20 20),(R (R Z960 u17 17) u20 20)⟩,⟨Z1823,Z6256,Z1823,Z1823⟩,⟨(R u109 Z2420 109),Z7537,(R u109 Z2420 109),(R u109 Z2420 109)⟩,Z3158⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3575,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z1311,(R (R Z5001 u12 12) u76 76),Z1311,Z1311⟩,⟨(R u39 Z2003 39),Z6572,(R u39 Z2003 39),(R u39 Z2003 39)⟩,⟨Z2668,(R (R Z7842 u64 64) u128 128),Z2668,Z2668⟩⟩,⟨⟨(R Z321 u8 8),Z3826,(R Z321 u8 8),(R Z321 u8 8)⟩,⟨Z1443,Z5652,Z1443,Z1443⟩,⟨Z2198,Z6841,Z2198,Z2198⟩,(R u118 Z2878 118)⟩,⟨⟨Z671,(R (R Z4782 u8 8) u72 72),Z671,Z671⟩,⟨(R u93 Z1590 93),Z6108,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u109 Z2313 109),(R (R Z7187 u64 64) u128 128),(R u109 Z2313 109),(R u109 Z2313 109)⟩,Z3042⟩,⟨⟨(R u84 Z1025 84),(R (R Z4902 u8 8) u72 72),(R u84 Z1025 84),(R u84 Z1025 84)⟩,⟨Z1845,Z6358,Z1845,Z1845⟩,⟨(R u49 (R (R Z2505 u17 17) u33 33) 49),(R (R Z7617 u64 64) u128 128),(R u49 (R (R Z2505 u17 17) u33 33) 49),(R u49 (R (R Z2505 u17 17) u33 33) 49)⟩,Z3263⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3637,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1347,(R (R Z5027 u12 12) u76 76),Z1347,Z1347⟩,⟨Z2073,Z6614,Z2073,Z2073⟩,(R u118 Z2768 118)⟩,⟨⟨(R u65 Z446 65),Z3875,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u93 Z1487 93),Z5783,(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨Z2225,(R (R Z6931 u64 64) u128 128),Z2225,Z2225⟩,Z2959⟩,⟨⟨(R u80 Z757 80),(R (R Z4820 u8 8) u72 72),(R u80 Z757 80),(R u80 Z757 80)⟩,⟨(R Z1736 u33 33),Z6154,(R Z1736 u33 33),(R Z1736 u33 33)⟩,⟨(R u45 Z2331 45),Z7344,(R u45 Z2331 45),(R u45 Z2331 45)⟩,Z3062⟩,⟨⟨(R u93 Z1083 93),(R (R Z4923 u12 12) u76 76),(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z1861,Z6418,Z1861,Z1861⟩,⟨(R u113 Z2550 113),(R (R Z7717 u64 64) u128 128),(R u113 Z2550 113),(R u113 Z2550 113)⟩,Z3355⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3456,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1187,(R (R Z4966 u12 12) u76 76),Z1187,Z1187⟩,⟨(R Z1948 u54 54),Z6506,(R Z1948 u54 54),(R Z1948 u54 54)⟩,⟨(R u113 Z2602 113),(R (R Z7767 u64 64) u128 128),(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨(R u65 Z233 65),Z3722,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1388,Z5421,Z1388,Z1388⟩,⟨Z2150,Z6666,Z2150,Z2150⟩,Z2789⟩,⟨⟨(R Z509 u76 76),(R (R (R (R Z4742 u8 8) u12 12) u72 72) u76 76),(R Z509 u76 76),(R Z509 u76 76)⟩,⟨(R u29 Z1508 29),(R (R Z6026 u64 64) u128 128),(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨Z2250,Z7086,Z2250,Z2250⟩,Z2992⟩,⟨⟨(R u84 Z921 84),(R (R Z4849 u8 8) u72 72),(R u84 Z921 84),(R u84 Z921 84)⟩,⟨Z1801,Z6210,Z1801,Z1801⟩,⟨(R u45 (R u39 Z2384 39) 45),Z7497,(R u45 (R u39 Z2384 39) 45),(R u45 (R u39 Z2384 39) 45)⟩,(R Z3101 u128 128)⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3501,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1254,(R (R Z4987 u12 12) u76 76),Z1254,Z1254⟩,⟨(R u39 Z1982 39),Z6542,(R u39 Z1982 39),(R u39 Z1982 39)⟩,⟨(R Z2652 u20 20),Z7801,(R Z2652 u20 20),(R Z2652 u20 20)⟩⟩,⟨⟨Z292,Z3764,Z292,Z292⟩,⟨Z1411,Z5550,Z1411,Z1411⟩,⟨Z2178,Z6744,Z2178,Z2178⟩,(R Z2837 u103 103)⟩,⟨⟨(R Z560 u76 76),(R (R Z4765 u8 8) u72 72),(R Z560 u76 76),(R Z560 u76 76)⟩,⟨(R u29 Z1556 29),Z6076,(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨Z2285,(R (R Z7144 u64 64) u128 128),Z2285,Z2285⟩,Z3026⟩,⟨⟨(R u84 Z970 84),(R (R Z4874 u8 8) u72 72),(R u84 Z970 84),(R u84 Z970 84)⟩,⟨Z1827,Z6266,Z1827,Z1827⟩,⟨(R Z2456 u64 64),Z7548,(R Z2456 u64 64),(R Z2456 u64 64)⟩,(R (R Z3182 u54 54) u64 64)⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3589,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1322,(R (R Z5006 u12 12) u76 76),Z1322,Z1322⟩,⟨(R u39 Z2033 39),Z6580,(R u39 Z2033 39),(R u39 Z2033 39)⟩,(R u84 Z2672 84)⟩,⟨⟨(R (R Z348 u72 72) u103 103),Z3847,(R (R Z348 u72 72) u103 103),(R (R Z348 u72 72) u103 103)⟩,⟨(R u84 Z1450 84),Z5669,(R u84 Z1450 84),(R u84 Z1450 84)⟩,⟨Z2209,Z6849,Z2209,Z2209⟩,(R u113 Z2921 113)⟩,⟨⟨Z696,(R (R Z4802 u8 8) u72 72),Z696,Z696⟩,⟨(R u93 Z1594 93),Z6126,(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R u109 Z2317 109),(R (R Z7264 u64 64) u128 128),(R u109 Z2317 109),(R u109 Z2317 109)⟩,Z3046⟩,⟨⟨(R u84 Z1035 84),(R (R Z4907 u12 12) u76 76),(R u84 Z1035 84),(R u84 Z1035 84)⟩,⟨Z1849,Z6374,Z1849,Z1849⟩,⟨(R u113 Z2511 113),(R (R Z7632 u64 64) u128 128),(R u113 Z2511 113),(R u113 Z2511 113)⟩,Z3320⟩⟩,⟨⟨⟨Z141,Z3644,Z141,Z141⟩,⟨Z1351,(R (R Z5039 u12 12) u76 76),Z1351,Z1351⟩,⟨(R (R Z2080 u72 72) u103 103),Z6622,(R (R Z2080 u72 72) u103 103),(R (R Z2080 u72 72) u103 103)⟩,(R u118 Z2772 118)⟩,⟨⟨Z459,Z3879,Z459,Z459⟩,⟨(R u93 Z1491 93),Z5883,(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨Z2232,(R (R Z6991 u64 64) u128 128),Z2232,Z2232⟩,Z2970⟩,⟨⟨(R u80 Z806 80),(R (R Z4825 u8 8) u72 72),(R u80 Z806 80),(R u80 Z806 80)⟩,⟨Z1751,Z6162,Z1751,Z1751⟩,⟨(R u45 Z2335 45),(R (R Z7352 u64 64) u128 128),(R u45 Z2335 45),(R u45 Z2335 45)⟩,Z3072⟩,⟨⟨(R Z1120 u54 54),(R (R Z4927 u12 12) u76 76),(R Z1120 u54 54),(R Z1120 u54 54)⟩,⟨Z1866,Z6426,Z1866,Z1866⟩,⟨(R u118 (R u113 Z2554 113) 118),(R (R Z7731 u64 64) u128 128),(R u118 (R u113 Z2554 113) 118),(R u118 (R u113 Z2554 113) 118)⟩,Z3373⟩⟩⟩,⟨⟨⟨⟨Z35,Z3463,Z35,Z35⟩,⟨(R Z1195 u88 88),(R (R Z4970 u12 12) u76 76),(R Z1195 u88 88),(R Z1195 u88 88)⟩,⟨Z1954,Z6518,Z1954,Z1954⟩,⟨(R u113 Z2612 113),Z7773,(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨Z265,Z3732,Z265,Z265⟩,⟨Z1392,Z5492,Z1392,Z1392⟩,⟨Z2157,Z6690,Z2157,Z2157⟩,(R u39 Z2801 39)⟩,⟨⟨Z524,(R (R (R (R Z4747 u8 8) u12 12) u72 72) u76 76),Z524,Z524⟩,⟨(R u93 Z1528 93),Z6038,(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R Z2265 u12 12),Z7092,(R Z2265 u12 12),(R Z2265 u12 12)⟩,Z2996⟩,⟨⟨Z926,(R (R Z4856 u8 8) u72 72),Z926,Z926⟩,⟨(R (R Z1814 u97 97) u103 103),Z6224,(R (R Z1814 u97 97) u103 103),(R (R Z1814 u97 97) u103 103)⟩,⟨(R u45 Z2394 45),(R (R Z7521 u64 64) u128 128),(R u45 Z2394 45),(R u45 Z2394 45)⟩,(R u45 (R u29 Z3115 29) 45)⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3531,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u93 Z1286 93),(R (R Z4991 u12 12) u76 76),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R u39 Z1989 39),Z6556,(R u39 Z1989 39),(R u39 Z1989 39)⟩,⟨Z2660,(R (R Z7816 u64 64) u128 128),Z2660,Z2660⟩⟩,⟨⟨(R Z296 u72 72),Z3793,(R Z296 u72 72),(R Z296 u72 72)⟩,⟨Z1417,Z5592,Z1417,Z1417⟩,⟨Z2183,Z6795,Z2183,Z2183⟩,Z2846⟩,⟨⟨Z564,(R (R Z4771 u8 8) u72 72),Z564,Z564⟩,⟨(R u29 Z1566 29),Z6090,(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R Z2293 u76 76),Z7152,(R Z2293 u76 76),(R Z2293 u76 76)⟩,Z3031⟩,⟨⟨Z980,(R (R Z4887 u8 8) u72 72),Z980,Z980⟩,⟨Z1831,Z6278,Z1831,Z1831⟩,⟨(R (R Z2461 u16 16) u64 64),(R (R Z7556 u64 64) u128 128),(R (R Z2461 u16 16) u64 64),(R (R Z2461 u16 16) u64 64)⟩,(R Z3233 u64 64)⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3614,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1335,(R (R Z5011 u12 12) u76 76),Z1335,Z1335⟩,⟨Z2041,Z6592,Z2041,Z2041⟩,(R Z2705 u54 54)⟩,⟨⟨(R Z352 u103 103),Z3855,(R Z352 u103 103),(R Z352 u103 103)⟩,⟨(R Z1462 u76 76),Z5714,(R Z1462 u76 76),(R Z1462 u76 76)⟩,⟨Z2214,Z6857,Z2214,Z2214⟩,(R u113 Z2934 113)⟩,⟨⟨Z722,(R (R Z4810 u8 8) u72 72),Z722,Z722⟩,⟨(R u80 Z1638 80),Z6134,(R u80 Z1638 80),(R u80 Z1638 80)⟩,⟨(R u109 Z2321 109),(R (R Z7282 u64 64) u128 128),(R u109 Z2321 109),(R u109 Z2321 109)⟩,Z3050⟩,⟨⟨(R u84 Z1039 84),(R (R Z4912 u12 12) u76 76),(R u84 Z1039 84),(R u84 Z1039 84)⟩,⟨Z1853,Z6394,Z1853,Z1853⟩,⟨Z2522,(R (R Z7696 u64 64) u128 128),Z2522,Z2522⟩,Z3331⟩⟩,⟨⟨⟨(R (R Z165 u12 12) u20 20),Z3672,(R (R Z165 u12 12) u20 20),(R (R Z165 u12 12) u20 20)⟩,⟨Z1356,(R (R Z5044 u12 12) u76 76),Z1356,Z1356⟩,⟨(R u45 Z2084 45),Z6630,(R u45 Z2084 45),(R u45 Z2084 45)⟩,(R u118 Z2776 118)⟩,⟨⟨(R Z480 u12 12),Z3883,(R Z480 u12 12),(R Z480 u12 12)⟩,⟨(R u93 Z1495 93),Z5954,(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨Z2236,(R (R Z7015 u64 64) u128 128),Z2236,Z2236⟩,Z2978⟩,⟨⟨(R u80 (R (R Z824 u72 72) u76 76) 80),(R (R Z4834 u8 8) u72 72),(R u80 (R (R Z824 u72 72) u76 76) 80),(R u80 (R (R Z824 u72 72) u76 76) 80)⟩,⟨(R Z1760 u97 97),(R (R Z6167 u64 64) u128 128),(R Z1760 u97 97),(R Z1760 u97 97)⟩,⟨(R u45 Z2339 45),(R (R Z7369 u64 64) u128 128),(R u45 Z2339 45),(R u45 Z2339 45)⟩,Z3080⟩,⟨⟨(R Z1142 u88 88),(R (R Z4934 u12 12) u76 76),(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨Z1870,Z6438,Z1870,Z1870⟩,⟨(R u113 Z2558 113),Z7735,(R u113 Z2558 113),(R u113 Z2558 113)⟩,Z3385⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z3488,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R Z1199 u88 88),(R (R Z4976 u12 12) u76 76),(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨Z1961,Z6526,Z1961,Z1961⟩,⟨(R u113 Z2616 113),Z7779,(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨(R Z270 u8 8),Z3739,(R Z270 u8 8),(R Z270 u8 8)⟩,⟨Z1396,Z5527,Z1396,Z1396⟩,⟨Z2166,(R (R Z6698 u64 64) u128 128),Z2166,Z2166⟩,Z2818⟩,⟨⟨(R Z536 u12 12),(R (R Z4754 u8 8) u72 72),(R Z536 u12 12),(R Z536 u12 12)⟩,⟨(R u93 Z1532 93),Z6058,(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨Z2270,(R (R Z7127 u64 64) u128 128),Z2270,Z2270⟩,Z3000⟩,⟨⟨Z953,(R (R Z4861 u8 8) u72 72),Z953,Z953⟩,⟨Z1819,Z6242,Z1819,Z1819⟩,⟨(R u45 Z2398 45),Z7532,(R u45 Z2398 45),(R u45 Z2398 45)⟩,(R u109 (R u93 Z3141 93) 109)⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3550,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u93 Z1299 93),(R (R Z4996 u12 12) u76 76),(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨(R u39 Z1996 39),Z6564,(R u39 Z1996 39),(R u39 Z1996 39)⟩,⟨(R u84 Z2664 84),(R (R Z7831 u64 64) u128 128),(R u84 Z2664 84),(R u84 Z2664 84)⟩⟩,⟨⟨Z300,Z3799,Z300,Z300⟩,⟨(R (R Z1437 u12 12) u20 20),Z5611,(R (R Z1437 u12 12) u20 20),(R (R Z1437 u12 12) u20 20)⟩,⟨Z2187,(R (R Z6817 u64 64) u128 128),Z2187,Z2187⟩,(R (R Z2861 u54 54) u64 64)⟩,⟨⟨(R u109 (R u93 Z654 93) 109),(R (R Z4775 u8 8) u72 72),(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨(R u93 Z1580 93),(R (R Z6098 u64 64) u128 128),(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u45 Z2299 45),(R (R Z7162 u64 64) u128 128),(R u45 Z2299 45),(R u45 Z2299 45)⟩,Z3035⟩,⟨⟨(R u84 Z1018 84),(R (R Z4898 u8 8) u72 72),(R u84 Z1018 84),(R u84 Z1018 84)⟩,⟨Z1835,Z6288,Z1835,Z1835⟩,⟨(R u80 Z2479 80),Z7599,(R u80 Z2479 80),(R u80 Z2479 80)⟩,(R Z3258 u128 128)⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3620,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1342,(R (R Z5019 u12 12) u76 76),Z1342,Z1342⟩,⟨(R Z2056 u8 8),(R (R Z6600 u64 64) u128 128),(R Z2056 u8 8),(R Z2056 u8 8)⟩,(R u113 Z2720 113)⟩,⟨⟨(R u1 Z420 1),Z3866,(R u1 Z420 1),(R u1 Z420 1)⟩,⟨(R u29 Z1483 29),Z5772,(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨Z2220,(R (R Z6873 u64 64) u128 128),Z2220,Z2220⟩,Z2947⟩,⟨⟨(R Z748 u16 16),(R (R Z4815 u8 8) u72 72),(R Z748 u16 16),(R Z748 u16 16)⟩,⟨Z1729,Z6142,Z1729,Z1729⟩,⟨(R u109 Z2325 109),Z7313,(R u109 Z2325 109),(R u109 Z2325 109)⟩,Z3055⟩,⟨⟨(R u93 Z1070 93),(R (R Z4918 u12 12) u76 76),(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1857,Z6410,Z1857,Z1857⟩,⟨(R u49 Z2530 49),(R (R Z7704 u64 64) u128 128),(R u49 Z2530 49),(R u49 Z2530 49)⟩,Z3339⟩⟩,⟨⟨⟨(R u84 Z183 84),Z3690,(R u84 Z183 84),(R u84 Z183 84)⟩,⟨Z1360,(R (R Z5053 u12 12) u76 76),Z1360,Z1360⟩,⟨(R u109 Z2115 109),Z6644,(R u109 Z2115 109),(R u109 Z2115 109)⟩,(R u118 Z2780 118)⟩,⟨⟨Z495,(R (R (R (R Z4733 u8 8) u12 12) u72 72) u76 76),Z495,Z495⟩,⟨(R u93 Z1499 93),Z5978,(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨Z2240,Z7054,Z2240,Z2240⟩,Z2984⟩,⟨⟨(R u80 (R (R Z828 u72 72) u76 76) 80),(R (R Z4838 u8 8) u72 72),(R u80 (R (R Z828 u72 72) u76 76) 80),(R u80 (R (R Z828 u72 72) u76 76) 80)⟩,⟨Z1765,Z6182,Z1765,Z1765⟩,⟨(R u109 Z2359 109),(R (R Z7382 u64 64) u128 128),(R u109 Z2359 109),(R u109 Z2359 109)⟩,Z3087⟩,⟨⟨(R u24 Z1152 24),(R (R Z4953 u12 12) u76 76),(R u24 Z1152 24),(R u24 Z1152 24)⟩,⟨(R u45 (R u39 Z1886 39) 45),(R (R Z6446 u64 64) u128 128),(R u45 (R u39 Z1886 39) 45),(R u45 (R u39 Z1886 39) 45)⟩,⟨(R u49 Z2578 49),Z7742,(R u49 Z2578 49),(R u49 Z2578 49)⟩,Z3422⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p34030 ok34030)
