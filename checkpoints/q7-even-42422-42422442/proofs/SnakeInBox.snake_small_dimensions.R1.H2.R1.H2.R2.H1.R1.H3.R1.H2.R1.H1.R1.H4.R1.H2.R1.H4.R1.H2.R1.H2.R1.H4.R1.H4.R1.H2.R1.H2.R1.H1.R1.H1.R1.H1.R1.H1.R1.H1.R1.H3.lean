import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1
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
private def s38107 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3350935) (lf 1062957271447273520) (lf 90117)) (node (lf 10551960982613777399830) (lf 8855256897381701435422) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 4094074909) (lf 1269840) (lf 4094074909) (lf 4094074909)) (node (lf 7852564549) (lf 8781541969884674048014) (lf 7852564549) (lf 7852564549))) (node (node (lf 11476787339) (lf 3375485) (lf 1071986461069115472) (lf 11476787339)) (node (lf 1417261) (lf 7896026214343152943150) (lf 1417261) (lf 1417261)) (node (lf 126458200121478) (lf 1044936279022436408) (lf 126458200121478) (lf 126458200121478)) (node (lf 1135039063399366828) (lf 7305658333195195957270) (lf 1135039063399366828) (lf 1135039063399366828))) (node (node (lf 79724123619464) (lf 7822284257551779889168) (lf 79724123619464) (lf 79724123619464)) (node (lf 62126769446957) (lf 123158187999296) (lf 62126769446957) (lf 62126769446957)) (node (lf 9003002018649834406036) (lf 91268592222216) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 139104664576181) (lf 16375513136) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 100615985488019) (lf 94568469331996) (lf 100615985488019) (lf 100615985488019)) (node (lf 105015777091751) (lf 1130504670935449612) (lf 105015777091751) (lf 105015777091751)) (node (lf 1728667) (lf 107761535320076) (lf 1728667) (lf 1728667)) (node (lf 3162371) (lf 9445480653445977653284) (lf 3162371) (lf 3162371)))) (node (node (node (lf 78582687194285503361908741) (lf 3260743) (lf 1153040260453302320) (lf 78582687194285503361908741)) (node (lf 99517413499013) (lf 123155906297886) (lf 99517413499013) (lf 99517413499013)) (node (lf 4362592311) (lf 891802896575283236) (lf 4362592311) (lf 4362592311)) (node (lf 7986864231) (lf 108861583835156) (lf 7986864231) (lf 7986864231))) (node (node (lf 95118293049483) (lf 7084234350616960499728) (lf 95118293049483) (lf 95118293049483)) (node (lf 130304812884133) (lf 8855401021365870575662) (lf 130304812884133) (lf 130304812884133)) (node (lf 127557845942408) (lf 1130537660042870852) (lf 127557845942408) (lf 127557845942408)) (node (lf 62129856946281) (lf 9076626829067826954262) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 46731190509587) (lf 7084252369413516525592) (lf 46731190509587) (lf 46731190509587)) (node (lf 1482805) (lf 117661971955796) (lf 1482805) (lf 1482805)) (node (lf 135804250415255) (lf 7969732104954111623176) (lf 135804250415255) (lf 135804250415255)) (node (lf 135805189939383) (lf 127556503011396) (lf 135805189939383) (lf 135805189939383))) (node (node (lf 48929945346069) (lf 100066027552796) (lf 48929945346069) (lf 48929945346069)) (node (lf 1515577) (lf 747682759824424974) (lf 1515577) (lf 1515577)) (node (lf 16980386013) (lf 76971183046668) (lf 16980386013) (lf 16980386013)) (node (lf 3211529) (lf 7969885242734605287460) (lf 3211529) (lf 3211529)))) (node (node (node (lf 2617368583) (lf 3277145) (lf 9002893914660080746552) (lf 2617368583)) (node (lf 1035927981531652230) (lf 7084369473998944649260) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 864796144030826654) (lf 1130522264866586662) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 16175145191) (lf 828743700665794580) (lf 16175145191) (lf 16175145191))) (node (node (lf 9961448974183116652550) (lf 6420178585559972954128) (lf 9961448974183116652550) (lf 9961448974183116652550)) (node (lf 61026049777679) (lf 116560312827956) (lf 61026049777679) (lf 61026049777679)) (node (lf 7584096337) (lf 1130534363923857512) (lf 7584096337) (lf 7584096337)) (node (lf 70926084153393) (lf 11006246948) (lf 70926084153393) (lf 70926084153393))) (node (node (lf 117108525703317) (lf 98966247473176) (lf 117108525703317) (lf 117108525703317)) (node (lf 134702591025331) (lf 698140414741495816) (lf 134702591025331) (lf 134702591025331)) (node (lf 53332287332377) (lf 828737101985349640) (lf 53332287332377) (lf 53332287332377)) (node (lf 141304224719037) (lf 15838576720) (lf 141304224719037) (lf 141304224719037))) (node (node (lf 101715094462601) (lf 7896161312436369653788) (lf 101715094462601) (lf 101715094462601)) (node (lf 105565532897460) (lf 85222083657748) (lf 105565532897460) (lf 105565532897460)) (node (lf 1843297) (lf 8707836057283482812428) (lf 1843297) (lf 1843297)) (node (lf 3375389) (lf 1098969576328527910) (lf 3375389) (lf 3375389)))) (node (node (node (lf 1677860873) (lf 3309929) (lf 972885277557784644) (lf 1677860873)) (node (lf 7046733833) (lf 8265096202707324796972) (lf 7046733833) (lf 7046733833)) (node (lf 1613893) (lf 16844980272) (lf 1613893) (lf 1613893)) (node (lf 68727060930605) (lf 108861718052886) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 9346855575561) (lf 6715398548333900709904) (lf 9346855575561) (lf 9346855575561)) (node (lf 1071961176664227982) (lf 117659958689846) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 64327403610133) (lf 5534689829625983565832) (lf 64327403610133) (lf 64327403610133)) (node (lf 7986896947) (lf 11140726822) (lf 7986896947) (lf 7986896947))) (node (node (lf 30238650343447) (lf 6346391615862070296604) (lf 30238650343447) (lf 30238650343447)) (node (lf 9002839869819446395028) (lf 1130531058946473992) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 761931) (lf 1071931485487497224) (lf 761931) (lf 761931)) (node (lf 8657969217) (lf 130857722298476) (lf 8657969217) (lf 8657969217))) (node (node (lf 1269907) (lf 8264916051025648255006) (lf 1269907) (lf 1269907)) (node (lf 1564851) (lf 137998776270870) (lf 1564851) (lf 1564851)) (node (lf 140752589668568) (lf 134149948997646) (lf 140752589668568) (lf 140752589668568)) (node (lf 3195179) (lf 9003056034351061729318) (lf 3195179) (lf 3195179))))) (node (node (node (node (lf 1204357) (lf 3473729) (lf 1062958370958917680) (lf 1204357)) (node (lf 855771350710796430) (lf 7822284265248361283614) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 8389107741) (lf 16846225512) (lf 8389107741) (lf 8389107741)) (node (lf 15638241477) (lf 9445705821332718682126) (lf 15638241477) (lf 15638241477))) (node (node (lf 1155085) (lf 3473789) (lf 9076897081329353392216) (lf 1155085)) (node (lf 59926672416781) (lf 105564793733166) (lf 59926672416781) (lf 59926672416781)) (node (lf 15638143175) (lf 1107986673805738040) (lf 15638143175) (lf 15638143175)) (node (lf 7449960495) (lf 828744798566744086) (lf 7449960495) (lf 7449960495))) (node (node (lf 9731932296) (lf 117657408552976) (lf 9731932296) (lf 9731932296)) (node (lf 7583703057) (lf 131955623329876) (lf 7583703057) (lf 7583703057)) (node (lf 1761367) (lf 108860778528776) (lf 1761367) (lf 1761367)) (node (lf 139104664330421) (lf 108863999754296) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 118208171532423) (lf 7822203199355556839452) (lf 118208171532423) (lf 118208171532423)) (node (lf 135802102669479) (lf 1130512367516958732) (lf 135802102669479) (lf 135802102669479)) (node (lf 1810525) (lf 129751768203276) (lf 1810525) (lf 1810525)) (node (lf 3260675) (lf 1044925280483147812) (lf 3260675) (lf 3260675)))) (node (node (node (lf 13221568645) (lf 3457357) (lf 1153049056546455600) (lf 13221568645)) (node (lf 125355869642884) (lf 7084333445201925619756) (lf 125355869642884) (lf 125355869642884)) (node (lf 4228309039) (lf 1153011674963247140) (lf 4228309039) (lf 4228309039)) (node (lf 16040927463) (lf 129752305074196) (lf 16040927463) (lf 16040927463))) (node (node (lf 95118293049477) (lf 9297843639466133225488) (lf 95118293049477) (lf 95118293049477)) (node (lf 1062952877763674276) (lf 9298239972726016966702) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 5436432453) (lf 1130531063107223622) (lf 5436432453) (lf 5436432453)) (node (lf 62129856913489) (lf 9076689879462610255894) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 46731190509573) (lf 86871619387416) (lf 46731190509573) (lf 46731190509573)) (node (lf 64324987412501) (lf 9298239993616737894484) (lf 64324987412501) (lf 64324987412501)) (node (lf 135804653068487) (lf 9002749773083725561864) (lf 135804653068487) (lf 135804653068487)) (node (lf 1112522164304265398) (lf 135253084520516) (lf 1112522164304265398) (lf 1112522164304265398))) (node (node (lf 31337759285257) (lf 9297978754052024352796) (lf 31337759285257) (lf 31337759285257)) (node (lf 4362543159) (lf 1130511268139532302) (lf 4362543159) (lf 4362543159)) (node (lf 16980353181) (lf 7231952416195958210572) (lf 16980353181) (lf 16980353181)) (node (lf 3408145) (lf 9076770951952484466724) (lf 3408145) (lf 3408145)))) (node (node (node (lf 9597689991) (lf 3318163) (lf 1044936275599687736) (lf 9597689991)) (node (lf 7046750245) (lf 9297978762848117375020) (lf 7046750245) (lf 7046750245)) (node (lf 11806492703664705601592) (lf 1071947981182058534) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 7449960523) (lf 9002893894868871446548) (lf 7449960523) (lf 7449960523))) (node (node (lf 87420906365063) (lf 8855148803294062952464) (lf 87420906365063) (lf 87420906365063)) (node (lf 91277957943850287122137102) (lf 123157382692916) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 1513271053890756624) (lf 1130534364192292972) (lf 1513271053890756624) (lf 1513271053890756624)) (node (lf 111225898279994892218925104) (lf 11006509092) (lf 111225898279994892218925104) (lf 111225898279994892218925104))) (node (node (lf 99516339626117) (lf 7822284261949826400280) (lf 99516339626117) (lf 99516339626117)) (node (lf 103916265447589) (lf 1130494775062216712) (lf 103916265447589) (lf 103916265447589)) (node (lf 123709622509781) (lf 1062924286098276360) (lf 123709622509781) (lf 123709622509781)) (node (lf 9445872513900345000124) (lf 17180917840) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 119309428007061) (lf 8855401011470265925660) (lf 119309428007061) (lf 119309428007061)) (node (lf 105565532881048) (lf 1044920335634071572) (lf 105565532881048) (lf 105565532881048)) (node (lf 106390194929471084095537232) (lf 675618012652552206) (lf 106390194929471084095537232) (lf 106390194929471084095537232)) (node (lf 3490077) (lf 8560118003799113007142) (lf 3490077) (lf 3490077)))) (node (node (node (lf 10268778631) (lf 3309935) (lf 972886377069412422) (lf 10268778631)) (node (lf 7046897673) (lf 8855401020266358947884) (lf 7046897673) (lf 7046897673)) (node (lf 1459221260487139332) (lf 138004547862576) (lf 1459221260487139332) (lf 1459221260487139332)) (node (lf 139104396091627) (lf 129752439291926) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 44531361898505) (lf 95667175669776) (lf 44531361898505) (lf 44531361898505)) (node (lf 26941189365777) (lf 138550679928886) (lf 26941189365777) (lf 26941189365777)) (node (lf 102762974726248130400632852) (lf 7231790284410349322248) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 16577880243) (lf 130853024677926) (lf 16577880243) (lf 16577880243))) (node (node (lf 47830836371475) (lf 7822131141761518780444) (lf 47830836371475) (lf 47830836371475)) (node (lf 31339772796967) (lf 1107970729612066824) (lf 31339772796967) (lf 31339772796967)) (node (lf 12765570287955020955674) (lf 9003056017858387312648) (lf 12765570287955020955674) (lf 12765570287955020955674)) (node (lf 70926889394241) (lf 135255903092846) (lf 70926889394241) (lf 70926889394241))) (node (node (lf 10478164998020038606868) (lf 6715398556030482104350) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 1466539) (lf 11006148635) (lf 1466539) (lf 1466539)) (node (lf 1594336947366314084) (lf 738668407435853838) (lf 1594336947366314084) (lf 1594336947366314084)) (node (lf 3506477) (lf 9076870032243798425638) (lf 3506477) (lf 3506477))))) (node (node (node (node (lf 80273610948740) (lf 3178821) (lf 127550328799280) (lf 80273610948740)) (node (lf 8191210140077751713934) (lf 116558836432926) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 16980123837) (lf 16510050422) (lf 16980123837) (lf 16980123837)) (node (lf 15906676901) (lf 6789077440436839301140) (lf 15906676901) (lf 15906676901))) (node (node (lf 1946296333) (lf 3383707) (lf 9445795942803289505896) (lf 1946296333)) (node (lf 90673421184014633310388236) (lf 116559910174766) (lf 90673421184014633310388236) (lf 90673421184014633310388236)) (node (lf 14564237449) (lf 107762542051396) (lf 14564237449) (lf 14564237449)) (node (lf 132507192058031) (lf 1044917583901753366) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 10134659219) (lf 116557896908816) (lf 10134659219) (lf 10134659219)) (node (lf 11289920813158069854226) (lf 131955757547606) (lf 11289920813158069854226) (lf 11289920813158069854226)) (node (lf 65426915254295) (lf 129751499767816) (lf 65426915254295) (lf 65426915254295)) (node (lf 1103514964915290292) (lf 129754720993336) (lf 1103514964915290292) (lf 1103514964915290292))) (node (node (lf 7895918115861830975622) (lf 6715425576528734748700) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 105015642742935) (lf 1130533258238197772) (lf 105015642742935) (lf 105015642742935)) (node (lf 6510321693) (lf 6125057699778824273932) (lf 6510321693) (lf 6510321693)) (node (lf 3391749) (lf 1153011673150652452) (lf 3391749) (lf 3391749)))) (node (node (node (lf 11074183301) (lf 3375445) (lf 1099009158747635760) (lf 11074183301)) (node (lf 3691372583) (lf 95669054717996) (lf 3691372583) (lf 3691372583)) (node (lf 516143) (lf 1130504672680280102) (lf 516143) (lf 516143)) (node (lf 16577847527) (lf 140747421515796) (lf 16577847527) (lf 16577847527))) (node (node (lf 774704907479523466) (lf 6641530507245635469328) (lf 774704907479523466) (lf 774704907479523466)) (node (lf 1062952877763625100) (lf 7822284277342989189172) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 7315529797) (lf 138004547862608) (lf 7315529797) (lf 7315529797)) (node (lf 62129856716849) (lf 9002983967960930648086) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 86321931657363) (lf 94568200896536) (lf 86321931657363) (lf 86321931657363)) (node (lf 64324987297813) (lf 9298239994716249522262) (lf 64324987297813) (lf 64324987297813)) (node (lf 9076798002144061571222) (lf 7231871349203642138632) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 2056427) (lf 127556637229126) (lf 2056427) (lf 2056427))) (node (node (lf 10330428896601853558792) (lf 8855301932278463594524) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 35737953542169) (lf 1130534357884059662) (lf 35737953542169) (lf 35737953542169)) (node (lf 6510338079) (lf 8707745985290935238668) (lf 6510338079) (lf 6510338079)) (node (lf 3195157) (lf 9076897052742051069988) (lf 3195157) (lf 3195157)))) (node (node (node (lf 10134610055) (lf 3473761) (lf 9076770962947600744504) (lf 10134610055)) (node (lf 3825524745) (lf 8855301941074556616748) (lf 3825524745) (lf 3825524745)) (node (lf 141300197744825) (lf 1153012774474874918) (lf 141300197744825) (lf 141300197744825)) (node (lf 16040943819) (lf 1153002877057892372) (lf 16040943819) (lf 16040943819))) (node (node (lf 96217938911367) (lf 6715389541134645952528) (lf 96217938911367) (lf 96217938911367)) (node (lf 105015105872015) (lf 105565330604086) (lf 105015105872015) (lf 105015105872015)) (node (lf 14295916691) (lf 630578717843881992) (lf 14295916691) (lf 14295916691)) (node (lf 141303419347177) (lf 130852890460196) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 7822122132367603810436) (lf 131951596797976) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 134702591025317) (lf 1130504670667014152) (lf 134702591025317) (lf 134702591025317)) (node (lf 123709622509721) (lf 828737103596027912) (lf 123709622509721) (lf 123709622509721)) (node (lf 1720445434319323198) (lf 134154915053656) (lf 1720445434319323198) (lf 1720445434319323198))) (node (node (lf 972878684850667668) (lf 131951865233436) (lf 972878684850667668) (lf 972878684850667668)) (node (lf 516139) (lf 738675561106538518) (lf 516139) (lf 516139)) (node (lf 12987084341976450662480) (lf 91268994875406) (lf 12987084341976450662480) (lf 12987084341976450662480)) (node (lf 3440927) (lf 8560181054193896308774) (lf 3440927) (lf 3440927)))) (node (node (node (lf 10268844169) (lf 3309941) (lf 9076897071433748742214) (lf 10268844169)) (node (lf 10994736874783114616842) (lf 123156845821996) (lf 10994736874783114616842) (lf 10994736874783114616842)) (node (lf 1630279) (lf 135250333057072) (lf 1630279) (lf 1630279)) (node (lf 132507057823917) (lf 140747555733526) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 44533509398541) (lf 98965710602256) (lf 44533509398541) (lf 44533509398541)) (node (lf 7583703087) (lf 131954281152576) (lf 7583703087) (lf 7583703087)) (node (lf 121510599237781) (lf 9445399573259522048008) (lf 121510599237781) (lf 121510599237781)) (node (lf 68727329415253) (lf 12348489776) (lf 68727329415253) (lf 68727329415253))) (node (node (lf 100615582834835) (lf 9297870667660967264284) (lf 100615582834835) (lf 100615582834835)) (node (lf 65424633258007) (lf 698140415009931276) (lf 65424633258007) (lf 65424633258007)) (node (lf 2056413) (lf 6051171644292049518604) (lf 2056413) (lf 2056413)) (node (lf 141304224555201) (lf 747687701318516772) (lf 141304224555201) (lf 141304224555201))) (node (node (lf 121506572181645) (lf 7084360459103108497438) (lf 121506572181645) (lf 121506572181645)) (node (lf 2056363) (lf 16845684774) (lf 2056363) (lf 2056363)) (node (lf 1925351) (lf 1044913185855242254) (lf 1925351) (lf 1925351)) (node (lf 3424565) (lf 101160438923312) (lf 3424565) (lf 3424565))))) (node (node (node (node (lf 4630585349) (lf 3342661) (lf 135247849717808) (lf 4630585349)) (node (lf 29140078338053) (lf 116558836432926) (lf 29140078338053) (lf 29140078338053)) (node (lf 12684992669) (lf 747687708499165220) (lf 12684992669) (lf 12684992669)) (node (lf 1892455) (lf 91269397528596) (lf 1892455) (lf 1892455))) (node (node (lf 3020005381) (lf 3506559) (lf 3020005381) (lf 3020005381)) (node (lf 95119232770189) (lf 138550143057966) (lf 95119232770189) (lf 95119232770189)) (node (lf 118760544960648) (lf 1130531062973005892) (lf 118760544960648) (lf 118760544960648)) (node (lf 131957436268718) (lf 1107967979624464406) (lf 131957436268718) (lf 131957436268718))) (node (node (lf 14161207443) (lf 123154966773776) (lf 14161207443) (lf 14161207443)) (node (lf 12282388627) (lf 1966192) (lf 12282388627) (lf 12282388627)) (node (lf 103367511432038939215151126) (lf 140746616209416) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 7986896983) (lf 140749837434936) (lf 7986896983) (lf 7986896983))) (node (node (lf 7896026205551422750854) (lf 7896017197248293535772) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 9076653869361651925142) (lf 1130538755796418572) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1024093) (lf 8707601870102859120652) (lf 1024093) (lf 1024093)) (node (lf 3482023) (lf 9002839860469435924516) (lf 3482023) (lf 3482023)))) (node (node (node (lf 1543577607) (lf 3359063) (lf 1153056753127964720) (lf 1543577607)) (node (lf 100067236438150) (lf 8264952087519248678956) (lf 100067236438150) (lf 100067236438150)) (node (lf 12953575583) (lf 1130512369261789222) (lf 12953575583) (lf 12953575583)) (node (lf 16577781927) (lf 81369229557780) (lf 16577781927) (lf 16577781927))) (node (node (lf 17043571204107) (lf 8855139796094808195088) (lf 17043571204107) (lf 17043571204107)) (node (lf 26941189316623) (lf 105565196386356) (lf 26941189316623) (lf 26941189316623)) (node (lf 12249052440094292082700) (lf 138005219033168) (lf 12249052440094292082700) (lf 12249052440094292082700)) (node (lf 70926084186193) (lf 9076843001849941131286) (lf 70926084186193) (lf 70926084186193))) (node (node (lf 117108525670547) (lf 7822203197156533583896) (lf 117108525670547) (lf 117108525670547)) (node (lf 93091568025196665124454420) (lf 138553498501216) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 1777753) (lf 8707610875103090622472) (lf 1777753) (lf 1777753)) (node (lf 14020102025498824769596) (lf 135253218738246) (lf 14020102025498824769596) (lf 14020102025498824769596))) (node (node (lf 10330573028832560971784) (lf 117658213859356) (lf 10330573028832560971784) (lf 10330573028832560971784)) (node (lf 101717107974297) (lf 16845537300) (lf 101717107974297) (lf 101717107974297)) (node (lf 15101321431) (lf 972854491232206860) (lf 15101321431) (lf 15101321431)) (node (lf 3277079) (lf 972868784883105830) (lf 3277079) (lf 3277079)))) (node (node (node (lf 13355901063) (lf 3195235) (lf 9445777902016500924472) (lf 13355901063)) (node (lf 3288637449) (lf 117659287601196) (lf 3288637449) (lf 3288637449)) (node (lf 1153027620231151800) (lf 138001863180336) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 1941613) (lf 90170020102166) (lf 1941613) (lf 1941613))) (node (node (lf 783713206245908618) (lf 8264916043329066860560) (lf 783713206245908618) (lf 783713206245908618)) (node (lf 855780147877691534) (lf 1490998) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 1089988771796639890) (lf 6124958618387998687240) (lf 1089988771796639890) (lf 1089988771796639890)) (node (lf 140753663541480) (lf 11140464678) (lf 140753663541480) (lf 140753663541480))) (node (node (lf 7822230220957885309060) (lf 8855401009271242670104) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 134702322458773) (lf 1130512367248523272) (lf 134702322458773) (lf 134702322458773)) (node (lf 14564368537) (lf 9445561702846107680776) (lf 14564368537) (lf 14564368537)) (node (lf 8658067569) (lf 130857453863016) (lf 8658067569) (lf 8658067569))) (node (node (lf 237595) (lf 6641602572536254922782) (lf 237595) (lf 237595)) (node (lf 1548467) (lf 137998776008726) (lf 1548467) (lf 1548467)) (node (lf 1153045214564942040) (lf 9530114062) (lf 1153045214564942040) (lf 1153045214564942040)) (node (lf 3326245) (lf 1062940778772955174) (lf 3326245) (lf 3326245)))) (node (node (node (lf 5033287691) (lf 3309943) (lf 1062977062656868432) (lf 5033287691)) (node (lf 11745452171) (lf 7896017207143898185774) (lf 11745452171) (lf 11745452171)) (node (lf 1468229559387742214) (lf 1130511270958104632) (lf 1468229559387742214) (lf 1468229559387742214)) (node (lf 9298240007368016167084) (lf 9002749780780306956310) (lf 9298240007368016167084) (lf 9298240007368016167084))) (node (node (lf 10035389090457605750792) (lf 8855256889685120040976) (lf 10035389090457605750792) (lf 10035389090457605750792)) (node (lf 4362477613) (lf 116561118134336) (lf 4362477613) (lf 4362477613)) (node (lf 121510330671253) (lf 7969669054559328321544) (lf 121510330671253) (lf 121510330671253)) (node (lf 13724936101522781667380) (lf 14496235568) (lf 13724936101522781667380) (lf 13724936101522781667380))) (node (node (lf 118208171548823) (lf 94568469331996) (lf 118208171548823) (lf 118208171548823)) (node (lf 93696104730989123407855638) (lf 1130494775330652172) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 2056415) (lf 6124994649384040972300) (lf 2056415) (lf 2056415)) (node (lf 141304157438144) (lf 8560036937906308562980) (lf 141304157438144) (lf 141304157438144))) (node (node (lf 990895282651873420) (lf 9297969747952281223198) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 4362575917) (lf 16845832248) (lf 4362575917) (lf 4362575917)) (node (lf 7315726437) (lf 8707691943194918322190) (lf 7315726437) (lf 7315726437)) (node (lf 3359035) (lf 1098979471933243440) (lf 3359035) (lf 3359035)))))) (node (node (node (node (node (lf 1161938600137375748) (lf 3375425) (lf 1153029265336860720) (lf 1161938600137375748)) (node (lf 10551960982613777399822) (lf 100066161770526) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 8389107765) (lf 2056272) (lf 8389107765) (lf 8389107765)) (node (lf 6778560549) (lf 972855590743834638) (lf 6778560549) (lf 6778560549))) (node (node (lf 13624270987) (lf 3391869) (lf 1099008059235991632) (lf 13624270987)) (node (lf 24741897609229) (lf 8855256906177794457646) (lf 24741897609229) (lf 24741897609229)) (node (lf 14564253893) (lf 1130531062167699512) (lf 14564253893) (lf 14564253893)) (node (lf 1957999) (lf 747680006884605974) (lf 1957999) (lf 1957999))) (node (node (lf 79724123619464) (lf 8855301925681393827856) (lf 79724123619464) (lf 79724123619464)) (node (lf 62125695672337) (lf 131954281152576) (lf 62125695672337) (lf 62125695672337)) (node (lf 9002984002601856041108) (lf 9127198728) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 134706483601589) (lf 16509747248) (lf 134706483601589) (lf 134706483601589))) (node (node (lf 118208171532435) (lf 9297933718055750565916) (lf 118208171532435) (lf 118208171532435)) (node (lf 105015777091735) (lf 882790748511567884) (lf 105015777091735) (lf 105015777091735)) (node (lf 2056395) (lf 108861046964236) (lf 2056395) (lf 2056395)) (node (lf 3195139) (lf 828752495148138532) (lf 3195139) (lf 3195139)))) (node (node (node (lf 9463472261) (lf 3293511) (lf 1062977062656868400) (lf 9463472261)) (node (lf 125906229502117) (lf 131951999451166) (lf 125906229502117) (lf 125906229502117)) (node (lf 4362592303) (lf 1044925283906158628) (lf 4362592303) (lf 4362592303)) (node (lf 7449927751) (lf 9932767252) (lf 7449927751) (lf 7449927751))) (node (node (lf 86321394720901) (lf 83572547584016) (lf 86321394720901) (lf 86321394720901)) (node (lf 130303739076749) (lf 117659421818926) (lf 130303739076749) (lf 130303739076749)) (node (lf 1663051) (lf 1130538759554515012) (lf 1663051) (lf 1663051)) (node (lf 62129856946257) (lf 9445561710542689075222) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 29139004497941) (lf 85772107743256) (lf 29139004497941) (lf 29139004497941)) (node (lf 31339638579237) (lf 9298122900026426048596) (lf 31339638579237) (lf 31339638579237)) (node (lf 135804116164807) (lf 8560027915313891016712) (lf 135804116164807) (lf 135804116164807)) (node (lf 135805928259798) (lf 129755526299716) (lf 135805928259798) (lf 135805928259798))) (node (node (lf 31337759301641) (lf 7822239228152575868956) (lf 31337759301641) (lf 31337759301641)) (node (lf 35737953558581) (lf 1130494775464869902) (lf 35737953558581) (lf 35737953558581)) (node (lf 15101304989) (lf 1044912086343614476) (lf 15101304989) (lf 15101304989)) (node (lf 3326217) (lf 8560181053094384680996) (lf 3326217) (lf 3326217)))) (node (node (node (lf 4764852231) (lf 3359067) (lf 7969885253729721565240) (lf 4764852231)) (node (lf 3288653861) (lf 100067101294636) (lf 3288653861) (lf 3288653861)) (node (lf 1581121) (lf 1044926383417786406) (lf 1581121) (lf 1581121)) (node (lf 16175145189) (lf 7969822183543728963604) (lf 16175145189) (lf 16175145189))) (node (node (lf 9961448981879765196806) (lf 6715326490739862650896) (lf 9961448981879765196806) (lf 9961448981879765196806)) (node (lf 91276186993368266130636814) (lf 9298113875234985246772) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 6510223377) (lf 1130537662458789992) (lf 6510223377) (lf 6510223377)) (node (lf 62129454063665) (lf 101166076067876) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 99516071190661) (lf 7084369463003828371480) (lf 99516071190661) (lf 99516071190661)) (node (lf 99517816152213) (lf 10402988040) (lf 99517816152213) (lf 99517816152213)) (node (lf 1549287205854937112) (lf 74772159791112) (lf 1549287205854937112) (lf 1549287205854937112)) (node (lf 141304224653533) (lf 15972810832) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 119307280507017) (lf 8855392004271011168284) (lf 119307280507017) (lf 119307280507017)) (node (lf 864792845495992472) (lf 137998641790996) (lf 864792845495992472) (lf 864792845495992472)) (node (lf 53332690018385) (lf 9003074034455920082956) (lf 53332690018385) (lf 53332690018385)) (node (lf 3391773) (lf 1107976775717486630) (lf 3391773) (lf 3391773)))) (node (node (node (lf 9739988966106397196292) (lf 3211631) (lf 1098986069003206724) (lf 9739988966106397196292)) (node (lf 3825606665) (lf 8855392013067104190508) (lf 3825606665) (lf 3825606665)) (node (lf 6778691653) (lf 138003205521456) (lf 6778691653) (lf 6778691653)) (node (lf 7584194605) (lf 10066984982) (lf 7584194605) (lf 7584194605))) (node (node (lf 26939175854093) (lf 7084333429808762830864) (lf 26939175854093) (lf 26939175854093)) (node (lf 8781505959233624260750) (lf 123157516910646) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 64327135043605) (lf 81372987424776) (lf 64327135043605) (lf 64327135043605)) (node (lf 16577896691) (lf 118758396592166) (lf 16577896691) (lf 16577896691))) (node (node (lf 47830836387863) (lf 6715326497336932417564) (lf 47830836387863) (lf 47830836387863)) (node (lf 9002857884217955877012) (lf 1130533257969762312) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 778323) (lf 1098953083654373384) (lf 778323) (lf 778323)) (node (lf 8657838145) (lf 134156257230956) (lf 8657838145) (lf 8657838145))) (node (node (lf 1269899) (lf 8855211861385427648542) (lf 1269899) (lf 1269899)) (node (lf 1564843) (lf 1044920335768289302) (lf 1564843) (lf 1564843)) (node (lf 140752589652184) (lf 135249460641806) (lf 140752589652184) (lf 140752589652184)) (node (lf 3391789) (lf 9076843010646034153510) (lf 3391789) (lf 3391789))))) (node (node (node (node (lf 1138823) (lf 3506497) (lf 1071965570347876400) (lf 1138823)) (node (lf 999886538786652302) (lf 8855301933377975222302) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 12953559221) (lf 15838961772) (lf 12953559221) (lf 12953559221)) (node (lf 15638241445) (lf 8707908115977032499214) (lf 15638241445) (lf 15638241445))) (node (node (lf 24740957888523) (lf 3506557) (lf 9445840970003470270552) (lf 24740957888523)) (node (lf 59926403915789) (lf 7896071250339426730030) (lf 59926403915789) (lf 59926403915789)) (node (lf 14564253833) (lf 1153059505665212472) (lf 14564253833) (lf 14564253833)) (node (lf 7449927727) (lf 891795194289455126) (lf 7449927727) (lf 7449927727))) (node (node (lf 1204243) (lf 131951059927056) (lf 1204243) (lf 1204243)) (node (lf 62126769446929) (lf 1736788) (lf 62126769446929) (lf 62126769446929)) (node (lf 48934106587159) (lf 9127460872) (lf 48934106587159) (lf 48934106587159)) (node (lf 1135041812513980628) (lf 12348686392) (lf 1135041812513980628) (lf 1135041812513980628))) (node (node (lf 118209782210711) (lf 7895990175650529263644) (lf 118209782210711) (lf 118209782210711)) (node (lf 135802102669463) (lf 85221547048972) (lf 135802102669463) (lf 135802102669463)) (node (lf 6510321749) (lf 134149814779916) (lf 6510321749) (lf 6510321749)) (node (lf 3293443) (lf 1062939679261065252) (lf 3293443) (lf 3293443)))) (node (node (node (lf 10000375941) (lf 3490125) (lf 1071986461069115440) (lf 10000375941)) (node (lf 125356406513796) (lf 95669054717996) (lf 125356406513796) (lf 125356406513796)) (node (lf 4228309023) (lf 91269867372582) (lf 4228309023) (lf 4228309023)) (node (lf 16577798375) (lf 130851816718356) (lf 16577798375) (lf 16577798375))) (node (node (lf 6346382602072256233604) (lf 5829873768000938803216) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 1062944631225090188) (lf 138550143057966) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 5436432397) (lf 1130533262130511942) (lf 5436432397) (lf 5436432397)) (node (lf 62129856913457) (lf 972859988790345750) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 46732801187861) (lf 86871619387416) (lf 46732801187861) (lf 46732801187861)) (node (lf 31339638464533) (lf 138552693194836) (lf 31339638464533) (lf 31339638464533)) (node (lf 135804116066455) (lf 9445471630853560107016) (lf 135804116066455) (lf 135804116066455)) (node (lf 135805122822326) (lf 140750642741316) (lf 135805122822326) (lf 135805122822326))) (node (node (lf 48929945329673) (lf 105563585773596) (lf 48929945329673) (lf 48929945329673)) (node (lf 35737953558553) (lf 1044920335231418382) (lf 35737953558553) (lf 35737953558553)) (node (lf 1826911) (lf 828739302619283468) (lf 1826911) (lf 1826911)) (node (lf 3457297) (lf 8707908128071660404772) (lf 3457297) (lf 3457297)))) (node (node (node (lf 10134560903) (lf 3375457) (lf 1062950674377605176) (lf 10134560903)) (node (lf 3825606695) (lf 105564659515436) (lf 3825606695) (lf 3825606695)) (node (lf 11806492703664705601584) (lf 1130534359494672422) (lf 11806492703664705601584) (lf 11806492703664705601584)) (node (lf 16040960235) (lf 972858889278717972) (lf 16040960235) (lf 16040960235))) (node (node (lf 96216999387271) (lf 86871082516496) (lf 96216999387271) (lf 96216999387271)) (node (lf 96218744414351) (lf 131953475846196) (lf 96218744414351) (lf 96218744414351)) (node (lf 5839167571) (lf 1130537662727225452) (lf 5839167571) (lf 5839167571)) (node (lf 132507192107241) (lf 118758262374436) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 117108525670533) (lf 105563317338136) (lf 117108525670533) (lf 117108525670533)) (node (lf 103916265447573) (lf 85221278351368) (lf 103916265447573) (lf 103916265447573)) (node (lf 14564384981) (lf 1071931485487235080) (lf 14564384981) (lf 14564384981)) (node (lf 9445872513899808129212) (lf 127557845188696) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 119309428007049) (lf 117658213859356) (lf 119309428007049) (lf 119309428007049)) (node (lf 516157) (lf 1130533258775068692) (lf 516157) (lf 516157)) (node (lf 12986944728738600517712) (lf 8781325797102559870990) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 3522845) (lf 8707691956389057855526) (lf 3522845) (lf 3522845)))) (node (node (node (lf 84122371432581) (lf 3375473) (lf 1107994367903793222) (lf 84122371432581)) (node (lf 10920724719606016802824) (lf 117659287601196) (lf 10920724719606016802824) (lf 10920724719606016802824)) (node (lf 15369674949) (lf 130852286480432) (lf 15369674949) (lf 15369674949)) (node (lf 132507057873069) (lf 130851950936086) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 44533509398543) (lf 9297942718657935556624) (lf 44533509398543) (lf 44533509398543)) (node (lf 62125695688749) (lf 116561118134336) (lf 62125695688749) (lf 62125695688749)) (node (lf 119311307530437) (lf 666607517010395144) (lf 119311307530437) (lf 119311307530437)) (node (lf 16309182643) (lf 134151559610406) (lf 16309182643) (lf 16309182643))) (node (node (lf 47832447049751) (lf 7895918118056491204636) (lf 47832447049751) (lf 47832447049751)) (node (lf 31339772698647) (lf 1153006725885853704) (lf 31339772698647) (lf 31339772698647)) (node (lf 1827037) (lf 9445777875628221857800) (lf 1827037) (lf 1827037)) (node (lf 70926084087873) (lf 140753461313646) (lf 70926084087873) (lf 70926084087873))) (node (node (lf 10478164998020038606860) (lf 7084333437505344225310) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 1466523) (lf 11007123492) (lf 1466523) (lf 1466523)) (node (lf 1892581) (lf 747675606690611214) (lf 1892581) (lf 1892581)) (node (lf 3457327) (lf 9076897053841562697766) (lf 3457327) (lf 3457327))))) (node (node (node (node (lf 872488965) (lf 3195205) (lf 129749620490288) (lf 872488965)) (node (lf 1351717) (lf 131951999451166) (lf 1351717) (lf 1351717)) (node (lf 12685058221) (lf 16846340214) (lf 12685058221) (lf 12685058221)) (node (lf 16443547845) (lf 675621313334919188) (lf 16443547845) (lf 16443547845))) (node (node (lf 3020038157) (lf 3408255) (lf 3020038157) (lf 3020038157)) (node (lf 90673421238059478307651596) (lf 117659421818926) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 15637979273) (lf 138001863278660) (lf 15637979273) (lf 15637979273)) (node (lf 131957436268774) (lf 1062931982679670806) (lf 131957436268774) (lf 131957436268774))) (node (node (lf 12013707411) (lf 9298113855443775946768) (lf 12013707411) (lf 12013707411)) (node (lf 12282405043) (lf 1753174) (lf 12282405043) (lf 12282405043)) (node (lf 65426781003799) (lf 130851011411976) (lf 65426781003799) (lf 65426781003799)) (node (lf 9298262528114529304756) (lf 130854232637496) (lf 9298262528114529304756) (lf 9298262528114529304756))) (node (node (lf 7896026205551489900690) (lf 7084360458003596869660) (lf 7896026205551489900690) (lf 7896026205551489900690)) (node (lf 135801968320663) (lf 1071941932861472780) (lf 135801968320663) (lf 135801968320663)) (node (lf 761941) (lf 738667307924226060) (lf 761941) (lf 761941)) (node (lf 3416479) (lf 7305739405685070168100) (lf 3416479) (lf 3416479)))) (node (node (node (lf 13221666949) (lf 3391829) (lf 1108016358136594480) (lf 13221666949)) (node (lf 10847144912193109417990) (lf 7084360466799689891884) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 516127) (lf 882796796832153638) (lf 516127) (lf 516127)) (node (lf 16040911047) (lf 8707601874500905631764) (lf 16040911047) (lf 16040911047))) (node (node (lf 774704907278172292) (lf 6715317483540607893520) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 1433647) (lf 7896071253637961613364) (lf 1433647) (lf 1433647)) (node (lf 5436383245) (lf 130852286480464) (lf 5436383245) (lf 5436383245)) (node (lf 70926084186217) (lf 9076770944255903072278) (lf 70926084186217) (lf 70926084186217))) (node (node (lf 99516071190675) (lf 7895981166252251250712) (lf 99516071190675) (lf 99516071190675)) (node (lf 93089501971846011145191444) (lf 138552827412566) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 9076770979996205891734) (lf 747672310303211528) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 2072701) (lf 129755660517446) (lf 2072701) (lf 2072701))) (node (node (lf 10330573028832560988180) (lf 105563585773596) (lf 10330573028832560988180) (lf 10330573028832560988180)) (node (lf 3825639449) (lf 1130538755930636302) (lf 3825639449) (lf 3825639449)) (node (lf 778327) (lf 9002893890470824935436) (lf 778327) (lf 778327)) (node (lf 3277077) (lf 828753594659766310) (lf 3277077) (lf 3277077)))) (node (node (node (lf 11208351879) (lf 3490145) (lf 9445705844422462865464) (lf 11208351879)) (node (lf 7046897703) (lf 105564659515436) (lf 7046897703) (lf 7046897703)) (node (lf 141300197728441) (lf 101165472088112) (lf 141300197728441) (lf 141300197728441)) (node (lf 16040943787) (lf 9445705824631253565460) (lf 16040943787) (lf 16040943787))) (node (node (lf 6420178585566483398790) (lf 7084324422609508073488) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 131404458746023) (lf 105565330604086) (lf 131404458746023) (lf 131404458746023)) (node (lf 16309215443) (lf 6789032397843495747592) (lf 16309215443) (lf 16309215443)) (node (lf 1153054011731837160) (lf 134151425392676) (lf 1153054011731837160) (lf 1153054011731837160))) (node (node (lf 7822230220957885309074) (lf 1245208) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 134702591025301) (lf 882790748243132424) (lf 134702591025301) (lf 134702591025301)) (node (lf 14564384921) (lf 7969822176946659196936) (lf 14564384921) (lf 14564384921)) (node (lf 1720445433782452286) (lf 135254426697816) (lf 1720445433782452286) (lf 1720445433782452286))) (node (node (lf 7969822186296669536392) (lf 9298239962830412316700) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 417835) (lf 747682760361295894) (lf 417835) (lf 417835)) (node (lf 12987084341976316444752) (lf 9529851918) (lf 12987084341976316444752) (lf 12987084341976316444752)) (node (lf 3473695) (lf 9076689888258703278118) (lf 3473695) (lf 3473695)))) (node (node (node (lf 684626317392527492) (lf 3211639) (lf 1044953867785797712) (lf 684626317392527492)) (node (lf 11745468587) (lf 9298167914032467279916) (lf 11745468587) (lf 11745468587)) (node (lf 179227241136199) (lf 138005219033136) (lf 179227241136199) (lf 179227241136199)) (node (lf 139104396091565) (lf 7305649325995941199894) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 44533509398537) (lf 9297969740255699828752) (lf 44533509398537) (lf 44533509398537)) (node (lf 35737416622097) (lf 1572928) (lf 35737416622097) (lf 35737416622097)) (node (lf 134704738771141) (lf 82472499068936) (lf 134704738771141) (lf 134704738771141)) (node (lf 68727329300565) (lf 13153894448) (lf 68727329300565) (lf 68727329300565))) (node (node (lf 118207768879251) (lf 6420241642551826022428) (lf 118207768879251) (lf 118207768879251)) (node (lf 65424633159703) (lf 10403020812) (lf 65424633159703) (lf 65424633159703)) (node (lf 1810587) (lf 639588116121894924) (lf 1810587) (lf 1810587)) (node (lf 141303419248833) (lf 6789149506826970382372) (lf 141303419248833) (lf 141303419248833))) (node (node (lf 846763051944411276) (lf 98966650126366) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 2056347) (lf 1269808) (lf 2056347) (lf 2056347)) (node (lf 1990887) (lf 1062927584633159694) (lf 1990887) (lf 1990887)) (node (lf 3473717) (lf 1044936275599491120) (lf 3473717) (lf 3473717))))) (node (node (node (node (lf 1409392645) (lf 3162439) (lf 140746078945328) (lf 1409392645)) (node (lf 55528894341157) (lf 9298113863140357341214) (lf 55528894341157) (lf 55528894341157)) (node (lf 16980091053) (lf 90170355744804) (lf 16980091053) (lf 16980091053)) (node (lf 7449944167) (lf 9932505108) (lf 7449944167) (lf 7449944167))) (node (node (lf 3020136461) (lf 3539327) (lf 3020136461) (lf 3020136461)) (node (lf 130303739125925) (lf 8855392014166615818286) (lf 130303739125925) (lf 130303739125925)) (node (lf 127556637982856) (lf 1130533261996294212) (lf 127556637982856) (lf 127556637982856)) (node (lf 131957436235950) (lf 7305739397988488773654) (lf 131957436235950) (lf 131957436235950))) (node (node (lf 14161436819) (lf 131951059927056) (lf 14161436819) (lf 14161436819)) (node (lf 16308953267) (lf 138554572243056) (lf 16308953267) (lf 16308953267)) (node (lf 119311441748119) (lf 6125057697579801018376) (lf 119311441748119) (lf 119311441748119)) (node (lf 7986798679) (lf 108864805060676) (lf 7986798679) (lf 7986798679))) (node (node (lf 1253401) (lf 98966515908636) (lf 1253401) (lf 1253401)) (node (lf 9076626847213796245654) (lf 698140415144149006) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 761885) (lf 747674507178983436) (lf 761885) (lf 761885)) (node (lf 3514795) (lf 9445561718239270469668) (lf 3514795) (lf 3514795)))) (node (node (node (lf 2617319431) (lf 3424599) (lf 7305793459875714990136) (lf 2617319431)) (node (lf 126456052433063) (lf 8855247897879028072492) (lf 126456052433063) (lf 126456052433063)) (node (lf 12819292335) (lf 91269867634726) (lf 12819292335) (lf 12819292335)) (node (lf 15503777959) (lf 1044916484390125588) (lf 15503777959) (lf 15503777959))) (node (node (lf 17043571204103) (lf 85771570872336) (lf 17043571204103) (lf 17043571204103)) (node (lf 61026184060967) (lf 9298023803242437673012) (lf 61026184060967) (lf 61026184060967)) (node (lf 12249124497688330010636) (lf 1153040262265569368) (lf 12249124497688330010636) (lf 12249124497688330010636)) (node (lf 70926084186161) (lf 8781713111068560949270) (lf 70926084186161) (lf 70926084186161))) (node (node (lf 117110136283283) (lf 95667712540696) (lf 117110136283283) (lf 117110136283283)) (node (lf 93091568025198314593222676) (lf 138554572243056) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 53332287348821) (lf 8781397851398063046664) (lf 53332287348821) (lf 53332287348821)) (node (lf 14020102025498287898684) (lf 140750776959046) (lf 14020102025498287898684) (lf 14020102025498287898684))) (node (node (lf 84122774184073) (lf 131951865233436) (lf 84122774184073) (lf 84122774184073)) (node (lf 106115288719513) (lf 738675560972320788) (lf 106115288719513) (lf 106115288719513)) (node (lf 15101321375) (lf 1062926485121794060) (lf 15101321375) (lf 15101321375)) (node (lf 3408153) (lf 1044926379994775590) (lf 3408153) (lf 3408153)))) (node (node (node (lf 13356032135) (lf 3309923) (lf 8781713129760258621496) (lf 13356032135)) (node (lf 7046832165) (lf 131952938975276) (lf 7046832165) (lf 7046832165)) (node (lf 140750441922748) (lf 108862053597232) (lf 140750441922748) (lf 140750441922748)) (node (lf 8389501035) (lf 10066722838) (lf 8389501035) (lf 8389501035))) (node (node (lf 783713206245908614) (lf 8855211853688846254096) (lf 783713206245908614) (lf 783713206245908614)) (node (lf 1071961176664260774) (lf 138550679928886) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 1744981) (lf 639585917098639368) (lf 1744981) (lf 1744981)) (node (lf 140753663525096) (lf 101166210285606) (lf 140753663525096) (lf 140753663525096))) (node (node (lf 1237015) (lf 117657945423896) (lf 1237015) (lf 1237015)) (node (lf 6936804533563976614036) (lf 85221278613512) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 15101272217) (lf 9002893888271801679880) (lf 15101272217) (lf 15101272217)) (node (lf 8658067553) (lf 134155988795496) (lf 8658067553) (lf 8658067553))) (node (node (lf 253979) (lf 6715389548831227346974) (lf 253979) (lf 253979)) (node (lf 1548459) (lf 882790749182656534) (lf 1548459) (lf 1548459)) (node (lf 123709958095064) (lf 127552879132686) (lf 123709958095064) (lf 123709958095064)) (node (lf 3309863) (lf 8560262118987189125158) (lf 3309863) (lf 3309863)))) (node (node (node (lf 9597722763) (lf 3449251) (lf 1071984262045827152) (lf 9597722763)) (node (lf 15772016811) (lf 98967723868206) (lf 15772016811) (lf 15772016811)) (node (lf 15503909063) (lf 101165472284728) (lf 15503909063) (lf 15503909063)) (node (lf 1080994218402152620) (lf 9076536757075279380502) (lf 1080994218402152620) (lf 1080994218402152620))) (node (node (lf 10035389090457605734408) (lf 100065222246416) (lf 10035389090457605734408) (lf 10035389090457605734408)) (node (lf 3288702993) (lf 9298113881832055013440) (lf 3288702993) (lf 3288702993)) (node (lf 134704470204565) (lf 9002686722688942260232) (lf 134704470204565) (lf 134704470204565)) (node (lf 13724904574675183108148) (lf 15570108464) (lf 13724904574675183108148) (lf 13724904574675183108148))) (node (node (lf 100615582834823) (lf 7822194192156302082076) (lf 100615582834823) (lf 100615582834823)) (node (lf 101717107957927) (lf 85221546786828) (lf 101717107957927) (lf 101717107957927)) (node (lf 1826971) (lf 90169349013516) (lf 1826971) (lf 1826971)) (node (lf 1157563658807279808) (lf 8707610890496253411364) (lf 1157563658807279808) (lf 1157563658807279808))) (node (node (lf 8117414155484147122316) (lf 7084369466302363254814) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 4362575901) (lf 13154607172) (lf 4362575901) (lf 4362575901)) (node (lf 7852597349) (lf 8781478919489890746382) (lf 7852597349) (lf 7852597349)) (node (lf 3391803) (lf 1107986671322202160) (lf 3391803) (lf 3391803)))))) (node (node (node (node (node (lf 1106053) (lf 3408193) (lf 972886377069330480) (lf 1106053)) (node (lf 86441664369572064459407374) (lf 9297978755151535980574) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 4094009373) (lf 16846094424) (lf 4094009373) (lf 4094009373)) (node (lf 15906709733) (lf 1071934784022380558) (lf 15906709733) (lf 15906709733))) (node (node (lf 13624500363) (lf 3416479) (lf 1153051255569743952) (lf 13624500363)) (node (lf 26941055082509) (lf 100067235512366) (lf 26941055082509) (lf 26941055082509)) (node (lf 15637995717) (lf 1130533261190987832) (lf 15637995717) (lf 15637995717)) (node (lf 7584211051) (lf 8560036930209727168534) (lf 7584211051) (lf 7584211051))) (node (node (lf 9731948684) (lf 105562780467216) (lf 9731948684) (lf 9731948684)) (node (lf 4362477585) (lf 138551351017536) (lf 4362477585) (lf 4362477585)) (node (lf 9003002017000365523092) (lf 101164197019656) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 139104664461525) (lf 17180917808) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 118209782145171) (lf 6715398554930970476572) (lf 118209782145171) (lf 118209782145171)) (node (lf 135802505339063) (lf 1130511268005314572) (lf 135802505339063) (lf 135802505339063)) (node (lf 1663131) (lf 9395896332) (lf 1663131) (lf 1663131)) (node (lf 3219847) (lf 891802890870849572) (lf 3219847) (lf 3219847)))) (node (node (node (lf 10000343173) (lf 3342663) (lf 1071984262045827120) (lf 10000343173)) (node (lf 98967590576260) (lf 9298239963929923944478) (lf 98967590576260) (lf 98967590576260)) (node (lf 4362592287) (lf 1071946881670430756) (lf 4362592287) (lf 4362592287)) (node (lf 7986798663) (lf 118757188632596) (lf 7986798663) (lf 7986798663))) (node (node (lf 95117487743109) (lf 7895891089861657165840) (lf 95117487743109) (lf 95117487743109)) (node (lf 130304812884109) (lf 123156980039726) (lf 130304812884109) (lf 130304812884109)) (node (lf 15772246155) (lf 1153059506470518852) (lf 15772246155) (lf 15772246155)) (node (lf 62129856946225) (lf 9076680872263355498518) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 46731190542357) (lf 7895909108658213191704) (lf 46731190542357) (lf 46731190542357)) (node (lf 31339638579221) (lf 123159530176596) (lf 31339638579221) (lf 31339638579221)) (node (lf 118211661586583) (lf 8707601867903835865096) (lf 118211661586583) (lf 118211661586583)) (node (lf 135805928259766) (lf 130855037943876) (lf 135805928259766) (lf 135805928259766))) (node (node (lf 48929945346057) (lf 7896026204447548293148) (lf 48929945346057) (lf 48929945346057)) (node (lf 3825655861) (lf 85221681004558) (lf 3825655861) (lf 3825655861)) (node (lf 16980353237) (lf 1062926485121531916) (lf 16980353237) (lf 16980353237)) (node (lf 3162383) (lf 9076689887159191650340) (lf 3162383) (lf 3162383)))) (node (node (node (lf 4764917767) (lf 3391835) (lf 8707755016679445807160) (lf 4764917767)) (node (lf 3825524773) (lf 8855256905078282829868) (lf 3825524773) (lf 3825524773)) (node (lf 11806208975238779568176) (lf 1130531060959739942) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 131957033582820) (lf 9445561709443177447444) (lf 131957033582820) (lf 131957033582820))) (node (node (lf 87420906365067) (lf 7084261372214724771856) (lf 87420906365067) (lf 87420906365067)) (node (lf 91277957943850287122169894) (lf 8855401024664405458996) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 7583965201) (lf 1108013062084804712) (lf 7583965201) (lf 7583965201)) (node (lf 70926083956785) (lf 107763145932836) (lf 70926083956785) (lf 70926083956785))) (node (node (lf 117108257235077) (lf 100065759117336) (lf 117108257235077) (lf 117108257235077)) (node (lf 134702322573477) (lf 738675560167014408) (lf 134702322573477) (lf 134702322573477)) (node (lf 1549291054346977304) (lf 972852292208689160) (lf 1549291054346977304) (lf 1549291054346977304)) (node (lf 141304224653501) (lf 16375513168) (lf 141304224653501) (lf 141304224653501))) (node (node (lf 119309428007063) (lf 116558702215196) (lf 119309428007063) (lf 119309428007063)) (node (lf 101717040857240) (lf 882790749048438804) (lf 101717040857240) (lf 101717040857240)) (node (lf 53332555800657) (lf 82472901722126) (lf 53332555800657) (lf 53332555800657)) (node (lf 3440925) (lf 1153012772662280230) (lf 3440925) (lf 3440925)))) (node (node (node (lf 84122371432583) (lf 3244399) (lf 8707836088069808390212) (lf 84122371432583)) (node (lf 7046897713) (lf 116559775957036) (lf 7046897713) (lf 7046897713)) (node (lf 5704818693) (lf 127553751547952) (lf 5704818693) (lf 5704818693)) (node (lf 8389501029) (lf 118757322850326) (lf 8389501029) (lf 8389501029))) (node (node (lf 44531361898509) (lf 95667175669776) (lf 44531361898509) (lf 44531361898509)) (node (lf 3288719405) (lf 131953610063926) (lf 3288719405) (lf 3288719405)) (node (lf 102762974726248130400632900) (lf 666607514862911496) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 16443662547) (lf 127554489745446) (lf 16443662547) (lf 16443662547))) (node (node (lf 47832447000599) (lf 7084261378811794538524) (lf 47832447000599) (lf 47832447000599)) (node (lf 9002857885867424645268) (lf 1071941932593037320) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 778315) (lf 1152996279988125704) (lf 778315) (lf 778315)) (node (lf 70926889525345) (lf 135255768875116) (lf 70926889525345) (lf 70926889525345))) (node (node (lf 1286173) (lf 94568603549726) (lf 1286173) (lf 1286173)) (node (lf 1564827) (lf 1130533258909286422) (lf 1564827) (lf 1564827)) (node (lf 942181) (lf 140747018862606) (lf 942181) (lf 942181)) (node (lf 3440941) (lf 9445777892120896274470) (lf 3440941) (lf 3440941))))) (node (node (node (node (lf 1204359) (lf 3522881) (lf 1107994367903711280) (lf 1204359)) (node (lf 999903581552459926) (lf 105563719991326) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 12953559213) (lf 16846258284) (lf 12953559213) (lf 12953559213)) (node (lf 16443613413) (lf 9003074035555431710734) (lf 16443613413) (lf 16443613413))) (node (node (lf 1946263563) (lf 3539325) (lf 8781713156148537688168) (lf 1946263563)) (node (lf 90671650296583557193433100) (lf 8855301942174068244526) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 15637995657) (lf 891820488761327684) (lf 15637995657) (lf 15637995657)) (node (lf 13503521126143666995246) (lf 82468741185558) (lf 13503521126143666995246) (lf 13503521126143666995246))) (node (node (lf 1543675923) (lf 1179664) (lf 1543675923) (lf 1543675923)) (node (lf 1466419) (lf 138552693194836) (lf 1466419) (lf 1466419)) (node (lf 65426915254343) (lf 118756383326216) (lf 65426915254343) (lf 65426915254343)) (node (lf 1135041812513980596) (lf 118759604551736) (lf 1135041812513980596) (lf 1135041812513980596))) (node (node (lf 118209782145159) (lf 95667980976156) (lf 118209782145159) (lf 118209782145159)) (node (lf 100617327796375) (lf 1044920335097200652) (lf 100617327796375) (lf 100617327796375)) (node (lf 794717) (lf 135249326424076) (lf 794717) (lf 794717)) (node (lf 3318163) (lf 1071946878650023972) (lf 3318163) (lf 3318163)))) (node (node (node (lf 11074117765) (lf 3178833) (lf 1099008059235991600) (lf 11074117765)) (node (lf 1026919682631049348) (lf 8264925065921484406828) (lf 1026919682631049348) (lf 1026919682631049348)) (node (lf 516151) (lf 137999849750566) (lf 516151) (lf 516151)) (node (lf 15638257863) (lf 134150351650836) (lf 15638257863) (lf 15638257863))) (node (node (lf 702640716170477700) (lf 6346382602065745772560) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 1062952877763674252) (lf 100067638165556) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 7315480645) (lf 127553751547984) (lf 7315480645) (lf 7315480645)) (node (lf 70926084202577) (lf 1107967979624726550) (lf 70926084202577) (lf 70926084202577))) (node (node (lf 83418980732527781374738436) (lf 9297870665461944008728) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 64325255864357) (lf 123159664394326) (lf 64325255864357) (lf 64325255864357)) (node (lf 9076798002144061571270) (lf 747672308155727880) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 2072827) (lf 13288210502) (lf 2072827) (lf 2072827))) (node (node (lf 48932092846101) (lf 7822284264148849655836) (lf 48932092846101) (lf 48932092846101)) (node (lf 3825655833) (lf 1130533258372415502) (lf 3825655833) (lf 3825655833)) (node (lf 6510338135) (lf 8707691942095406694412) (lf 6510338135) (lf 6510338135)) (node (lf 3522833) (lf 9003056033251550101540) (lf 3522833) (lf 3522833)))) (node (node (node (lf 11208302727) (lf 3408225) (lf 1071957873766563896) (lf 11208302727)) (node (lf 3288653833) (lf 7822284272944942678060) (lf 3288653833) (lf 3288653833)) (node (lf 11806492703664705568816) (lf 1107976778201088038) (lf 11806492703664705568816) (lf 11806492703664705568816)) (node (lf 15906726091) (lf 1062930883168305172) (lf 15906726091) (lf 15906726091))) (node (node (lf 96217938927759) (lf 6420241635954756255760) (lf 96217938927759) (lf 96217938927759)) (node (lf 131403384971431) (lf 9298239976024551850036) (lf 131403384971431) (lf 131403384971431)) (node (lf 14430150867) (lf 1153055653616320539) (lf 14430150867) (lf 14430150867)) (node (lf 141303419363565) (lf 127554355527716) (lf 141303419363565) (lf 141303419363565))) (node (node (lf 117110136348821) (lf 9298023787849274884120) (lf 117110136348821) (lf 117110136348821)) (node (lf 134702859493557) (lf 137997836484616) (lf 134702859493557) (lf 134702859493557)) (node (lf 119311441764505) (lf 1098953083654111240) (lf 119311441764505) (lf 119311441764505)) (node (lf 9335178535360133824700) (lf 129756868477016) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 828746454143238280) (lf 9298122869240100470812) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 499755) (lf 1130537656821645332) (lf 499755) (lf 499755)) (node (lf 12987084341976450695256) (lf 9076473702282449567758) (lf 12987084341976450695256) (lf 12987084341976450695256)) (node (lf 3359007) (lf 9445561719338782097446) (lf 3359007) (lf 3359007)))) (node (node (node (lf 9731907717) (lf 3408241) (lf 8707908146763358076998) (lf 9731907717)) (node (lf 1400875) (lf 9298122878036193493036) (lf 1400875) (lf 1400875)) (node (lf 14295801989) (lf 138004682096688) (lf 14295801989) (lf 14295801989)) (node (lf 139104127639725) (lf 134150485868566) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 26939175837705) (lf 7084360451406527102992) (lf 26939175837705) (lf 26939175837705)) (node (lf 4362477615) (lf 117660629778496) (lf 4362477615) (lf 4362477615)) (node (lf 119311307530389) (lf 7969660047360073564168) (lf 119311307530389) (lf 119311307530389)) (node (lf 9224480056519836713138) (lf 135251071254566) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 84023517546404981246148614) (lf 8855148809891132719132) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 65424767508519) (lf 698139315498287116) (lf 65424767508519) (lf 65424767508519)) (node (lf 1810643) (lf 9003083039456151584776) (lf 1810643) (lf 1810643)) (node (lf 141304224686305) (lf 135256305746036) (lf 141304224686305) (lf 141304224686305))) (node (node (lf 85837127663780156267462668) (lf 95668115193886) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 2056371) (lf 16845668388) (lf 2056371) (lf 2056371)) (node (lf 1925349) (lf 8781397854696597929998) (lf 1925349) (lf 1925349)) (node (lf 3277107) (lf 882806686598234160) (lf 3277107) (lf 3277107))))) (node (node (node (node (lf 1409359877) (lf 3260741) (lf 130849266335792) (lf 1409359877)) (node (lf 3557138469) (lf 1294366) (lf 3557138469) (lf 3557138469)) (node (lf 12685058205) (lf 17181139072) (lf 12685058205) (lf 12685058205)) (node (lf 16443547813) (lf 7969669061156398088212) (lf 16443547813) (lf 16443547813))) (node (node (lf 24740957888517) (lf 3441023) (lf 24740957888517) (lf 24740957888517)) (node (lf 90673421238057828838834188) (lf 131953073193006) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 15638143113) (lf 1130522266879852612) (lf 15638143113) (lf 15638143113)) (node (lf 1080995317913796782) (lf 1071939182068629526) (lf 1080995317913796782) (lf 1080995317913796782))) (node (node (lf 14161191059) (lf 117657408552976) (lf 14161191059) (lf 14161191059)) (node (lf 12148170899) (lf 138552827412566) (lf 12148170899) (lf 12148170899)) (node (lf 65426780905495) (lf 134149546344456) (lf 65426780905495) (lf 65426780905495)) (node (lf 1135041811574325428) (lf 134152767569976) (lf 1135041811574325428) (lf 1135041811574325428))) (node (node (lf 7896026202252887867526) (lf 98966515908636) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 7010591510958326464662) (lf 1130534357749841932) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 8389369941) (lf 7231862344203410636812) (lf 8389369941) (lf 8389369941)) (node (lf 3424517) (lf 8560118002699601379364) (lf 3424517) (lf 3424517)))) (node (node (node (lf 13221798021) (lf 3424597) (lf 1153052355081388080) (lf 13221798021)) (node (lf 100617059360903) (lf 98967589650476) (lf 100617059360903) (lf 100617059360903)) (node (lf 12953575607) (lf 1130511269750145062) (lf 12953575607) (lf 12953575607)) (node (lf 16040911015) (lf 6789149498030877360148) (lf 16040911015) (lf 16040911015))) (node (node (lf 774704907479523460) (lf 7084252365015470014480) (lf 774704907479523460) (lf 774704907479523460)) (node (lf 26941189349415) (lf 8265006135112823734324) (lf 26941189349415) (lf 26941189349415)) (node (lf 7315529741) (lf 138004682096720) (lf 7315529741) (lf 7315529741)) (node (lf 62129722695761) (lf 9445705825730765193238) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 117108257235091) (lf 94568200896536) (lf 117108257235091) (lf 117108257235091)) (node (lf 93091568025198314593337380) (lf 131956428636256) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 9076798002144061472918) (lf 7969741112153366380552) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 70926889558125) (lf 130855172161606) (lf 70926889558125) (lf 70926889558125))) (node (node (lf 84628054252196339615170568) (lf 9298023790048298139676) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (node (lf 4362543129) (lf 698140415546802196) (lf 4362543129) (lf 4362543129)) (node (lf 6376054815) (lf 9076680866765797359628) (lf 6376054815) (lf 6376054815)) (node (lf 3293461) (lf 891803990382477350) (lf 3293461) (lf 3293461)))) (node (node (node (lf 13355835527) (lf 3514795) (lf 8707908139066776682552) (lf 13355835527)) (node (lf 7046750217) (lf 9298023798844391161900) (lf 7046750217) (lf 7046750217)) (node (lf 106115624304824) (lf 138001057775664) (lf 106115624304824) (lf 106115624304824)) (node (lf 15772246187) (lf 9003074038853966594068) (lf 15772246187) (lf 15772246187))) (node (node (lf 711647915559436422) (lf 94567664025616) (lf 711647915559436422) (lf 711647915559436422)) (node (lf 131403384938639) (lf 9298023804341949300790) (lf 131403384938639) (lf 131403384938639)) (node (lf 14430134419) (lf 78074452492296) (lf 14430134419) (lf 14430134419)) (node (lf 132507124990184) (lf 135250937036836) (lf 132507124990184) (lf 132507124990184))) (node (node (lf 7822230218758660702340) (lf 7896161310237346398232) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 103915996881045) (lf 1130511267736879112) (lf 103915996881045) (lf 103915996881045)) (node (lf 15101272277) (lf 8560117987306438590472) (lf 15101272277) (lf 15101272277)) (node (lf 1720439936224313406) (lf 140751984918616) (lf 1720439936224313406) (lf 1720439936224313406))) (node (node (lf 972878684850667656) (lf 138548935098396) (lf 972878684850667656) (lf 972878684850667656)) (node (lf 11584834534455200006170) (lf 1130494776001740822) (lf 11584834534455200006170) (lf 11584834534455200006170)) (node (lf 141302345490649) (lf 101164599672846) (lf 141302345490649) (lf 141302345490649)) (node (lf 3490079) (lf 972868784883367974) (lf 3490079) (lf 3490079)))) (node (node (node (lf 1138699) (lf 3252619) (lf 1062968266563715152) (lf 1138699)) (node (lf 11611234443) (lf 131952938975276) (lf 11611234443) (lf 11611234443)) (node (lf 179226167271430) (lf 140747891277872) (lf 179226167271430) (lf 179226167271430)) (node (lf 139104127590573) (lf 7969732112650693017622) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 10035389073414974177288) (lf 7084369458605781860368) (lf 10035389073414974177288) (lf 10035389073414974177288)) (node (lf 62126769446959) (lf 138551351017536) (lf 62126769446959) (lf 62126769446959)) (node (lf 119311307415701) (lf 6789077433839769534472) (lf 119311307415701) (lf 119311307415701)) (node (lf 68727329300533) (lf 13288128560) (lf 68727329300533) (lf 68727329300533))) (node (node (lf 87421443301511) (lf 6715389547731715719196) (lf 87421443301511) (lf 87421443301511)) (node (lf 93694038668630720082395158) (lf 738675560435449868) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 1827027) (lf 8707529812508821061644) (lf 1827027) (lf 1827027)) (node (lf 141304157569248) (lf 7305658340891777351716) (lf 141304157569248) (lf 141304157569248))) (node (node (lf 990878240020267148) (lf 8264952079822667284510) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 9224227824150015983770) (lf 2056240) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 1990891) (lf 1071934784022118414) (lf 1990891) (lf 1990891)) (node (lf 3359031) (lf 1062950674377408560) (lf 3359031) (lf 3359031))))) (node (node (node (node (lf 4630683653) (lf 3211591) (lf 1044953867785797680) (lf 4630683653)) (node (lf 55528894275589) (lf 8855401012569777553438) (lf 55528894275589) (lf 55528894275589)) (node (lf 16980091037) (lf 828752501791981604) (lf 16980091037) (lf 16980091037)) (node (lf 7986815079) (lf 101165002326036) (lf 7986815079) (lf 7986815079))) (node (node (lf 86321394720907) (lf 5829855753602429288464) (lf 86321394720907) (lf 86321394720907)) (node (lf 130303739125901) (lf 116559910174766) (lf 130303739125901) (lf 130303739125901)) (node (lf 1044953874094915720) (lf 1071964473856475204) (lf 1044953874094915720) (lf 1044953874094915720)) (node (lf 131407344877742) (lf 7969822184643240591382) (lf 131407344877742) (lf 131407344877742))) (node (node (lf 7748434236364146507923) (lf 9298239956233342550032) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 16308920467) (lf 2064508) (lf 16308920467) (lf 16308920467)) (node (lf 122610110881943) (lf 738665108900970504) (lf 122610110881943) (lf 122610110881943)) (node (lf 7986667575) (lf 13153992772) (lf 7986667575) (lf 7986667575))) (node (node (lf 13745439023113) (lf 9297969746852769595420) (lf 13745439023113) (lf 13745439023113)) (node (lf 9076653869361651826838) (lf 1130485979371716622) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 8389369885) (lf 828739301008605196) (lf 8389369885) (lf 8389369885)) (node (lf 3547567) (lf 7305793448880598712356) (lf 3547567) (lf 3547567)))) (node (node (node (lf 4764803079) (lf 3490135) (lf 882806687403638840) (lf 4764803079)) (node (lf 126455515504774) (lf 98967589650476) (lf 126455515504774) (lf 126455515504774)) (node (lf 12819292319) (lf 137999850012710) (lf 12819292319) (lf 12819292319)) (node (lf 1908841) (lf 1062930883168043028) (lf 1908841) (lf 1908841))) (node (node (lf 25840603766799) (lf 9297861653864642740240) (lf 25840603766799) (lf 25840603766799)) (node (lf 61026184060943) (lf 117659824472116) (lf 61026184060943) (lf 61026184060943)) (node (lf 12249124504285802479628) (lf 1130533264412213352) (lf 12249124504285802479628) (lf 12249124504285802479628)) (node (lf 62129722499121) (lf 9076897045045469675542) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 86321931657349) (lf 9297942723055982067736) (lf 86321931657349) (lf 86321931657349)) (node (lf 101716973740197) (lf 698134917183275016) (lf 101716973740197) (lf 101716973740197)) (node (lf 48934106603545) (lf 9002758780282980319240) (lf 48934106603545) (lf 48934106603545)) (node (lf 14020088509751603462204) (lf 14496235600) (lf 14020088509751603462204) (lf 14020088509751603462204))) (node (node (lf 101715094462613) (lf 1277980) (lf 101715094462613) (lf 101715094462613)) (node (lf 106115288703129) (lf 747682760227078164) (lf 106115288703129) (lf 106115288703129)) (node (lf 14967038111) (lf 1071933684510752780) (lf 14967038111) (lf 14967038111)) (node (lf 3424537) (lf 1062940778772693030) (lf 3424537) (lf 3424537)))) (node (node (node (lf 7305658333200028598407) (lf 3178857) (lf 9076897063737167347768) (lf 7305658333200028598407)) (node (lf 3825508361) (lf 1409068) (lf 3825508361) (lf 3825508361)) (node (lf 140750441922744) (lf 138001997414448) (lf 140750441922744) (lf 140750441922744)) (node (lf 68726792478765) (lf 101165136543766) (lf 68726792478765) (lf 68726792478765))) (node (node (lf 783713206178758790) (lf 94567664025616) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 1071952929991475342) (lf 116560447045686) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 64327403610181) (lf 6789041405042750504968) (lf 64327403610181) (lf 64327403610181)) (node (lf 7986913395) (lf 107763280150566) (lf 7986913395) (lf 7986913395))) (node (node (lf 17044108140563) (lf 131951596797976) (lf 17044108140563) (lf 17044108140563)) (node (lf 9002857885867424759972) (lf 137997836746760) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 1008925627905638552) (lf 972852292208951304) (lf 1008925627905638552) (lf 1008925627905638552)) (node (lf 8658067521) (lf 135255500439656) (lf 8658067521) (lf 8658067521))) (node (node (lf 1286299) (lf 7084324430306089467934) (lf 1286299) (lf 1286299)) (node (lf 1548443) (lf 1130511268676403222) (lf 1548443) (lf 1548443)) (node (lf 1153045214564942040) (lf 129751902421006) (lf 1153045214564942040) (lf 1153045214564942040)) (node (lf 3326247) (lf 9445705834526858215462) (lf 3326247) (lf 3326247)))) (node (node (node (lf 11476770955) (lf 3187075) (lf 1099005860212703312) (lf 11476770955)) (node (lf 15771984011) (lf 7084369475098456277038) (lf 15771984011) (lf 15771984011)) (node (lf 14430036103) (lf 138001057972280) (lf 14430036103) (lf 14430036103)) (node (lf 1135039063399415980) (lf 747680004737122326) (lf 1135039063399415980) (lf 1135039063399415980))) (node (node (lf 79724190736521) (lf 9297978747454954586128) (lf 79724190736521) (lf 79724190736521)) (node (lf 7583703085) (lf 8855401031261475225664) (lf 7583703085) (lf 7583703085)) (node (lf 9003002018649834406084) (lf 9445408580458776805384) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 13724936101521842143284) (lf 15838576688) (lf 13724936101521842143284) (lf 13724936101521842143284))) (node (node (lf 118207768879239) (lf 7895981168451274506268) (lf 118207768879239) (lf 118207768879239)) (node (lf 101717107957911) (lf 137998104920076) (lf 101717107957911) (lf 101717107957911)) (node (lf 1728715) (lf 9395634188) (lf 1728715) (lf 1728715)) (node (lf 141303352131776) (lf 8781397866791225835556) (lf 141303352131776) (lf 141303352131776))) (node (node (lf 1302559) (lf 7822239229252087496734) (lf 1302559) (lf 1302559)) (node (lf 8389140541) (lf 16845930564) (lf 8389140541) (lf 8389140541)) (node (lf 7047258181) (lf 9445615749340171108366) (lf 7047258181) (lf 7047258181)) (node (lf 3506491) (lf 1153022668266995760) (lf 3506491) (lf 3506491)))))) (node (node (node (node (node (lf 1138821) (lf 3440961) (lf 1044943972181000240) (lf 1138821)) (node (lf 105014031999119) (lf 105563719991326) (lf 105014031999119) (lf 105014031999119)) (node (lf 8389107757) (lf 15570526312) (lf 8389107757) (lf 8389107757)) (node (lf 16443580645) (lf 1107963581578215438) (lf 16443580645) (lf 16443580645))) (node (node (lf 7453250302387237781643) (lf 3441021) (lf 1108016358136594512) (lf 7453250302387237781643)) (node (lf 59926672416805) (lf 9297978763947629002798) (lf 59926672416805) (lf 59926672416805)) (node (lf 13356277897) (lf 1071957876786708536) (lf 13356277897) (lf 13356277897)) (node (lf 7584210991) (lf 9076545764274534137878) (lf 7584210991) (lf 7584210991))) (node (node (lf 9731948680) (lf 9298023783451228373008) (lf 9731948680) (lf 9731948680)) (node (lf 7583834161) (lf 117661971955796) (lf 7583834161) (lf 7583834161)) (node (lf 9003002018649834291348) (lf 107761266884616) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 139104664461493) (lf 107764488110136) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 100615985488007) (lf 95667980976156) (lf 100615985488007) (lf 100615985488007)) (node (lf 101717107859607) (lf 891797947766325260) (lf 101717107859607) (lf 101717107859607)) (node (lf 9224371956932425629850) (lf 127552744914956) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 3227907) (lf 972867685371478052) (lf 3227907) (lf 3227907)))) (node (node (node (lf 11074084997) (lf 3391821) (lf 1099005860212703280) (lf 11074084997)) (node (lf 125356406571173) (lf 138549069316126) (lf 125356406571173) (lf 125356406571173)) (node (lf 532543) (lf 1107975678689460260) (lf 532543) (lf 532543)) (node (lf 6912794663) (lf 127553281785876) (lf 6912794663) (lf 6912794663))) (node (node (lf 95118293082253) (lf 83572547584016) (lf 95118293082253) (lf 95118293082253)) (node (lf 846771849111306380) (lf 131953073193006) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 15705137290) (lf 1044943975603830854) (lf 15705137290) (lf 15705137290)) (node (lf 70926084202601) (lf 891795194960723990) (lf 70926084202601) (lf 70926084202601))) (node (node (lf 46732801155093) (lf 85772107743256) (lf 46732801155093) (lf 46732801155093)) (node (lf 64324987412517) (lf 131955623329876) (lf 64324987412517) (lf 64324987412517)) (node (lf 135804116164759) (lf 8781388844198808289288) (lf 135804116164759) (lf 135804116164759)) (node (lf 135805928128694) (lf 134153572876356) (lf 135805928128694) (lf 135805928128694))) (node (node (lf 48932092846103) (lf 100066027552796) (lf 48932092846103) (lf 48932092846103)) (node (lf 31339772813337) (lf 882790748645785614) (lf 31339772813337) (lf 31339772813337)) (node (lf 14832803997) (lf 1107962482066325516) (lf 14832803997) (lf 14832803997)) (node (lf 3244303) (lf 8560262117887677497380) (lf 3244303) (lf 3244303)))) (node (node (node (lf 4765048839) (lf 3440987) (lf 9076689898154307928120) (lf 4765048839)) (node (lf 2617548809) (lf 100067101294636) (lf 2617548809) (lf 2617548809)) (node (lf 96718788228421268288241712) (lf 1130533259983028262) (lf 96718788228421268288241712) (lf 96718788228421268288241712)) (node (lf 7449976939) (lf 8707745989688981749780) (lf 7449976939) (lf 7449976939))) (node (node (lf 96216999387275) (lf 86871082516496) (lf 96216999387275) (lf 96216999387275)) (node (lf 91277957880799342247591950) (lf 117659824472116) (lf 91277957880799342247591950) (lf 91277957880799342247591950)) (node (lf 62128917192721) (lf 1130538761970434152) (lf 62128917192721) (lf 62128917192721)) (node (lf 111225898279995991998988336) (lf 108862657576996) (lf 111225898279995991998988336) (lf 111225898279995991998988336))) (node (node (lf 117110136316053) (lf 9297978751853001097240) (lf 117110136316053) (lf 117110136316053)) (node (lf 134702322573461) (lf 747682759421771784) (lf 134702322573461) (lf 134702322573461)) (node (lf 1549291054346960920) (lf 1044909887320358920) (lf 1549291054346960920) (lf 1549291054346960920)) (node (lf 9445872513900345131196) (lf 16509747280) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 101715094446217) (lf 9298113862040845713436) (lf 101715094446217) (lf 101715094446217)) (node (lf 105565532897432) (lf 137998642053140) (lf 105565532897432) (lf 105565532897432)) (node (lf 70925010280529) (lf 6051207674188580175886) (lf 70925010280529) (lf 70925010280529)) (node (lf 3473693) (lf 828753596270444582) (lf 3473693) (lf 3473693)))) (node (node (node (lf 9731907719) (lf 3285391) (lf 9003074065242245660740) (lf 9731907719)) (node (lf 7046832137) (lf 9298113870836938735660) (lf 7046832137) (lf 7046832137)) (node (lf 6778560517) (lf 138004279394352) (lf 6778560517) (lf 6778560517)) (node (lf 8389500973) (lf 127553416003606) (lf 8389500973) (lf 8389500973))) (node (node (lf 26939175854089) (lf 8855220860888101011472) (lf 26939175854089) (lf 26939175854089)) (node (lf 35737416622125) (lf 9298239977124063477814) (lf 35737416622125) (lf 35737416622125)) (node (lf 102762089264516544363790356) (lf 6789068426640514777096) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 16443662515) (lf 129753513033766) (lf 16443662515) (lf 16443662515))) (node (node (lf 30238650327059) (lf 86871887822876) (lf 30238650327059) (lf 30238650327059)) (node (lf 1499191) (lf 1130534357481406472) (lf 1499191) (lf 1499191)) (node (lf 680011) (lf 9445705818034183798792) (lf 680011) (lf 680011)) (node (lf 70926889525313) (lf 140753327095916) (lf 70926889525313) (lf 70926889525313))) (node (node (lf 10478164980977407000588) (lf 9297933719155262193694) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 2056383) (lf 1098963531296833558) (lf 2056383) (lf 2056383)) (node (lf 942187) (lf 6125057700878335901710) (lf 942187) (lf 942187)) (node (lf 3457325) (lf 9003083055948826001446) (lf 3457325) (lf 3457325))))) (node (node (node (node (lf 1204363) (lf 3547567) (lf 118753162035248) (lf 1204363)) (node (lf 999903581552459918) (lf 9298023791147809767454) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 12953559197) (lf 16375832692) (lf 12953559197) (lf 12953559197)) (node (lf 15906676933) (lf 82473304375316) (lf 15906676933) (lf 15906676933))) (node (node (lf 24740957921293) (lf 3359103) (lf 9003074085033454960744) (lf 24740957921293)) (node (lf 90673421238059478307651620) (lf 105564793733166) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 15638143173) (lf 1130512371275055172) (lf 15638143173) (lf 15638143173)) (node (lf 132507192090799) (lf 972859988790083606) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 3422740499) (lf 138548129792016) (lf 3422740499) (lf 3422740499)) (node (lf 3691421747) (lf 123159664394326) (lf 3691421747) (lf 3691421747)) (node (lf 48934106488855) (lf 127552476479496) (lf 48934106488855) (lf 48934106488855)) (node (lf 1135041812513849524) (lf 127555697705016) (lf 1135041812513849524) (lf 1135041812513849524))) (node (node (lf 6715326495144419672198) (lf 9297942725255005323292) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 135801968418967) (lf 1130531059214909452) (lf 135801968418967) (lf 135801968418967)) (node (lf 8389402717) (lf 140746884644876) (lf 8389402717) (lf 8389402717)) (node (lf 3350935) (lf 1098968476816900132) (lf 3350935) (lf 3350935)))) (node (node (node (lf 13221601413) (lf 3244369) (lf 1153051255569743920) (lf 13221601413)) (node (lf 1368103) (lf 8855220876281263800364) (lf 1368103) (lf 1368103)) (node (lf 4228243487) (lf 828753601303609382) (lf 4228243487) (lf 4228243487)) (node (lf 15638257831) (lf 135249863294996) (lf 15638257831) (lf 15638257831))) (node (node (lf 774698310208405636) (lf 6420169578360718196752) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 8707709974640019669132) (lf 105565196386356) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 5033730061) (lf 138004279394384) (lf 5033730061) (lf 5033730061)) (node (lf 70926084202545) (lf 1153003976569520150) (lf 70926084202545) (lf 70926084202545))) (node (node (lf 83418980840614172431630340) (lf 7084324427007554584600) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 64325255864341) (lf 131955757547606) (lf 64325255864341) (lf 64325255864341)) (node (lf 8191327264458147414166) (lf 6789149491433807593480) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 2056435) (lf 118760544075846) (lf 2056435) (lf 2056435))) (node (node (lf 48932092846089) (lf 7896071240443822080028) (lf 48932092846089) (lf 48932092846089)) (node (lf 4362543157) (lf 1071941932995690510) (lf 4362543157) (lf 4362543157)) (node (lf 794719) (lf 7969876222341210996748) (lf 794719) (lf 794719)) (node (lf 3178773) (lf 9076870031144286797860) (lf 3178773) (lf 3178773)))) (node (node (node (lf 13355786375) (lf 3440993) (lf 1098979471933440056) (lf 13355786375)) (node (lf 7046832167) (lf 7896071249239915102252) (lf 7046832167) (lf 7046832167)) (node (lf 11806492703664571351088) (lf 1130538757541249062) (lf 11806492703664571351088) (lf 11806492703664571351088)) (node (lf 15906726059) (lf 1098959680724140052) (lf 15906726059) (lf 15906726059))) (node (node (lf 96217938911371) (lf 6641602564839673528336) (lf 96217938911371) (lf 96217938911371)) (node (lf 131403384971407) (lf 138550545711156) (lf 131403384971407) (lf 131403384971407)) (node (lf 16309199059) (lf 76974940848136) (lf 16309199059) (lf 16309199059)) (node (lf 141303419363561) (lf 129753378816036) (lf 141303419363561) (lf 141303419363561))) (node (node (lf 6641530511650192507012) (lf 117657945423896) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 101716973625493) (lf 828747552714588168) (lf 101716973625493) (lf 101716973625493)) (node (lf 15101272279) (lf 1152996279987863560) (lf 15101272279) (lf 15101272279)) (node (lf 8658018415) (lf 130856380121176) (lf 8658018415) (lf 8658018415))) (node (node (lf 972861642219094152) (lf 123155772080156) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 516147) (lf 10403102742) (lf 516147) (lf 516147)) (node (lf 12987084341976450695248) (lf 90169483231246) (lf 12987084341976450695248) (lf 12987084341976450695248)) (node (lf 3408159) (lf 7305793449980110340134) (lf 3408159) (lf 3408159)))) (node (node (node (lf 10268778629) (lf 3482023) (lf 9003074066341757288518) (lf 10268778629)) (node (lf 3154485291) (lf 8855446056262632734764) (lf 3154485291) (lf 3154485291)) (node (lf 125358554259588) (lf 138005084799024) (lf 125358554259588) (lf 125358554259588)) (node (lf 139104396091621) (lf 135249997512726) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 44531361882121) (lf 98965710602256) (lf 44531361882121) (lf 44531361882121)) (node (lf 3288719377) (lf 123158187999296) (lf 3288719377) (lf 3288719377)) (node (lf 117112149942421) (lf 8707529810309797806088) (lf 117112149942421) (lf 117112149942421)) (node (lf 2007157) (lf 140748629475366) (lf 2007157) (lf 2007157))) (node (node (lf 87421443301523) (lf 86871887822876) (lf 87421443301523) (lf 87421443301523)) (node (lf 65424767508503) (lf 1130484879725854732) (lf 65424767508503) (lf 65424767508503)) (node (lf 1810635) (lf 78074720927756) (lf 1810635) (lf 1810635)) (node (lf 141304224686273) (lf 140753863966836) (lf 141304224686273) (lf 141304224686273))) (node (node (lf 103914386137229) (lf 95668115193886) (lf 103914386137229) (lf 103914386137229)) (node (lf 1400987) (lf 11141341222) (lf 1400987) (lf 1400987)) (node (lf 1990885) (lf 78070694674446) (lf 1990885) (lf 1990885)) (node (lf 3391797) (lf 891813885987192880) (lf 3391797) (lf 3391797))))) (node (node (node (node (lf 2483101701) (lf 3293509) (lf 134148203872304) (lf 2483101701)) (node (lf 6778429477) (lf 138549069316126) (lf 6778429477) (lf 6778429477)) (node (lf 16980091061) (lf 17181925504) (lf 16980091061) (lf 16980091061)) (node (lf 15369543845) (lf 90169885884436) (lf 15369543845) (lf 15369543845))) (node (node (lf 1946263557) (lf 3473791) (lf 1946263557) (lf 1946263557)) (node (lf 90673421238059478307602444) (lf 1425454) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 127557845958852) (lf 1044942876092203076) (lf 127557845958852) (lf 127557845958852)) (node (lf 1080995317913796782) (lf 1098960780235505686) (lf 1080995317913796782) (lf 1080995317913796782))) (node (node (lf 12013723795) (lf 8855446040869469945872) (lf 12013723795) (lf 12013723795)) (node (lf 16308936883) (lf 1835104) (lf 16308936883) (lf 16308936883)) (node (lf 103366625961301253300994070) (lf 135249057988616) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 2023543) (lf 135252279214136) (lf 2023543) (lf 2023543))) (node (node (lf 7896026205551489900678) (lf 7822230220953321111580) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 9076653869361651925158) (lf 1130537656284774412) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 6241820701) (lf 8560027917512914272268) (lf 6241820701) (lf 6241820701)) (node (lf 3449251) (lf 8707691955289546227748) (lf 3449251) (lf 3449251)))) (node (node (node (lf 1105927) (lf 3539285) (lf 1153055653616320560) (lf 1105927)) (node (lf 127005875364007) (lf 7896017206044386557996) (lf 127005875364007) (lf 127005875364007)) (node (lf 12953575599) (lf 891803996086911014) (lf 12953575599) (lf 12953575599)) (node (lf 16577781959) (lf 882786895388868628) (lf 16577781959) (lf 16577781959))) (node (node (lf 1171471) (lf 85771570872336) (lf 1171471) (lf 1171471)) (node (lf 26941189349391) (lf 8855301945472603127860) (lf 26941189349391) (lf 26941189349391)) (node (lf 7315431437) (lf 138005084799056) (lf 7315431437) (lf 7315431437)) (node (lf 62129722695729) (lf 9003056025554968707094) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 99516339626131) (lf 9297933715856727310360) (lf 99516339626131) (lf 99516339626131)) (node (lf 93091568025198314593337364) (lf 9298240000213807661152) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 9076798001593970114710) (lf 8560036922513145774088) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 14020102025498824900668) (lf 134153707094086) (lf 14020102025498824900668) (lf 14020102025498824900668))) (node (node (lf 10330573028832560988168) (lf 116558702215196) (lf 10330573028832560988168) (lf 10330573028832560988168)) (node (lf 106115288719541) (lf 10403086356) (lf 106115288719541) (lf 106115288719541)) (node (lf 778271) (lf 9445615748240659480588) (lf 778271) (lf 778271)) (node (lf 3162391) (lf 91264834207782) (lf 3162391) (lf 3162391)))) (node (node (node (lf 11208417415) (lf 3539297) (lf 8781695115361749106744) (lf 11208417415)) (node (lf 3825606693) (lf 116559775957036) (lf 3825606693) (lf 3825606693)) (node (lf 1153027620231151800) (lf 107762541953072) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 9224444023324234301610) (lf 9076897043945958047764) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 783705509597364358) (lf 7822194185559232315408) (lf 783705509597364358) (lf 783705509597364358)) (node (lf 131404458745999) (lf 117659958689846) (lf 131404458745999) (lf 131404458745999)) (node (lf 16309182611) (lf 6051171642093026263048) (lf 16309182611) (lf 16309182611)) (node (lf 140753663541484) (lf 140748495257636) (lf 140753663541484) (lf 140753663541484))) (node (node (lf 7822230220957683957892) (lf 116558433779736) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 134702859460757) (lf 891797947497889800) (lf 134702859460757) (lf 134702859460757)) (node (lf 123709622493337) (lf 9002839845076273135624) (lf 123709622493337) (lf 123709622493337)) (node (lf 2105473) (lf 129757942218856) (lf 2105473) (lf 2105473))) (node (node (lf 972878684850651272) (lf 6420241643651337650206) (lf 972878684850651272) (lf 972878684850651272)) (node (lf 1564861) (lf 85222217875478) (lf 1564861) (lf 1564861)) (node (lf 141302345474265) (lf 107761669537806) (lf 141302345474265) (lf 141302345474265)) (node (lf 3522847) (lf 1044926379995037734) (lf 3522847) (lf 3522847)))) (node (node (node (lf 1006739467) (lf 3277175) (lf 1108004263508508752) (lf 1006739467)) (node (lf 15772000427) (lf 138550008840236) (lf 15772000427) (lf 15772000427)) (node (lf 179227241013254) (lf 882806692436803640) (lf 179227241013254) (lf 179227241013254)) (node (lf 1135039063399416036) (lf 8707601875600417259542) (lf 1135039063399416036) (lf 1135039063399416036))) (node (node (lf 10035389090457605750796) (lf 100065222246416) (lf 10035389090457605750796) (lf 10035389090457605750796)) (node (lf 62125695688721) (lf 8855392024062220468288) (lf 62125695688721) (lf 62125695688721)) (node (lf 134704738771093) (lf 675614716265152520) (lf 134704738771093) (lf 134704738771093)) (node (lf 68727329169461) (lf 655408) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 100615985504407) (lf 7084324429206577840156) (lf 100615985504407) (lf 100615985504407)) (node (lf 93696104730989123407855654) (lf 747682759690207244) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 1827019) (lf 82472767504396) (lf 1827019) (lf 1827019)) (node (lf 141304157569216) (lf 7969741127546529169444) (lf 141304157569216) (lf 141304157569216))) (node (node (lf 990895282651873428) (lf 98966650126366) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 4362575925) (lf 12349300792) (lf 4362575925) (lf 4362575925)) (node (lf 133056612319460) (lf 828740402130911246) (lf 133056612319460) (lf 133056612319460)) (node (lf 3424567) (lf 1071957873766367280) (lf 3424567) (lf 3424567))))) (node (node (node (node (lf 4630814725) (lf 3227975) (lf 1108004263508508720) (lf 4630814725)) (node (lf 10773348927599370608644) (lf 117658348077086) (lf 10773348927599370608644) (lf 10773348927599370608644)) (node (lf 1564735) (lf 882795697320525860) (lf 1564735) (lf 1564735)) (node (lf 7047274567) (lf 107762072190996) (lf 7047274567) (lf 7047274567))) (node (node (lf 95117487743115) (lf 6715299469142098378768) (lf 95117487743115) (lf 95117487743115)) (node (lf 103915460010125) (lf 9298113871936450363438) (lf 103915460010125) (lf 103915460010125)) (node (lf 127557845958792) (lf 1130534361507938372) (lf 127557845958792) (lf 127557845958792)) (node (lf 1974385) (lf 9002839852772854530070) (lf 1974385) (lf 1974385))) (node (node (lf 1220629) (lf 138548129792016) (lf 1220629) (lf 1220629)) (node (lf 1089971177462849682) (lf 8855401042256591503444) (lf 1089971177462849682) (lf 1089971177462849682)) (node (lf 119311441649815) (lf 6789140484234552836104) (lf 119311441649815) (lf 119311441649815)) (node (lf 13798700558169410289718) (lf 118760409858116) (lf 13798700558169410289718) (lf 13798700558169410289718))) (node (node (lf 31337759301653) (lf 7084369465202851627036) (lf 31337759301653) (lf 31337759301653)) (node (lf 9076653868811560468630) (lf 10403037198) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 15101305045) (lf 882782497342357516) (lf 15101305045) (lf 15101305045)) (node (lf 3178761) (lf 8707745998485074772004) (lf 3178761) (lf 3178761)))) (node (node (node (lf 1543626759) (lf 3211609) (lf 8707746009480191049784) (lf 1543626759)) (node (lf 126456052375686) (lf 9297969755648862617644) (lf 126456052375686) (lf 126456052375686)) (node (lf 12819226783) (lf 972868789379727398) (lf 12819226783) (lf 12819226783)) (node (lf 1621357445551800420) (lf 1071938082557001748) (lf 1621357445551800420) (lf 1621357445551800420))) (node (node (lf 25840603750411) (lf 6346391609265000529936) (lf 25840603750411) (lf 25840603750411)) (node (lf 61026049810447) (lf 1474612) (lf 61026049810447) (lf 61026049810447)) (node (lf 12249124504285802430476) (lf 1071984265065775208) (lf 12249124504285802430476) (lf 12249124504285802430476)) (node (lf 70926084153425) (lf 91270471270436) (lf 70926084153425) (lf 70926084153425))) (node (node (lf 99516339658901) (lf 7084360455804573614104) (lf 99516339658901) (lf 99516339658901)) (node (lf 101716973740181) (lf 1130480481410842632) (lf 101716973740181) (lf 101716973740181)) (node (lf 53332287348761) (lf 9445480638052814864392) (lf 53332287348761) (lf 53332287348761)) (node (lf 141304224719085) (lf 15570108496) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 119307280507029) (lf 138548935098396) (lf 119307280507029) (lf 119307280507029)) (node (lf 864792845495992472) (lf 1130494775867523092) (lf 864792845495992472) (lf 864792845495992472)) (node (lf 123160269340830) (lf 1098955282677628940) (lf 123160269340830) (lf 123160269340830)) (node (lf 3490073) (lf 1071947978161651750) (lf 3490073) (lf 3490073)))) (node (node (node (lf 1122313) (lf 3211625) (lf 8560181070686570725444) (lf 1122313)) (node (lf 7046897701) (lf 138550008840236) (lf 7046897701) (lf 7046897701)) (node (lf 140750441906360) (lf 10402529328) (lf 140750441906360) (lf 140750441906360)) (node (lf 8389533805) (lf 107762206408726) (lf 8389533805) (lf 8389533805))) (node (node (lf 1187857) (lf 9297933711458680799248) (lf 1187857) (lf 1187857)) (node (lf 1071961176664260750) (lf 8855401025763917086774) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 48933972254741) (lf 8781289765007005958152) (lf 48933972254741) (lf 48933972254741)) (node (lf 7986896979) (lf 108862791794726) (lf 7986896979) (lf 7986896979))) (node (node (lf 17044108140551) (lf 138548666662936) (lf 17044108140551) (lf 17044108140551)) (node (lf 9002857885867424759956) (lf 1044920334828765192) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 778333) (lf 1044909887320621064) (lf 778333) (lf 778333)) (node (lf 8657969249) (lf 140753058660456) (lf 8657969249) (lf 8657969249))) (node (node (lf 1302683) (lf 94568603549726) (lf 1302683) (lf 1302683)) (node (lf 2056381) (lf 85222218137622) (lf 2056381) (lf 2056381)) (node (lf 140752589668572) (lf 130851414065166) (lf 140752589668572) (lf 140752589668572)) (node (lf 3457321) (lf 8707908129171172032550) (lf 3457321) (lf 3457321)))) (node (node (node (lf 13624254603) (lf 3219847) (lf 1153049056546455632) (lf 13624254603)) (node (lf 1053937981860438154) (lf 100067235512366) (lf 1053937981860438154) (lf 1053937981860438154)) (node (lf 15503777927) (lf 1130522266074546232) (lf 15503777927) (lf 15503777927)) (node (lf 1135037413930598572) (lf 7231871356900223533078) (lf 1135037413930598572) (lf 1135037413930598572))) (node (node (lf 79724123619464) (lf 105562780467216) (lf 79724123619464) (lf 79724123619464)) (node (lf 35737416605713) (lf 117660629778496) (lf 35737416605713) (lf 35737416605713)) (node (lf 8117540287063797563540) (lf 90169080578056) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 139104664576213) (lf 15972810800) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 118209782161559) (lf 8855211860285916020764) (lf 118209782161559) (lf 118209782161559)) (node (lf 135802102669491) (lf 828747552983023628) (lf 135802102669491) (lf 135802102669491)) (node (lf 2056403) (lf 101164465455116) (lf 2056403) (lf 2056403)) (node (lf 1157563658807279808) (lf 9002758795676143108132) (lf 1157563658807279808) (lf 1157563658807279808))) (node (node (lf 10551960965571011592206) (lf 7896026205547059920926) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 4094074925) (lf 16845946950) (lf 4094074925) (lf 4094074925)) (node (lf 7852630117) (lf 891790796914212878) (lf 7852630117) (lf 7852630117)) (node (lf 3522875) (lf 107757508788272) (lf 3522875) (lf 3522875)))))))
set_option maxRecDepth 524288 in
private def p38107 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x18942868478a3f3145436e871ea3ef204c40e47db90921f6a8f9c82323e618fa8fac5f50d39147628e851b0b0d47ce4248860a3e317d438545358c02137423445338a6615d429a51ef8a9a47b62668530a3d7137c234439d8c4a145423c439b87360f841ce51e98e160c5c34047a790ea1e9a8f3c009000a063a3dcc00503210d9643387b886c30d941ec8360a3cb167c8f1c5b90bb5446e02d911aa3c305e42de8530957705042d385009467477c55d84071465477e1fe83f707f228fa0cbc1971c3a06ac7864197835206bc7124193832e00340c951dd875e474a8edd1db23ba3b3412e8f0ea3bb09841348ec2a3b7343c682825f19fd3b5e7b78ed7066238c28eccce31a2a0cc467f51d7805a08928eac4250b6245ba8e9c941076a2ae28e8d1d11c4a3c340cf8e64a3a3474470e81a71c1d47460d681a11cb91c56088814e8e1f167c2aa85da8d031c542f7870e8cfb1a042f6867ca39f1db42ef51cd8b32024c8b986670526472e44487e790de1f9a8e4c7770bc113be27785868d2b192c34a40ab80f602aa8e3c6e30e19471637186130e19083e1ee83d70b76083a8e1c43d087e09028e0c43b072946fe0888190a37b17ac8ddc5ed0d2946e6824904d0d42412a8dbc11102a946d603d80ae8e571cb43bc47278e4e17cc39551a9a02640543509010a1cf077c8738586827304e48d451b38c7209028d8c437225d178e2cf846e8bc3178c2b585e0a35f226c3ffc3d5101e1ffa8d6c379235722543fbc87b0fed46a62d3844ea34f0e2c29741f983ba07e28d2c5bb0bb5468e03d80aca343078c0ee80aca33f133c376519d80f603528cdc33f029d466613a8010a32f10dc22a51958c4e11da8c9c31307e9464608c851b09b1463e31a918d809a08f2416d1831059206e40d887d0f3d462e006800f01a9462613982d8a30f1394443883590f620d28c2c6290c89220e21184468f27220c3c9884d0b99460e43e881a914b22948c18ee504863b328c1c25b049e3afa452cec11df6092476c489d914a227c0b5889ca30318d42fb517f8e5e1b942c3517da2fa03c40718dd8a2fb35bc0758d84a2f71c243a440b582220542058c0b1000e02d28bcc4c301ed1a6e21e869aa2df45bc2e6517783b610ac0b08200a2af108c8ab51758e0a1bfc2fb5173880e199c39d51718b9e45be22584bf90a62154405420d83be083225dc4bb0ac212fa85ec5990cbe42f28b6c75916691d2e0ec85cd09c207a20acc72d0e921d2c371860d0bed054e0a9800902b11e16013845f8c2a0d44115445d88be0f5c22e478380061e143c1516b8ca2129a8b4c07f015d459e2e791658ea6458e858884a8f7b21ec3de5161870e08fa3dac4f70ab91e363c687b4a2bf18bc11f515d8c0e19128adc31b07e945661898396a2af0ff42255155801e06428a9d09d22a3024c4c0514f822206528a6c0350021452e307846ea29309cc15347b190fe1ec25d8c78d10e12ebe5d88baf0b0d451e37187288fb3044c1fa478f8f1e1f62043c1e3010d210643388408faf18cc31d82da8f3b1f5c2e7879d10ad44d600781988f9b44d43e651458d060b7a8a1c84b0b9d4506308867aa27f003c0c7513d8c961a4a89dc639047d44e6088818ea143168c8505137883207da89ac891109544ce0a58139002144c609a8145002144be13982de83ef169c0fb512d8c6e1202895c83d0b9d44a631d8480a24f18ec1205125881e116a891c41108b5445e0ee91168f67219c3d951218dc61c2a88fc5a1082e4476396874a902721fc409511b8c7608fa41cc891107144663e1884c8fc722143f1483da172213241dc85510791e5e3cb883aa21b07748865117881e07e288ac40d21dd20fe2a1881310fe20fa889c17903a944362d4910ca223204c43f885ea21f077c0f180d4a21b10740fc510b8c9619e2435c86b0d8d44263f8887b110d441e3188692a20b09cc16d51038bd61c92880c5f30bea1a4a87fc5eb0bda1a4a87ec79b111543ee044865921dd223e31887248d93220c330879310da1b22435c88f112221aa87cc0611a05437e20290dea1ef42c444050f5881a1152879c3bd215543c61cf83e905c543be13982aca1db435422447998f321eac07b50eb900a1f0e44287c2a1d3435422350e7823208323f7c8850fdd43962658518a17742ec36450e38616112a870c11f0dde140286fc59d0cc21cea86ec31321b709cc20983f4a1b307642ce81e8a1af047c0d950d5a1722012869c415027e113a868c1f903ea10540aa50cf84623b62866c59d0e71432e0a381d68d37077c0bb820c8d33428c22640db8d3217c434d40d981b2002c06d50c99136111c406c79d1019431e44b87eb90de1faa862c4370eed430e0888010a183077c10750bf899a140285ec6c70e7642ee43690b9910a220a85bc803216b22443e650b391321f5642a87d4a163224444750af81120ab2856c3d9072d42ae2058454a15309cc853c4130551429622590a3911e224440150a1883207e284fc42307f60764173844b011e202c0f5879b8f361f223d4c7c3110a1ea26decdbb1b421a946de509d8136024446e509b8bea17b420e85a9089e07dc3a6813f0e2107de0ee814103ed113e0ee81f6889b113c1e5844ca13307642c883fb03d1425e0ed85b1084a08022e9c4c1163117462e9855f0ba142561d584210899424e32b83ef0b0d) (ReplayFast.packedGroup 6 0x1e62e385c30b8a010c31291fb0a1a207c41087a710ca1fb406180c10e3e01e42f386df08661e44260889310921d4a442c885161d44a68948ec509263b32894c5472252000492d8ed50a1a2c4a8a3c6c31d8144a676082651d8544462f886769f4b0ebc4784f7580fa09fa2a3c5471d8d39ce7d28e72902312a43ca47dda3d6444431f45478002013489440418872116a000cdcf1d7e3b24940854700823dd424a84931d823b147658043232a20943ee8627057208cc1b3881f0f4e20440608001103a204c29a91471cb145ee35e86b11da2150c767514786e6451a7bacec1049e3b32408c8110185219e4ae853f165d151e2a388a4908343fc8c2481183fa219c11945438c52482a020cebf0082465441088411eea072c0e081c71022124c7658ec51cb2143c2a18e169023072c238881125253dd6760824b1d85010675f8041092a122c0e5917a80833dd40208547891a3b1a020d29324d601042a352939f0e3e9e1278fa69eeb21d42468f74a28f3b548a38ed28a87137c0d08542a5231814322528f8982246a2a2d1fb0a1a1512946c7c3213149b61c58726a46f0f6c0fc48118382204240ac5fb0c7d204629c90f116251ece1be81948a170d4c27e40418382071c766804103363b2491b80891cb22fa470b801d23d6137c0868811102a1e043d9884100f2142a91bd26d1d91151e2438ec48a1748dc09685470a8610042c881eb0b86142c3ca87c0a51718cc24052898b3e13fa943ce171d8606b4765528582760472300c60108d14a0e1eb839e8f0f1e1c060528181d63b0293fcec324ef49dc766527d881e113a93dc43904113ea628a8fa8a4f339d42868e7aa4ef09947604545904221042a250f1a1e23b1a93ac315023949ce31592329f070c6408e487590ea3e547b9824f1f051e1e3d38786a4e315dc2ed4fa58a1e14447d2526f8b76082a878cecb0a1e39627c9c43b21e13e1650183a513ed3dd67ba8f9304963e12936c4b31af545ee8bd8f92a4d73e8c7ba824f1f0945ae03f916aa4c3187c23b51dd8c3e1b0c23b91cd905a13228cdc35709f945ee7c282651f45434604e8010a137440492950938ee61172448c8932172437a442c111237e065443fc43d10fb16ec860487b8c5244f243bc5a303e921d643a8f8904963de243ac25304ca3dc2437c6350479219e1b3819290b71ecc00147b783421eda3a5c5910e95215602b926090a7077486848498c461a32423c40723992116398909290871cc484d482f88864772415c1132335203e396917a83d307640f4420383b6080a0f5c1d903d507b60ec81ec83cf07640f3420583b60812100c1db040107fe0ed81fe8f97203c3e547ad901e1eb2414c85510a5200642a882a8f7f21543df47a390021e8a3c5c8490f15208e4248822904f21bc41447df90de1f7a3d5c86f0f55008643d80208fe321ec3f84791910a1e421eac88507a91e2644287888ff72214413479591221e523fac8910fe90c4643383108fdb219c43b47e190ea20ba138c87f04e11e0643e87808bd3216c2f44569908e15a23cac8430ad11e46422856887ab1fec1ea43118fda0c42138c7e104e100863ca80208f131e4401040038f12000a3c3c78700051e063c080028f171e2c00152698bea19e2914c1dd2451141e0218506a4cf168c8d251e58a9247928cfc72f233d46560239194a4cb10dc87a50a183ba428208ec1e102391bb639786ec83e707740f941f583ba07d20fdc1dd03f5195e39886568e931cb43a447478e5a1d1a105c1df041508460ef82108413077c104474d8e5a1d32866c40921990e4e02b8392a3fb015c8fe512780b6449a931c3e907c60e5a930c193019a08e292fc4cd0a5949760b780108563031400842ab85560f6c1585259809e1202350c6a10c7d0a9615283f4a3d700748f550dd8c9619da43cc87910451ff621d90dc8f931f241ea88550ff90b36026918f0c6a0b341699258a4b7013490647dd90021f7292cc23f24af0dec1fa525585e624ea929c6310e4544ee039800701ad0e4e1c9913aa4a30e24927c63904754936272924b909a20ce4428832a3d717f48f55249a1d61112923d17f0b0e046426c44f980b644a2277c4f909dd46ce02b8393236548163069204a48b143c23c5243870e446a920c07f0b0d48fe02a8480a41b18e490645298e6a2cea291c5290a4513b6276858690b31a342f4886310fe21628b3c5af22cd48f631086470e3e48ee5d888728df7180427186fa8f4b21f43d2486590ea2192290c1c50a4148e600780dc8ff322443fc83d4a46f04340d084df003a04ba91ac41306c548ce3718722a463181432586cb0cf5141e31184768a07140c2b68506a45f181c3679184a28f18ac8a3522d88ee48ae06087a7103d48a62d381f4a44f181c912c62b0c89488e1f482d8a443191490fc5f704f61a3c16f521d886a0e541ec84548f6f007426f810d08d205b4408887d0f6d1486290921b8716064a1a5c35307910cfe1a5833f07e948663048498a42f0df41fa47db8fb6208a291c5230b0d485637383f4976321fc42c85e890f3212443c48179762205a909c8230d1a21244345211801e02ca907c2bb0d1948361c4823ea29f06f48a746978d9618a434b520b8d9644f2904c0890211481e8f88676a40b1b8c39f870aa4071f0c3e7520184f60fd28ffc1ef02ad47f63179160a3f7)) (q (ReplayFast.packedGroup 6 0x18b424053db8b224f229ecc43d02ee08229ebc5bd02f2082a9eac5bd02f208329e9c43d030e08229e8c59127924f3e88c85cca79b16449e493cba232173a07bc5d101ee1eb63d68856879b080c14bc7cd0b990a4614b83cd05214f26202808f03d54f1e2f585f10cfe1b529e2c64d094d4f0e20e8748a77b132c29e84e8a6eb16a49ba53b58b524ed28f4d1e906b54ede1fc82e727791c4e2fa8712895316a49db42e18ace12a427342dd85c20f8c16e53c1828248a29ccc415273145ce2c6931f22e54efe17293bd84de0a4a81bc681206d498e93182daa777182c11653b98b46434a9dbc13f276b107422753b38b7215442ed538f8b424e3a9d8c2e50fc94ebe13782e9108d4eb63ab845ca757135408e53a9881e1fb29d3c4110ee24b4a9d2c41122394e8e208877108b54e860298238a73f0bac137866301360a4a9b5d36b110d4e76343939b886616dc3a94ff99fea1cfc7fc5399827e07ca435c4c110d54e5e3088228a65f047c9975395886e43ca9c9c40503da1bdc3e5888d26ed4e463b88749223a4b1e30692c70cf54e3e3b8911ca71b166439d538b846a0f129c4c2eb264d4e1e37492caa70b102c9815145816e45129c1c05704711f961ff830f074a085419987e5052d4e063088226a6ff08c41615109a2120cd297ac59f25e94df625e85650b914dee17e8215051e0f4c19a53798c2a18443a653778cce166439e5375883a4472988c59922e545a6337916926214dce20e81f68fcb1fc43f253718dee4c2a9b7c11f09cd4db62dc85dea6d720d42745369846a47029b3c67126cb19ac2fb5363884e1d4298dc60d0ced1fb621a87ec90db100c37b87388a3320ec28c46c790d61b1c2b2931b10d94d8620c80a703e604c409e806523324cf29a1c41b26854d6e052935aa6bf0ebc1838446a6bb1a1c3a9535b813e00429acc31306bd43a68748738a6af435439d53558b464284227802b014204c4008530b88064c2c39c53538fee1f429a1c5a126854d4631a823aa69f168c227534d80a60b7a9a5cbb110394cfe20c933ea693134408e5347848e3eea9a2c7cb106d4d0e3b69320a6831db42f0533f8b464baa99ec0a703e60ab4153813d26714cee15393398c2208aa99bc4090b3a196439d5335881a4c0a999c4cd0a5d4cc6053910ca65f1bbc1af437784620dda996c5b90aa21772995c14706bd4ca60298010a64f1a1c43553258bde4b9a85ec4c521790ad615a8376a647012406e53218ce6447298fc88b1052172298ec3530d0121ae4358752a6371fec25e53198b761a6a8e5d1cb051d0b163f582c4a62f104498152f9887e4be298ac4330ea24c4e859820296371dc458d5311a2fe1c42987c71d165d4c3609181e8a617442419b530986c60fa41545307829a113a982c66713a54c0e21b845aa60310dc16f52ff8b4649f297ec71d0ea14bee2ba84fca5eb16e497a41ed87fe164c04d812b03d94be6066887ca5ef167c2ee52f58a921772979c0cd05bd4bc6317823a907720ec44c52ef8c2a089a976c4a70b0d4bae05381f88f771f0c3dd52e98c1a1c34973c5f50ced4b9621a83b721554b8e27b8680a5c3199c59d52df8062089296ec15b0e2e0e6296dc60b044d4b662d19116a5af296c04d89baa5ab168c0fc52d3886a0eec22c5179812602f4174820322f21eac3e94e81807200ec01e8e80a5a306ec8df52cf8c164b36013822883e300ac0ab81dd03e2161a861c05121854b2e089831ea473014491c8198a59300b4084460189c61802424c05310914b1e2fa8710a58b103c22a52c3805a08a2960c80308954afe8fb9194a54b00c495252bd8b7a430295dc3f525731b9c18f51ff805647fa95bc617006a45ea95ac23d0ffa08fa8b0c05722c10d560188355044a106438a52b3806218541ac822aa563185c01a846ea55f10d487952ad84fe0fd2955c65304fd4aa62fa85ed0e214a9e088834f02a947ee01a91faa54b182c951c34f04554a861898398a53f015c8fd529d87060f1a94dc63b0479206e311803d002603bc23b881b00c50a7e1a4829e8ad320d42b452998c2a08aa94bc31308760e6294ac56b0a614a4e2f58228a50f104c8775281828e42fa93cc173023949de013804d23f549ae3058228a48b167c27f922b8aea176a14fc29f044947ee317860b22f708fc11e822b0ffa08a28a3c617045544a61f182ac9f53185c11447dd8bfa1f726e7c04b038201ca5f4c02704492c3e48a8919110b14ec488486f82220ac48df484985aa21ba278d2790a1e3ea2276c4f109d920860229244800300046e747ed877611523f0c29d0c9e3dd23d3c43508ad141e0218507057a48aa3a0c6c30d523e3236fc31306b5179e31c823c8b8f14fc48a454784f617da2a2c11d002101e6288871e8003151c0218ec9000201e42a2925b1d963b5424a84910c4a3b3476284770bfa460c42e91470c7d17168f984768b870af4346454580f23b0c765849524ed13ee3a08680818713ec23740798a8e010c76484710002013429c912908c2125c317823d047e0acc1b385450186496c5f48ed523f601e440f87e1099245ec7604545a5023b22061c0010a8e11c4764804d0a7244a4230849700863b0c2e180c31d8614e428685450336069c94388851cb1170e5f4804d0c5e08fc1b3823d056614e4238807901873b541c990f11cb224540d3807112b5) (q (ReplayFast.packedGroup 6 0x13402b805b24a2040c5c588e505da23fa5c5c57b0b0214dc5eb8c5b18e214544844b7f87de2e1c1f282df08c22dfc0818bf3175e23925bfc01716ea124c5bf4b878d96005c5ba8b4317e6099c6034b75809a2dce5f98c07049e2fba5a9cb531856099c6214b53849a0954632487b84c630ba42dc85b025d118600b8bf316e6038c0768b9f00922d0a00bc46116a62dd400b85431959005e00b81e103c621ec5ba8bf31707096c7644b7597e6118400b8b7116a6150c5b981e103c60044259802717052d4e600801703c2078c43d8bf3002e2d4c5b88b751707325c12d8c1e96eb12cc5ba825b17192d4e1f783e516a618bc00b823d05be07840f181df01aa01b40084b7f98022dcc2598bfa96db1b443224b5f97d6095c5fb46978c961a5a5a9cb5317e62d7c5bb824316e92d7e1f283ef16be0b641ee8b53054e300400b8bf316e212cc5b64b7183c2078c014801096db307c5d38c33050a0ae45154b5f96a62fcc5af940108c20f741f78b53054e48c25afc3ef07ca2e0a5a9c1e303c2005c43dc0270021006601393fe802f2fcc1f783e503c6077c00b8b5b17160064659887b05b630ec06e82bb167b040c472487b97e6505c5af862f00320fbc1f2823d281e0b7a00cc46117e6505c2a18b5e802f2cf443d81e103c6005c8a6801890f72cf463d887b170e2fcc5c58461282e2d7c5a986190c46482c5c94b53807a11dc126825904c620945bb8b7516fe1e8c95291fd00c62db40ce8b7090f72cf45f9941718f62d7c23084b316a6323443d9231049a09641318c33178a307a43dcbf3282e31ec5af84b316a621ec59e8c8d171611841f783dd054e2eec365824d04c630cc5e2cc77254a47f45e24bbb88c22fcca0b8b5f0c0a242c0818bbb0c8921ee2308bf30d3e1ac443d8c9c96a72cf45f9941716be11841f781e107ba07740f1914d054e48c45a992d70d6209646124b53a4621b440f181e1229a29741428c2518521d3c5a38c1d241a309a59ecbf3282e2d7c23083ef03c20f741f281e303be2cf407884b316a645341538b4524620a145b286b114b62354368810316d6037416d874f16d2095c9068b4e978b32745e28bdb033a206a5afcb8d16be32b40f081e30966325c8a6858498f7505c60394090af616042428c7b24861224906853127b931ee2428bf3284e31ec1318b7e98f7098c63d84b318ed509e2428b3d284e2d6aa04d40916b62cf45f981e103c62d1c8a6942789662d4aa04cbf303c2078c1268b4716ee30ec8a69408a84b30eca04c4b318652d06a0b8bf316822d7a640c26319012e0e16d94088033004c00c8b82a8435084a1188d305d6240aa11c2e705ea236aa10c8cd11ce0c04471541f8c0a19ec2f88644983b09641318c1ca83b18bc3224017802e004c5ba541b8c521a4aa0cc09b1199505e5f982671685505606e80fea82317d433f4b8b81e603b45c5540f8212443a283c07701c6141a916c0432459502e0198714a7f7192c8c052218492306a285c1e103ba15cc2c081510a16053a648c221054d00ee01e803b0072316c615924317ad321e134826118a64a8c60d4c21858230aa5ddc3ef07ca078c0ef86290c5e0b6c06e4b578be219fa422c75d159d11865f98c0b27fe11845a18845005212dc5fd484599222cf2230cb7327fe11844224b41849a310a422c267096e325c01a858584b2308a230c25908c2017c5a381e103c6453412684b71865118613184610c520f741f782ad07ca212411e88450c1616142fa9220908b12d4764458583c2078c8a6860b23024fec1f58581241a2d5a230c3dd07de0ab42c2857b07ca15cc1f58581108a502c16d846104b2099c1318c211682309465f8bbb190d30861f5858116ea2e345bf8bbb8c1618bc9068bba968315cc2c293ff0af6160442283ef07ca502c16d846104b2099c1318b4107ba0ab461084b7192d308661093fb896e31da610c62f07d6160490694110c162eee2fb8b57a7f61bb25a0c03500662dd46118bbb281e1214610881b1d9111861f783e528160b6c2bd858127fe0f741569417167a0a24a0c8461282a096c12b8b5f169e47f49068b4116d212142478b570a5e145452c5419a82e2cf425b8b52a82f4ffc648c02919215056a0a803500522d12a0acb53004e307aa07c1e103be066c0d4819d183a2f441c3818ea817502ca078beaa82716c41e6540fa81e502c5a3825904b608f43178b5ea81f2dcc9ff940b0052503ca08c4b7183d503e014825b048612dc64b8c33281b18bc11e540b83c607848a693ff004e502c59e824d16ee08f431782671719502e25b8b53049a30cc11e862f04ce325a5d7cbaf057a0ae46244baf8b0a15ec2b9858117420aec5d7540983c6077c06e540784863b22a02c3fb280710942244c91992212d42588b8299232e2c25b8c90983350042498b479832090c12c8b46983330641268b44a803500412d824f18315006611824318854ffe0f081e300214ff60b181fe901f169420b880ea56f18ec02d92b6a7f70d4411353f9813607aa9fbc60f0c1a13f29fac7690b1e43b439d53f38b4e020c03d858707be07e29f8c59126194fbe886802b276906260c1818900214fb62d781d90b221e429f5c4cd0a9613fa9f4c27905bd4f9e33786690bed4f9638087070bed4f8e17d806101f54f8621e85bd031608329efc5f30bd61c429eec4a10932) (ReplayFast.packedGroup 6 0x7ea8abc2f322ad30ae2d38c2a899f133c27e5207901a11228ffc5b50405211e1fe9311108e22341e8880d0895477621e83f4a3871f9c9db51a182b607428bcc2770cad320620a8c80a25705ac2da8200a177197c26290bb2247197c9c6510f876a1132157c3e9055d427620a844e8447104c1118fa984e60aa266dc09327c51a3e34786910bed3366217917899af10c49c44cc597d64d82614c5a7185132fe07591dc8ac307749f942e18ac20b82659c3fd27e92e9e218935c8d4316b45d3461b8c361a82656c2f32845329e2da93fc993b16dc98a4c9788024c323d9c1170f65314e2028c52984716dc6114c1b885a306a5cdc409173521b62ca886c8c0300743004c8d80964b42644c40726ed321e20c92ea9903169c9834c7b8c1608aa14fc02d053d0e76022839c98ef10e443e468d8d4a188c15e86470d192dee20781f696e318445bd4347868e2dc2061c613018531d601a8fa898e310449c74c6b8b524f0a62dc433216a42c462d4c6588724f5262dc5b71846080438b815b0a61315e2c684c10b9d314e2cd93f8989b166c92493f8987f16ec2ab85dc986f166c22490eb27f130ce0fc93ef015d30ae22781f900f644ca614c50b0c2208ac613c14b03f530962db8881111a42d4858880d04064e6c15e9156984710cc3a84c21881216743e190b903d24cbc8664c1d882e051c384835e983716cc97e4c198b6e42d4858820106de1d425c6c59b17192fee3b185af0b992fde20c935497d7029c9cc4be782c2425a5f1c5ad0b2217325edc3e307ae0aa25ebc3a908992f4e20a81f697a301dc00d885a979316d40b18200978316c43af85cf22ce212c34190b5236202dc1014bbd8ede448a5dac5bb0ee6177a5d7c5cd1757458c3a84ba78a7643925d2c177087a0e525d0c2db05be01ec9944b9b8b3a07aa5c6c09103d52dee01682a304592dde8e1820c96eb00ac0f7921123fd2dc608992b896d718441508228818700cc06146a18bf21a825b4c01f0c0611a25b2c04b022206ec0ca4b5399b2090c66b4b4f9bd237ac1238cda9697058c0b28a02968b07840f18584967b183490348ff80a2066243dc05101b920960248b708f4701540084585805a00421f5c005221d00ee151802d016500663b2912b0e75004e605887b00322d4c1f5850b002e016c43d801907d6142c00b88ff16a6014c02b83ef0af60f942c0803b04ce329c5f18bab00262e6c16f8cbf0a6e331415e8c32807721ec00c8b5307d6142c00b805700750fae1f58c6504c2306a1f5c2670b09006600c8b428027192c43d83eb0b022d4c31a88ff22c200ec1338259194e2eac5f18c23007a039c308850b002e2e34002801300ee4604115834f06a22f24376810d24a20acc3c3403b90f623fc5eb8c5b18ca00ec130861f183611dc308850b104a005c2308b7b0f4600140098063190e06745e048ff91fe09a41338c5291ff3204632487b968a142c00b8019168623fc43d805308c2040c48648ff96962cf43028b450a16005c002822b00322d0c2bd85810a8648945cd88ff076e1c9c23e852f091e2d3c1268bbc969f50945bb4b4b967a2d142858017000a49ac302822b00322d0c1f58581169e31c4131824d191231341a8862f0dda2d2a59ec019168a142c5a1801700ae01442a18beb167a2e941268ba0967b005c02883e500ae0fbc16c8461167a2ebc6104b4b8c0a2d2a5a7cb450a16005c00c83ef07ca077c5a7862d0c5e18a402e82db174d21ee5b2887b18552d96126825118a52d3e5a2850b002e00149358605045600645a183e507d62d3c1cc8b650c8a150c3688beb0e9e2fea5b2c3ef07ca014c11d854305bd2d3e30283eb0b020d443768b4ba6ca1912285c02d0a152d1600c8b470c5e2dd45a58b4504ae2d3c5b68b6b0a862d945cd874f16d12dd600c8b4716ea306c60e862f16da30a42a18b9b184a1d3c6134b6d8c0a2db25bac62f0c0a097412c8c530a862e6c5b68b7497370fbc1f29251269a48325bac54318ea31ac3a78c70968f2d1c6158c1b048e2d2a40bc02b02011bee40b86fa96e705fc0e84b5f837601ca285c611054608a200ccb7317de01342858bf300322d7a5b9c50b17ee092c5f94b7181fa005a285cb710a1601c403791a1002d2dc6034850a92ab143c1b98ad68a170fbc1f285730b02142c4aa8049009a012c16c8bd317ae2e6c127824305722f8c5e892a50f0a124c5da8be70a0a2f6c548c4e31521255600b802327fd142e28580050046005a285cb7316e24ffc024804d009e2dd460c849502b615ec2c0852f0a162554121800098332ef403391a096e32dcc5b8804d183130ce28a8a9296eb50045ba4c19892630645bacc65244230aa5b9c61104520a8c00b804d16ea124c5b94b758546005c02483e507de013416c8461177a2dd42a18baf00ce23925bacb75002d2ef662f8b7b0966315a4aac5810ae613fc2bd815b0a5e30fc61b8c33177a143c26f81a112a9314604d88ce98930fbc1ee81dd03c602b4058802d0551310e0f081e300b60042617c057070e08e260fc5b704052eee00280dc970f014c06e48ff91fe2e1c5dd4c078b3a102439d4bfb98ea09346284beb98d609346244bc5a16e11225ddc3ef07ca005c02982db0092077c5d3c10901b12e7e02d929a972720142224b8b8fce20225bfd09d117523fe5c383ef07ca005c23082df16fe)))) (q (q (ReplayFast.packedGroup 6 0x43f4891512b885644aaaa7c5eb0e1943ee5cd90fb0e75451e01a9146aa9b1f143f88332a6a705ac2da837926a60802aa5c43708ad5526004800d00e534de2ce84091a6e2e6aaa3c2ad055255160169298aa8700b4015835aaa83147477c4ae395c61c7459654ed81d2340a37ed4ed10051be621b8bbc8bcb1bf42f286f8aa7f0fe4147548baa66522c057553d8c9618d4349553ba33a0154024849aaa7300140a853e3882e4f8c3a65537816a5422a9ac2df05b6014c8ce5533801600140574c19885a30643e055318b6e10cc100552f882e1c242d2874caa5b10cc60c4c1f8866307aa95c43f08b554a6a84802706b54b0e09f92c32731549e303870b2a4b17cc32255238f9e548685c9310aa3f112485b947caa3b102c8cb551b84a634faa8cd0b502b607faa8bc47b093d5456305860706c1544e34180b705b91ca62fa85f10e51544602b82dcaa1f515c3a9550da6a60dd2a85d39b262710cc2db9312aa130d6c2b38228aa0f01248ce55058e3a1d52900c7312401540e16591c0830f061c0c08010aa0353f402b82d886e310b42db8c2306e20802986c72f261953fe015802d06c153f616f82d90c6a08faa7dcd0f1a02092467f54f9800a035aa6dd4db18d54aae04092aa96032c0459c53b7a76e53d2580c75d160153de37191030e1553d61fc844aa9e71f440d9c7bd036553c62f6870aa587159c961835aa5bb16dc21990b521624b722b3c35b0c2a0d7a272c7170a6d12e63fd88330972159c27251dd862647729f1c35d0c224f8aa77c427089553b68588c22845f08bc1cb54eb884e1d74225418f80a2063aa74c62f0481539ea348b00a9cb435422554e388724302a70c5bd03160842855c4392155537e31b8724a97750dc146549d887243ca7ddc25f1f7534de3e594ba9a5f52741cc4d1b9a5e346c12f8d36a9bb1f1c047826f0fce0a32a4ad4951a0a3b6c12a8f0ea9b70d4c9da54d9a1d61122363c4c505ee10c434386c6a9a73cf47a284dd1e391ea63d480fa8f771eec0dc54838b2e534a9a3d4a90046520a68ecd1d1f124d1c6a34d1d9a3a09541308f70a9af190436a54d58b2e0feca69c12503d15346024804d05b14da60bd9368a99f0fa41a282a8a973104c1ac82a303f53e46396841324420aa42b983510e9934b66a78fc5048e3e4219ec413067a52e268ecd1d049234b2a66c46f256200bc153547f88260884a3f548d88260884a4654cb88721162a49c62b29261c92a64c09103cd531e2bb80a1010d53162048b8ca987098c133824d1f9152f6a5e87d0a983102486c5455886616dca2a939aa16710cc859544988125122a5fc313072952f63de81b6a977223439e54b985360fd2a5bc24319fd52d61068051218152ce2098149015207caa58c073295200940f954af910242c460d54ad848e3b02a55ced91ba60b0477f54a9804601ca5a8d4a716a209945b054a7969a31541348c66a94b012c0c754a398aa30b41288b4ca9431f0c5cd549f87d20a9aa4ec63900a608f28f3d1e7009601caa4dc4d90b0d52662da8433183605aca2a5481885e5202a4bd49704ba094475f54979a02091467f5495a92a094c1288d0ea92b3b941348d00a92717bc322513b809244eaa48cfcd1a7e09747c04eb5a0a63ad40d18d66a91f012c0ca548d80460a9a859c27305b2441405b86832166307aa45c0090329522611b82da8bcf01342f3548785be0b6431a9485809a08faa41c00b015952063439307216742cc9cd50db887e436a111c671044551fe05482a6a1cb14f4872520b8b4e482aa3ec5b722ed51ee2cc84b50e75493e92791270472015c299547988420eac2245477862a04441ad54758ef23c12a39c3fd0e7151c63958c16a8df1f9c3e9546d84e6105c339874d06a20aa2a35c77d1e0951a63b08b34a8cf051c1b0546587722dcaa31c65905254ede5c593b6a8c350a45c6545f87f62e32a2ec3051e09516e01784fea8b3012402881cea8af481c44d5455a166080296ecc2325ba0802a29c7c305fe5146402844aa89f4e6c8a28c1ea89b02dc16f503d896e40f2a25d0fd1735512685c87c30b3a2e6c39d80890cb24a1aa23c58921a55116398827707e94c1e2db9306a4bb05d492e47998f321f4aa21c16f2691510685b8200a87f10bc101543d83c20c5486d54398b3a1024a1c81e8a877154c0ea53fd81a24ff28ffc0bd085e47fa6eacdd527423b6aa1cd0fd219950de3f387c6a86b08848d146fb8dba1bea975d0c100f64baaa19c2f31ba550c602b823ca85f2cb429e8b24a85b1c2c1af542b826e05240085429a1d6112aa13d0b7089550961b08c750a05508e85b8202a82f0624106540f8c960aa2a04c0891735500611883a91f654ff60678010a7f304cc00853f58efe3c129f9c3170dd91bee37d8600a7c70d741af93c3806208a23dfc7bf10154e3e18a8010a71b0b6c9aa82dea7133cfc76482491dc14dde01784a0a6cb113c9a681f8a6c3151c1fa535d805a49aa9aac053047d4d3601580aea65f07e4227802b23694ca6875844c908f0bfc423517da2fa35f477b80e51ba54c560778d7ca61b0c5c1fa5307817a080a157c2af06c548862099220a5fb2f148bb52eb841a430402880d6a5af42dc22252d1805e11ba95cc00f032949662509259092d4a6e0268238a493020413f524384420aaa910c2a924230cf41fa520b829a) (q (ReplayFast.packedGroup 6 0x105c3a655fdabfa22625d5cbab0b9d59061f083d706b958fe25b8d84ac7b04540a84d3384860964699543588260aa4a1a82acac7716a43a656398ab2127a68ecd1d1a3e319c5a6963784aa30b2a53c42722cd2d465a894a6ac6b102452a563380120c5409d9508a4171054905528589a24a12b18cd031df6095476c4703862e1c0a8eec1df23b930de2028c36990719cca974b5196a2098c1338c82ac5f50ac227562d87f607aaaf9d3d112c9467eaf98305233d53ae1fe94eaa4f3135493c562b8742074a7ffcfff202558a614382851b7530ce2d4910d00f630ca8f8c60d23e219fa57dc58f0b162beab13c71d15fd58961fd83f913010abe01a82aeac13286429d8a1e99a7334c6a080f11aa1533e20994ce989b101417c8c4ca823105c9f2874c975f16bc5d75315ac124c526a2cf871f72091c6a24d358bde5042690d6251a6a090c690562584b209347bb562381d2500a8d9d1b30a5958860ad8296ac3f10bc14b561d917e314c455561b81222582b0cc48b020d585e4ee8c5312c94a1618a9284ac2b18449665279862a49e25abc5eb16ad584e212844aac23355407380eb1a15467e45f82f92be51c0e381919ea7ef4fdc33f560f800e001406945c78b8e229ab06c36106be104c11455f18e0614024e3c58f0b22162c4e3503da07a412aa76ca5318a626ca9fcc3fb07fa2752984c02b27f14b463e18c52a423104c98451e98c1e4b427cac41323d13de61f083d706c535be18a8362999f57c450640e987f60fe41fe898281c335bc0748d8501c2342a074c0e501d2333a7b9c7cd040135be6ec8d6f01de33526aacdd329da3bda14bc5b1052e0802691c4252845347e1a492109a37290447a93d1133d097612e8d231a3e09241308d1a9a47097413482531a35347e68f82551ee509766918d55048a097468d4d559f92091c6aa4d239f2a3de41288d22855f104c0178033055d582eaf3895b0a76255ab04d6091b0a03b4685560981e203cc667560787d20f6c1b153159dee4c5468155edabda2bfab02c31502660472b01c1790aa614ba7ffcda1096e3ffa471c05100a652fa466c8cd11c558069c783f4abff0af415c8ee8abfb20a42e755e18b822c3a471d5e114520bec47148cd860a2332afdc5f30bd61c2aafcc64308dd53961fe94e528e527aeafc830513d557e646082ed118927ae17789eaabef16c421295f58b9e1f3410155f393ba0bec46255f18752280aaf7c42f282557b629d8af8abd715b408e43cd8b6210941e655e986be1b8ca16c5672859579e29f85411641233617682f9119957961fc83fd11bd578e29f8afea573002c95c55e185de0b94469544fa16242d4139843b289d577e2d38c86abbb00340028156abb7314c87594f4abb30ab40189338a2eb16948ba8748abaf04acaa69556a377461431491baabab058ca798bc8a2472e9c87b9122aba743dc39d55d182f608d41cd55cfa3ae4b7c0f955cd87ea0dec16c55cb82c652f2ae4c14103f5571e2d381f8ab8b01440c855bb8c2208b247fd5bb11fd570e35a901aaa0b02a409e81f2871f0e3ca8255c1a53208ac3088746a9f3001ca7c55bf800e001406a55bd804e01caaddc00f001a034a9a9c42b074a0c3c9a95505822e1ba418f51ab88564d4a1bbc42d0e3a54148d58376ab4f4ed409895a727b156e611c929b00ae0732adbc43508b543268648c1aab6b0ff41d1886d218f435444142c7a18e0b1aad9c3bb08b956c60b587fea82f16f4a0b42c9881a10dc1644c278b4e10640548c26ab5f02443d48b8ca60f10b4a82473788624c1a1e8c5bd23d90c8e21d83d085070ffc141832d06461cdaad6d0b517914bbe97793810e8d56ae10a8ec0ab5335fc8eb8ec2866f0fdc19b55978ec2565aad3d3ef27f956961fe873aab4744349f78c33236a4fa2ad0c127277955e62f59578ab3f09bc1ff83d48e7b100c39e559d8be647d2acdc007001e0552186d3b527de0552161c41d00810a3e3f183d5064e0a3a117c7cf0fa60f543f5830d045e0b0a59bc40f008129be5378a730cc62cda537c65f0cce29baaccc41b07e9565e1858f04ab2b1a9c77d55938c2219da1bcc3a706f15646373870cab1f1004091954d192d55462049550ab1b1bac26a831eaa3f10cca8f4335861e0cd2ac5c43b2209543e213950eab133c146f280e71a310c76397831d07e9561e00780090159561600780acab0742d4858944ea6171bdc2ca8127261556063ba9334aa0b16cca82546187f65182abfc403224555f6aab90fd10d955ee1d894d9192d481e1979206aaf317b434e557782a6049470e5575804602b2ab9c1650ffd436618c8398865322043e0840121b20ca48665571887255be206845a85c742d48588c1f273602dc34182e2a9c318b42fb52ab887a53828d6c439177934be85b912a836706cc3e2432f88120cba167c2cf255502ae01580aa8fff10b438e91ad18351cde3ff888d0e6d2e969ec81771a5e2e92ab6c6112abd55ae11a82d8aad30c641fa556784e643bcab2c2a92ac700b463d5561a16a307aaafc02704550f4685a90b125ba0fa4a2742c984e643ec44987cf289d0b1e16483d1058d557630386450be61c32aadc60b05550cbe3e190b921b20cbc86655598c5e4d52aabc4010b2e04ac0f455558b3a04ac9b855538842112287dc4090b3a1f0c85c90faa89f10cca275551a98a) (ReplayFast.packedGroup 6 0x141628286fb0c36217a548c24f169121a631985f68c3721a464d86112c96186c62c4869980612cc606850b0c22592c434485f8df6300c65e8c990a162e1237dcbfd0962300a30dc24f186917f60258b5e8b8b099cb1b4505806e2ffa1cec26718b900de01b839d0a0a32bc2e28cb70bfa142c3088c6104ce09941278b5d18fa30f4013925b25465ae465c86fb178d17f61ce8cb10a0a32bc5488cb50c8e00dc2e28cb70bfa187c630826704ca093c5ae8c7d187a496c65c86dd10be186a548c39d196200dc2828caf0bfa187c630826704ca093c35b8b5d18fa30f492d86351972458463f8be08b8b3184133826516ba1e1463e45058c160e7401b873107e21cbc1f385710afe328465a85f70c5e30f463082db057609341258b5d18fa1e149528cb7178e1414548439d8e621cbc1ce85c50c1631e22e2c037096212cc2e28cbd0a162e3a2e2c39d006e12cc398872f0b8a142c308918110d117161ce803709662d5430f84b117221a7c2e24b91ab2632f45aa8b6f8e620fc41f3869301b618d416c4b5588e221244348b6f185a099c1328b4916aa30c25b7c47104aa093c1298b4d18aa2d5602480fd2d8e56f2434cb7d049e2de21cec037073a21a4664850b09662e52434c4b1006d0e7601b847110d22d542589593197a1aa424d849709662e445b785eb07e20f9c634839d04ca0134642823d03960b7c5c0c0fd29512dbe01b84b32b262e442b8857f18d2099464292a31ace14145b78ccb09c62c225aac03710d21cc4397872d16aa184433f9367006e142c3088b8509662df41328267049e2e0459f8b7925461e14013863916de2e5c1158b990df70c8437d4b8589662e3a5aac0370daa21a6398872f0c1617dc30587310e5a18bc320867709620e761f883e705b6311cb5d8c68806f1cc4397872d073a32643058037193619dc36586d1193e32942fb862b0e9e328a01bc39d1932324c39880370d3e1a8ca0d8c9e806f483464f862317520e7464c8c93192a12d44348b85104601ec8ca8477186a00dc01e80450c5e4d545aa8bdd01fa56f40bb80d4a41b0e7464c8ca18c161cc43978c78992b0e7464c860b18b25b0430c86290c5e327c61a8647241d2ea61ce8c990c162ea4650881f192a3162650c0430e5e11dc23a86190c4a14243918ca2992b1cc439788650d1a327c63cc6290bed0e76649861f073a2ea4b62882310c2316413282670d8631e45aa8785194218fa1cec61f192631641328267049e1b0c63c8b55186a009c0248785241a3284651863f10ba460c239839d0a1214345ee8c950386373c42ac38710a95b1e0e58496ad8b010c9304bcb899615a49de4b6f896212cc5e5850b16dd5b0eb618c3104ca30b2b61c253049e3152627c50d189d4afe95f8600a3e755240aa4c7fa3e60e725d6cc7f04ca318a2e2cbad1936010c2fe85c4ab271cc43969592a54700c495141b58f7a06d242fcbb110bd5b06398872f0bed5afe2868b2ead7b03ac47256bb8d620aec54a56b987e20f7c112822b0c220ab2b5bd4e10c2e592c622824d18cd5ad65a4824f1699538630594e0ac971cc4397964aad671cbc31c8722a54f00c495354df8e5e537ab58c7310e5a1a7c35b867716c55abe3e581e698df31cc36e8c6ead5b4bac98a54e18e621cbca7056ab8a5e1c9ab54cae507562c0ab53c5eb0e455a96398872f0c2e17da650c5fd0bf63282b41c4112d055a8e3b19362ad43130432f8018ad3f198c333891cad3b103c0f9569ba9f6098412a8ebe902f009440b41b3824a06cca4156998d0e459ab4bc4250b6245c23a5c80510161f0c85c88290e964332aa2c5bb08720832729c3c90731359e1a8954499e3394c6b381ad19e1394e0d781a91ca55246a488251048a34aab4acec9209e39061988e40ad273b0c76d82471a09087e00f821ead2350a484c55fdabfa4d8ab47c11f0a05458e2d8875f0b9e458c611568d881e571a531c66714c55a2e2dc9332975716bc5d55539801a54e2b44c1e72232172ab43c4110e8d492e2c585ad277a492c2e554178872505a713ce171c4a386c7138259092a338ab42c16108560a5ab41c7710e9142fe2cf8549217d5a06a609203040159fe64b9203179155ce1879572acfb0c04a7a532b86260ee4995567b881a1fb2b3cc3fd060219849ab94f4acef164445d51af84de46bc5d3536b90da1bdc9b55675880207a2b39c053281959c62188baea993166ca6454698ec651a265fc043197d58d61fd9634a88704d4a214c3f8b3e30fab37c60728394fc620093f087df0fbc009865907ba0ab25e0c43317814e462d09390a6f70ffc9bd533d88324cf2437c05110dd00662c78018acbb11b4942801094fb10b453e4d4587f6597218ec1e1063934866908d44984b108c61251658b5e45942e65669acd202cab36c9350a7e29aab35c4070e7159a60078150accf10140f5566587ae0e62b1ac4052c69598e60d89faacc3002c00280b2acbf0fec213965da9b207aa93cc13324f1596e6a182471f6d5966309846eacaf02f4af75655a1fa4c42b29c425179142be6108b9b07d242bab28d31111a550fe05e943eac9f0c4c0cc564d9ee6173ab25c63b0bed58462d887c10f8642d4426820301d6173a6aac3930a5933566aa961119aa03cc6ec46579e7e3bdc1338d0a84fb09f432b56498b5e45c2b23c3fb22e1591620281e8ac87))) (q (ReplayFast.packedGroup 6 0x4941708794999710346655189877649928c0c763294d45ee96b96528f4f102c3d3516d885a459a621cc4327e130162a08c04a2c30bec10a8d92992b16bc64a4ba9819a2ea287ed5d3273543b625984b11b1143a6212967ca1c70e84950500598d613dc9da4fdb8846112a747cf1d2c7e3d0270ac037055134761ed919699972f54166926499934f2c6294cc7880a0a240f54cc3806e0fc41ef82a8998310941fd90e2997b06a470a4cb987fa45ba65bc591192932d6b2990b7280532c61fd81b2995f058c7314cab8b220fecb4b4ca98b1e0ff4b4b4ca5862654223ddd483024a1eea651c76928e5328617c94f4993f12fc2244c9ba5a2213264cc071020d17e60958c7e8a5317e42944c958b9644649f847cd8f9a172a22cc3b708b1324e01b917a8e8f106c3398746991f106c9904c8baaae4d142744c858eea3d9a63fc9511c4931f62d28c798ede19cc9d24c738ce63ea2637c76f101d31b620e81fa8f4f0edc3d34c4b8816312a634c41706bd318e7c78f7f049a34a2630c3bd08b931761fe90e898b316f4b014c5580e2075a627d0eb03d1312e18983b706bd311e1fe9478988b314c621d1190ba131062189164987b056c38b85329873525cb494c35909a42e44364c31898645c2616c4c30b9d30362d796a2980b0494b444bff8b7214b25fec9551cc92fc612d82431fb51f763ee900497c316e42974bdd88724af25ecc3e308a92f5621b9188978f16ec2d185dc978716842ecc5b90bb12efe21f93d4977315ac2274bb386b20aaa5d6c5b1085659325d4c43f21812e8e0928e2496f32de4a604b9dacaa314a5ccc40b172f0c4c1db8c20972b102c22d4b91884e11225c7c4b51e452e262048b858f8642e4a3d8b9a96fb12cc2588b6696f343f46034b6f81122d9ea258c0696c7008c9bb47dda03e1454747461d8c3a1f725b0c38124ad2d7e2f585f10cf52d560e0948e96a33b2c77c82591a192d262079302967f1c249954a91880e19842c7873a92ab255473085111e712556287850d1cdd25464a88e1f09ba38b24a8c4e109be3c9a2fcc25b0bf1242688c85c890bf167c2ed481b88ba115420887748c37186c77d825f1de1186e12d82571e1d17e6294825f1fe114a682482572021141641485cc873b1684b4142b9806a00dc62192b684231acc2944037980600dc1088491057200dcb52839d0a0a18e4b6145058a0a00dc15c839d2d4a15e42bf96c30c7614b458945c5881243b460345058bf2171428245f985722eb41cec39d042200dc30b85710afe1e145a845c597120842282cbff0a1a304a1ced2b1006d0ae6108803709263022108c037042217e415c96b7006e5a94654862f18ba093461c42b98bf208441ce8037228e17e430b964b0c7a217a108c0370bf2141415c96a50c5e0844604861b18d2142c2e2461b84ce17e61088b63169a142c59f80f10b8b042448642b9806e5a9430b82b90b8a2d34b5886b116c218a45b345c58572171436186b1170a00dc30d96a48b8b0ae434f82112b2631a215cc211006e5a9415c85c50bf231a4633850b0c522df4636881b29464a945e181ab091e318a2fcc0372d4a0ae42e285f90c3718a41268c448bf3084401b824d188a311c625850b04c62de4618881b254a2efc0d5848f188117161f883e7169a2d245b0862905b62d9c15d86411529141610880f301de31a42858b7c857318f401b914710be5ad2108c50516aa08445b08b4d15222d54282821116c21ad401b86590c2e1cc439791810daa2c62108cb55006e5a945c485f90c6a08446548c5d049e30e2108c0372d4a17e4318863518ea19641f883df055a2e245aa9147006a15e41f3872d07da15fc5af8b6f0db6084404f92b12182124403380712cba1c3c29681930ef20edc1cb42118422373c2e2421187ce0fc416c857907da15fc1088537073e124430d895112aa5af407582b9118e24240b58bd492ab2e8c5ce83731765254653f82ef11ed186e1f383ed073e318c6168c7312aa2f622fcc03718ea19641f883df055a2d541f3861b0daa2d7c16f8a950bf2242c1778bf48bf300dc248914718ea15e42b8872d0afe019c038935b25621c3c4a8813b0a022ee42fc8775180a1e140d68c8a96bf00dc8a3803507da15fc5af4b89890e00da5afc04901fa01ec8ce8073229a49745acd30902392d5601b85052d4a186431e94e10c5218bc5af849316b22d345b38b490c8e0aec90991948a0b19642828b55006e5a945c494e10c661b525c4c0372d4a190402f849e96ab141402f80372d4a2d54b5b8b5f093e15e42bf862b0c5e14b45c4824d18c63174b5f8c72971315e42bf852d187231046278b10970b31b41268c4a96bf1af43518c670c5231b25aac63d0a0a017c01b91470c2e127cb25885e96a34a8c280485f80be0fc41f983e716a2099c68e46fb8aaa4ac22e2cbf917e2094c6044505806e5a942e28635091e141230dc6b50d4633022fcc72d1676174c8b645c5806e120c247805f0cb25a9430c8c7507e20f7c15685c504ce0934622863916a2359c6548cc31982331c01e85ff0c8e1b749a584768b8b00dc247865918ea0fc41ef82ad0906017cb528619228e0fcc1f38c5d18da319c01e86470bf211dc5a88d1d103a359c31c8c6f176114162e28c08806f300c01b850529c2323c30d84b11955186e01b94e1191e300c28584b31711) (q (ReplayFast.packedGroup 6 0xa2e1ff828e85070a2c14155cd88765732b9bc60b28394e462089390a9174ae4a4553b788464edab17c4152c5d0cf601b833c984b1d746124d1f806e347ab9ac43517795cce95982aaae630c8c4014c9f993e1732accc72d2b315cbe0488b66a41b1064906572d983e0af49cd572b9e863c942588f60ae53156c8d25345861e56c26e8d3451ba15c9e2cd8d44a847156c2f0539d8d823d6234cc2f50d324e7219bc3a3061e0cda072c3fb084a16c4655844b01ca508ab92c5af279531ce20d8c72ae4702f417b86871be937466e88ddf0576374ab90c0910f315c7e2d79326ad230fecb485649884e5922b8ec401171959263b19648ae370d4c1e1571988760e7aa0dc4c728355c5e6ec8ee105823d0a3ccd43f017a1e62b8ac1c5078d5c4e1fd859b03d15c363ad8c1aad7b10243b483a9089131b63778c6cacf31d9cb3c4c8b8996322a985c5bb04194bee121825b1fc13e862a785e08513217c2cf92fa850b0a146c482892e1a35ea1e7cfa1079e4c2a651c58f1945544e1738444a9b30feca6c94d4a17f307ca89939a9f6716c42c884491a8a200c04490b5040602dc0814c6d823e42fa1b9c5412d790dbe2d48c6c86db5c4c1b7836d1d110dbe1b9836f1f655c4e7fd836f1d315c4617282151f1d3dc61728231042a3dc2a1fc5b1287d1f263e481ecae1f1a0c36b54fb8b9a4464b3347dd92aa1f727d3c7530d46173a6a6cd9b19a2091c6c94c6398c653ec7e082471a993dde7d38f76ad373eb41278f7e974715045d154fb84b2090c69e4ecdad3653ec77282471d995b4e0ad87fea3571c748d543798e3a0de286ac4270eba3e8643690d52b2539ce2da81632da513c62788e731f412e4e1ea8b92aaf71004abd570d850e35f2b85c2e310053b3e0d38d0c850b0a2476782851df90a2614582891d815c267618edb04863bc21bcc30f06f15c1e05080a900214a063849280ae0b18b491f569fad3e236c32f88deae070b7c9fd82d88f5b131c50940f981f21eb42e75701a7fa0b7a70ad58310950fc601b83f11c2a0a9cb7fc6cd17415bf621c93a2978b2f1410056e980160014b7456fb8b3602446a256f988460b9caed5427884a0bcca13943eadef10fc43e56f58b1a5a5e2619696ade7058c29f8296ade310fc0668208addf163421287692ddb199c9ab56eb887e5b52441c2e711055ba62dd925d0192082a890c60722415b9e20785a325aa5b7422756e5a18252d461556e38b5a5af2b70c53f17c55b7e2c88bfaadbb5514b658c76a6af0ff49ab844aa8a70fec04794532ccd5b6e2d7858b0eb61e4c43656d98ec6564a3e8d3bd0fa22f22b67c7632d9d36e6139912f05b243bc6dc82a6adaf0fec6278b90a8171404a0584fcaa871d74aa156b5a16a425a604c42707ee16743ae957a97db00dc5fa8e1517da5ad460456d58b7621f4861820cada71094a79d4f3040143863e190b92982438439c56d1882e1d22b67c427175d322e2cb812b19151f4641a87d09f870e1c94d42a185360a841fa436f86de0dac7e1436d9d320db473e56cd80de01a400856cb80f600ac86156c9a1825b1e1eb81f8ad870bfc99493c8ad8316842dd841d089e4b549f7887d041a01ec86141598c6244743258158ad7f0f2477848698c9621a2b5ec58b0b992f46a608bd11735497e2dc925e9ee716c47b985caad7700bc8f4846f0c261d32b5cc64d00fe129a8e6d1cd2d895ade02b8207072244e2802c76d200a4d0295bc58f0b5e4adab55c4cb26d716549b55553a1ee308aa6fc3a32aa547162bc857f29be5aaa566c681238a13fa51dcacd0cce197c51d4acd947e198c56656b58e621cb43028676aa3f0eaca8f56b1804a012c088819523ca055233cc6050da219e2a90d5211009302612d8c08ad4b2a4c3438b10ad47045487383d7089d584621283fb0b2207ac3e1961128a15a661d88cb4ad2713342a484fcad1304940f35543a2ae42dc39b50d18616131c8b85075887609cc18987fd287a078c1f795430022238cab55065842a0a42830c0a321a1370672e8d05033a387240bc817002202740a74db98c224fea5a2cb45002d1ee600487b89b5f37048308db9096236ba830c4b5096e41826e0d0751b8212cc8325631ac625a24687824d1dc95a26133824f1a015a0e1d782f9089959761dc9296acb70e841915655860a1132b26c5151e5d4d7e1fb935eac970bfca7a52a1887a05dc1dc92a0ac7f03349ec5637901a311a65cc4270b5e163c65c5603901e320c3be55ff8b222fec25f8b90aba721345fd528da51a2132adec0cd087e44baac9c3f72b2530f685a90b1212e30f4b51559387621122979c43f25e553861fe91d4a9570f348ea82bd22c9528e2de8ba897230fec5c8549789663c6aa3ccf0b0352388aa39c5710af2177aa25c5c10ef94d1605b9344a8371d7cb4c532785ee10c499353558ebe4d527e4c4351f9145661db9158a6ef16bc5d3535588625a629a5c43722094d16aff94aaa41b029c1534c2d8b5e30b27e4c3b7254103de2a080f69f7710cc5e4487590ea3eec12b825b04863f227ddd20d048a3eea995c0d505b946be21891aea287560c8a153218396070429952d78eae4c5a968c28b050a404a95ecd4304ae354295bc7930e7538561f88e149a673b24699965aa4af1654265812726d5484e21e820ca41f00dc153520d9f6609247f951958996) (ReplayFast.packedGroup 6 0x2e4a6b5d0591ad609447f2458584e60f6418c82a90b0a43ba8c1d0b521625cb2655c2f50ed632aa634c31318d1453678b90eda2325c727e0c5990eb630b27dbc54110da4dac445856310520dca7d3c41d0b52568a7cdc419014e43ba1d3cf9b074e0eac55c4f9b92820e8c4a54f8f8b421d326d0d061246e021a42ed6291b41208e411885c9edb04c48304f6995922c9437b8b389ebb091412b8fb69ea700acac281509e8f16ec0c3820c9e7305dc9ec81cd018a03248984f35a85207aa3dbc7690f6d3ca60ee96a30b0d3c5e2c68c2c986710746194f038cb21d5c9ba4eed87f2592276acd4f04a23f1274dc5110a1a3a6a0a7c011029e055405095c69cdf00c463d4e2f883207e26f3c30f26e1378e79a850d1e9d373e4058829100642c421387610b5e163c7d387809b1b033416e4d81898e4f326aace9b1d42143474e40798dba01e2114c2a1045134ae90a87489a2f00d422f4ca99f1e3f041249026989b07cc0fa83d7182715ac1064c1184b234fa5dcc24d1a552d4e5a9824d04b2379a5c7c3f72c912dae2d193b2967b16ec432c5a1239d21868bb90b7212921768768d8090ab0ebc62648239d1e43b45c74821a9223f347cd82471ab1207e20393110cce472a40bc431283520563b48ca88f6f16c4a1347878b1e4c7c43647818b1e1da49ab468d899a1524298463f834e068c68645fba236355229ac6d90c961b6a283c54f23c50d56110938e859b016424042b9821a00fc3c04077807e01dc3c3429b9772083203ac3412b21007600e80751a2d007600e863f1eb901d600e8f5d057201d47b283551dda01341668f69003a3d746088c130a16184401396151e0636341158c9316d60a6c132863b1e2e3ce419e8b610a0e4a6c1688de2859b3c0c00e8f5d1822304c133824f04b6099468b8eed1daa3c5c0138b6b059901d67a3807509623ca21c8c73f16790e3618c93aa86ab00747ae824f1e050d4e2fa867a807347dcb62401d803a3bb42fd80391a2e123479c801d1dda01d47948353254a1e1471792bf1ed90d4e78b801d1dda092c7814039ae8a00761aa8d171e8e00e400e885480733d1c68b80f31e0500761aa8d1723fa39bc01c80751e520e441a98e2f003a018c3d088130c023db41c68d8d1ace1a321c8c3551a2e0d4c71781a9033a3c5c8fe8e6e86ab0d546c68f47071b01d42598f2886ab01d47948c1124ee3b54301804d281a18bca42843b06ce0d4c717802306aa212416580fd174212340398f39092a05c47a98e6f008a0e321aacde306aa0e442468f38872339bc01f80751e52304493b8ed50c0618bca42836706a638bc238838d092a3d4a1c6c9550f6d0d5660892771daa47f41aa43538c5e01d46088c1306a6142440a8d17092a0134a428025091a3d4ca06843b12aa04440dd85fd191a0e34008886f218209e42ba856b0aee0fd404381ef102e466c05a435387224a9476a8353281a013440f8d1686a73d1c03a8f2907224a9476a8603003e47f4737862f102a345c24a81c71ea6123479c804508ea207440984b108d214d47b284db1eda2db41a983c91692054a40ac391254a1a3640f8ed487230e4442a8d168723304493b8ed506ab3c5c12b8f0280eb217468b807509263d721a1c353078901d603a82b99daa096c781407585721a344328f390c3e217468b84911ea601d47378821104621847a388150d863c0a03ac61710ba345c4328f390c3e0ae40198c111826044402581bb229a01d46e78eed00e608a4115835501be46641a183f507225adc94d8de3056648b26e7c2b904a611cc78b486590ba121c68b485d857218fc7ae881f1daa4a9442acf1704c63c0a40fc2591e051a360618f6c8c7f099c78145fbae823b52239c61725450ae678191fb1eba1a3476a881f10ca3ce430f82b90a123d1c36184731046218440a8f6d0f0a498215cc81f092247ec7ae881f1e8e1b0c4328f391ea6187c15c8de30d1a3b5401a97430f0a3db42fd863f10ba460c4108e6f1b9e070442a9746ae873d74930c2651e2d2196243881fae86345a346d1fb04b63d7215cd1fb1eba0ae412d8ed48573185c01a91fb1eba3044ba18d172e92013415c8c931e7218d40218f6924c2141c40f8d8d10ca142c3468f64ae9347ec7ae9747849e3bb2ba1d1fb04ce3d728fdd1fb090a3ce28fdcf472e86378c0218f031c5e03ac2388c110926123c68b8f53002a09340d58eed00c61e7c8c1847512aa015c8fe91fb1e2e095c76a5743ae8601240298d172e8b3bb41268f02ae873c0cba18ed50926345c60891fb049a3bb2ba1cf0304b2124c68b574184863c0ab1dc41d2c755cfe1dd8726ad8f082c104856b2d8d5cf60048005032955a60f0935b07dd14a62948ec89b7310ec13982d9046a1cb420d8db926b60784ab44db988361cb421d827307de456c6dc573b87f645ba968c3fd0f9e42d485c88031096569422586bd0b9d390e1fd8803100a42d43e19097034207a26a9ce43033a354a6d0d2d11b414ede17393b6a67b2fac99e42a1806e0a82940c54d25015a661fb9698ad13165cb4450db83be436aab9c3a72ae533662d88cd8a3f700dc8fd529f806e4a7a9bbc75f26ed17f601285fca4bf152492f5159886a4562b49c59f2d252cfe20b8b3ea54f06f4953421f8c06087ab9cc607238d557e2db81fea4ef00dc93b4a918c16557a147c7651521))))) (q (q (q (ReplayFast.packedGroup 6 0x4f8427285c106420f0c49e8c2d27de455c49c53fd98d658ec339877c985b0c841e187791e320ec41d18946927b0c8439987790d023c647b783b12f8d035e9da910d27de0c34bdf80a122ae035a49cc3210b7a24e49da910d061a5efc05080d78306035a49cc58d127a0fdc21384c3185a592442b82f3101a564c49c493d87ee109c2618c2d2c92213442b82f32172203443695931279455e2de843f218208340c193fc81af035c10544e58b82139434f84c72f751396a82841909ca28345118427098616346169167109a215c34187ef101a455c4f782732fa6289c2d493b5221a12a4339874d023e04c45d089f70dde10ec19b8a02afa70c14a75515785e6455cb248a2707ee12a44fb44e5883207dc9f093d5298e107c27284c31616162c57997d3157e12a458e57d38b5e173c42b880d07ee45c4b1482f307462a12272c5c10e661de42c793d5083e54149eb81790b7a10640fb97d324ea434c09f93990ada0284ba680110a7201542728baeafa72c2c39986811ede1bdc55f57d194321bdc4fb417382e60042be7c75b123d5f363ad8a26af9711f424c57c98eb61d7c48e57c78dee255a920cc27248130466088f80858f08c41788687058e4ddabe2c4352add1e762d8879d287d5f0e4ad93f1158d4b2e1a392cb2c760d4e2f78352a9b7117421a94db07895f065b0915b0d1e0b6abdfc00d000a05528f9c02523e55ef63af8b2ea55b003c08992ac965b582c5965719846e5c62b60c1bf24dd3cd621f96c086cb0fec79a42198432086cbd4416d82da0d9400157bb8efa3d22bccc0572f315ee633a866d0bed5edeb05855d204112fe25f8f16af6b426c16d57b3a61e2b7aa26d44d04053f06a6291191f81531e21f82730832541414d972d27fa4974a6390c0853705bc098829aaf6310040f5572189865c82934c5ef24d15ebe0258198af5b09cc2069115054e184495191470a054ba6974954690bf155c42f52eb87ae4baabd5d7ab158d5e5e1fe858f2f2d541620c9504ae3f1d6c261865f2e3d43de87b886caf571bdc59057a98f1617a2a8dc58f0b9e20f498850af8f8642baa50d4a10f9d4ede90193daa3f709a4a8d4737a87e42d439b46658cc64eda32dc5b7084a47ec2cc83fd26ae539422586650cb6200c85893632736188436e8858a2b71cbc8ad57a795c25e960b08a1eaf4710ecac157a1884a287aac8c5a32b215e6e1d58ae0a42f1064bbc4e8f886e1034139921724c903d603080f49047208c74749a5a2ee2692b80c4970c6e4962a3fc4152ef103461398419087e077c111930d28fe1a3c16f970101a2033cbcd943caf3f1634bcec2ff1dd95e6e2b8962eaf3350f43fe8194af2f130cb245795884e514abc9c40f0b4e04e4613844f029e4ff49c58bd4af231a0c8b6578fa6aa2a8abc6c4032d4158462c889cca5fb0eac97e47b787fa1eda072d61101ca038c07895f6af17573c17d95aaaf13582c2ae8ef8af0f2e745355785a1f6213253cd2e514f15e0e0b08f72af03560c39bc84b1e2d08be21981db0e6e02f41378c9d0e2e08babbfc75b16652e961898ba4aefb4e8411c805724f55dee21f96f7041a05bc9fe57798b464b54227802b10fb10f47a3807b10f916169b38584aeef16a463c5775a9b61172bb9c55d1ea9429621382f5214a2e9abb8c2f5084645c2bb7c6a523015db685c91ce86e310cc0ed90b521620dc43fc576b8d1e54d2663c27308761ff4859930d198608dc9b34c078b3a1f044408cc7180d5da64258c56aecf1dcc5a44dcf9b9e53aabb2cc9b18ad30662cd84332e4e3064b1657638f82212c4408b9b28f6173abb0c3e3177945d62089174aebf0edca8e575d85624302badc3fb02d616d45e25759884a3512babc4d327e547de21191f6aeab16cca875731ae6259f2ba8d7510c895d4e830910caea3181c302963aae9f07dc1eb93d4ae8707dc9e083d907ae028c04e9742ae9b01ec0e7945900460042af5c13f24f24e64830817d00ca073a626cc4d27ae04f409882b0a48316f426685a703ba082c86096c903120f9c9204c4d82f24f549eb8c4d07c20f5c064844f2bd64182ba3c5bd0562082cba396c8ae9715343bc8f54ae9316f45ee8439221a4ed4b65820c829b16a42668709029a152c2805747813a0622863d31105ce431a93ac4d5030604dc93a574582e205ec8305743a8860ac492e8208ad8f5b1c158c0c905615d069ec93d305615cb621f93fd04115bae9e9843d0b4e082486081810aee41846d096b6a7a703249e956c58b1e1da42e656b7a26648a2b51c40f08725b92b35c41d0b525aec1b78033018611bc307963a982710e4609927cac531d8c22450cd8b421dc42ee4c6da1721f0ca608c6d2199571e3b6880e8d1b16e434655a38a22308aac8c4192142028422780a92dd556162d09584a30f1bdc8c355858eda177295fc367257d5246393801c8ad315a4273542986165182a0dc54f2757141c2f093718b421dda9b5c5a308324284b65844ea63f11b49f552bf8e4e1c7400e52778ee655ba930c5bb0b46177a91bc6592c7548b61fe9402a42b168c2ed51fb8616166432f9356a3ef0bcca3051e380e2073a080c0710201473e32f8c06a3970854135519b80c20ecc0dc4f778816464a54aca95017a284a580cb010ec62c043ad8b0497e32fc47bb50598532347a7f2c6ef2cd52e4e213826f07f2) (q (ReplayFast.packedGroup 6 0x118420692d31f0d118612580d7081a37c434b862908c21e9c34e82771f8d11866f886290d2e118412580d7081a223c34e827705520ab4ab191850872335424a91e7091a14ca8c2ccc3081a488422b4df18496035c20695b70496036c4478f870a6a37c49a3917c9be3092c06b8b372eee479c29985390b1a3904be68df112a53e1e9a896309be3130c6f845358c6614d26f8c5b11be1223e447863123e939062618a150b1a1e7454b4df18f9a172c42590b522ee29fa6f5c75b163937a66f48df1049237aa624c277281d18d621a915a8a37150459543f1865a390218dc23506362d141fa424b8496146c06b918907e1146e06b824b08c20fc49ca8c65086e09cc20685c10a3656fc8c5981b2a6a609c18f85ef220208ac36682a88a3746c45ea8635290a33521f8c0d7049610dc139840d0b82118428d926527c24b946248f872b7e462c1f8981b16c254d48ce86cf29a258c27c3d1b117aa0decc134c498a36035c125926525ca4f842308273081a17043ba84c30e5a2d84624934b2b7e43fc8c2865784564e2228dc0d70496118421b8273081a1704932851b0cae3e1c68f930d04465dac8a44657a4ca118421b8273081a1dd43968c492b7e0f1468f833f054e4ed48d1451b8496035c230827317ba455c28d8f8701a250d4a4686d10986195a7c3c3c524c9146e06b8bdd019e455c2de8437041a09cc20685c10eea1cb4acc93ef1f0e1d0c33a84cd0a4a563428d94cd291a12627c3c273081a3e1a3a1c7430cda4bb2c13c43704e65664c1386910ee9609e21b8273081a48041fa86930d9a330a624d1b119963352230c01308c2161632c8c4886370c6c11b8584b04b347c153582386125ab61778aa6a2771644602424b81ae092c06c85bd0872319489d96acaab71814aad4c0188f618ac299424b81ae130c206917d19aa3bdc01198231dc2092c78584511801608e026929b0fda01ca600cc010486093c7648f3f0c164164115582187d204748cc581f893e12643049184a20717bc881581d8d563d0a6fbc3bd2ac535466fb8ff101ce3542bf7c1392e0d559677b8ee1049e3cfa8fdc029004a13fa1c6c1850719414e9aa8a7aa03b378478080e71a293f5e5748a272d0a257a7dcc4c716313e1e88a97ef05512fc65f88f871f72092480e4a99817a2a627e3d56505593b8e7a58ee3049e3be26b5cd6b23f6356412a8fcc9c8b3b24722825f048a3f5a722d04904923f1a678ccf11ab23914829581b84e6103499d9114b0333cfc78591a984a63b820cbc19719c634140d68d0ca22317ac888457f8b0215fa63fcf0b1a16094477044e398fe3d442718f1ea10346a483d90790d56420283dc6a50d6e41ea3ecc1e10fb1605e1278ee09c8b06ac72245358db214d434e47cd8b621f34a1f58159c9635740ce8eaa9a7f092c69f5813855a18441534561899a15822bfc57f2b1a0fd2043c0112e0e021a06bc0d715e560468848ab8b01f09ccaa3580d817a2852c05c5c1160126d6201840113694426b8e89aa8e7b442439e40d78ec6035ac04c75f1605601e2609354b00b130c7a440d781ae2bca940c5a52501600e1d488fab0031df4c0040d781ae2432c00d28f1e915ffe31b862b093d5fee1aa82a681af035cbfd97fd909a3c5ab24c30b2c915fee3e1945eaff3162c4db4fdb85e63f6a06bc0d7137903962c880e4afef03944de57d1afa2289abfac58f0b2226d2bf9c5910b1626b2bf8c12b2dad57f62d795fcafdf00b48d157edaaae22eabf5d3e107865b9478c57e988da1272bf3d57d123d23b645a955711d95f960148033039d5f8e24f84990c1211babf0c41900225c1c09e81faa533017494c823b2fbf17ac23755f58b6257d2beed6e507863c2abedc66d2fb34aa4b1d57d78ca25f5604184a6adcb5b941d3c3a715a55f4e18582f3154d5b961d396e4af8f06340c28010adcb25141d88aacadb72ae458286f715f15b66213884b10ae54b44069628a52b15b494a55619222247c37b88f0a96752ccab040d781ae2432a59d4b31221558648f88f12db62442a6fc313073d52ce2a088a69227163c2c58912a94f109cb6c51fba3f635aa94cc05d25e2126a53ec427086229f2751d0531d4606946ac4fb7824e3eda27ed147253213f292ac89910523c5a920c56f010d48f6012836e8ddb134c3764e2f801e13549764bd7860a2f5a61ec3f729bd05ce0be8172985b558444045ff8cea1c42272c67321dd035e2e0947101ae139457985ff0b1a32040ee8f17109642d4a1f893d12a62a5cb4287fd15b124f6585854112a517fe2198f1710ae20342ff4939863256622ffcabf2b26254a272c58d2a0a13949da8131221a028400880d715e63c5c42585530b6211f461e44e581ae2bcc261850909ca2c722b0c4190ada1354717844f01520552272c5b1294e173c425884d10ae42e440690b11846328cad2922d0dba17fca96923c81af285427280d727c216f420c81dd099a169c6408139184e4904b728561089e053c86183e700aa161c29b80f7894e17d42f8872481af2bcc9f085bd09ca24e406b94b322ae24f44a98b1d221a02240508189041602dc58584c3060a03da49ec93d09860ff42c784270b5e45c42e782f310ae20346238a84927b0ff42c784270b5e130c92a917081af4f842de893d01ae2b3a49ec3c30b821ccc3bc8f1912820eac556493995e6) (ReplayFast.packedGroup 6 0x4fceb3080fea493197c33189e6a043277c7eecc5312cd38264f18c5312d90566ae984c3121a0084ae985d30ede0564269d4db2249056601095d32d7a174c3b7841109a616942a5911d0cd245d423d86410db21a0c0ac853302b6515450a44d380421634ae985d30ede533c2d78411127a173442687c32d6210c4b3891650e2e1a0c36c86d70c82196433493e70026134c70484951fba408421a915b24923dd40815021a5320f1469f4fdda7ca4fca704d021057a0aec70496731fb9533e3b7841118fa31e43a38673127a15cc36b86db0d065674320864322ca1a74388841f299e5112b5ec4c1235a2c62a0cc8b718a623524b9d4190122024c4b95419a83222ba8a8c09122a1574eae98f48ad63261c6298a2aac5319541fa55ff964e04944dd531f8b4a4c7aafec687152d574e010876f0b1a2c649aa8a96ab4b5b1c54e528d833e4a32891c7592245021e8cc8086a14b1d8cafe4e43884e58a25a9c76121491a663b086988c2310acbad42298c2208a25a7c5911c850f3e1d883ce945f2d4c5a747678ece60a217bc2f701be28ba928d251249d41ee35e907aa8f71064bf7528f89864a3a95fc53b2dc53dde21a8f769e8f10f47a352b78a124afa92bc53d24ad0de62168378a4971d8caff44e588361392910c0d716252e060248b80a3db4994139843707de1034c124bc5884a2f1283ac1bb2d611d2e204874a9e5314fc9254db79986488265cc4212d790de60b28378984f1d6c95b4c258ed232e2606c41320e921ce2c885ca900f106c339874c8e570feca55471f814a042210dc5b12d0a4bf42a083f7164e053456540998b1e0262010d7a909862434bd48af30e5600844a985c1142a1de410d810f084a574c2c68b1d152e1e0461294ab14ba5694a3d893d014e19642588c27241636dc155846b0455086e1fe8b1c821f574c2c6810f163a26f41fe8b891c86500c3e781a7212d043e21285b12ba6173414b884d10ae1f0c406980d137902661fe8c9e80435ea4261890d15e61d8c54b895315e65ea439584270ba63ca48f6802107f22972010c58d0a12285452e81db2956547c13794d1127a200c403814d216a42c43fc8abf212e307c9cd8c0d021e1b840af81a5034202fc34586890e3e21cc5d887830436119c04c8020a3db170433980a727fa5ccc1b74f29884e16344de83fb2df2297450a89bd295655ecc19893c91cb16441fd8c9e8e571cacbd484c315e63ca406b88e5121e1e0446a4f298e562bcc2e095d323da1de479455d38ed22c728f6c72b2f522bcc4a989bd0b7a574c2a58b1d171216bc449880526c6311c38b8ad9031647b2ae9c58d127a2c745c495d28e575ea4261890d12a65ea4579872b0ec6109c2c685d3306226f454b96f92af62974c19cc83157d60c649e8bfb109a1f0c4de94d5161560be2618904970b10245c2884cb05b130457857a9af5260ae3b18af2b053197cad25827860e443abd4d7a9152d60361fd9099033e500abd4c58d15e6254c2d785cf11a7215c406958c88cb035c469446388ca118cbd44bb3a7fa029c5d9836ea1c711348718a3cb00f043403b478188461e02bb8c3f92ee15fae17a8a22a12b09d413b84a695ab42545014a4195aa4c4452054838b6216342e7884d0f86212c85a96892906025c1e595f50402057403b576b92ca325c4f842b7856e1fe2ba3c3ab17215b1e9aa8b269563163455847c984de1f223c0c2e70cce1e026acc4131ab15ab652e8b1d2b6f2e744de558d85da443aa68c42329a11cae2e0872aa9a30b9ca7a5275937a431eb7c8a5c91a7241ca8d88d29e5307ccbf54c05909a1f0ca764ab181363012514c1251561220e1fc88828e571cac5144cad87fa431a0f9c5bd24ea07cc051809d0562062410541f38b7a49d40f996c703120ac465647c9880a076418787c883e710540a481f2945316f439693750b5244349f796b91e525d1a395c5bd03ba1de439585a9083a44349da93ef2e8e04dc09c8f291c5e5ae4bec490b92161a1c47242f785ee2a341818a2885ef0bdc1748a50a91b1a1c578540f8b1a2eaa776ceed14b9490633388d4995b43041f192412d9109f6252827c945f0c2c65682ff145d4d1e1168031005a0dba91ec023247928ce70d8ef31df6187477c49b581d226d4519431b84e60c6a857cd1f2a393ff647e90fb11651616009858507dd3f36ac188ca9dab312434e4d59a17242ba06bc0d7121934fe69f8ffd1f9a09346ac4d3f9daa098c69f5299973e4e8494d8239000a015c94c5251973e49441c38532a66f1d7c48d5321805211ba976cf3f17063bda857d337215d46ce2c6980698831a1c6204461a24e46ca125c8e526aa242a06bc0d704964cd42305085a2363abe317849a9be31cb49ba85a91be139463af895c9c831d6c4af4e0584764d4431786d29bb33594757819d1ca12a5635b908488c3092c06b840d08c2116c21c8e0501b22a54206845b0872130c6ec86d71bde19ccbe64e058496035c206845b087239026f7c0bd152d2a5606c84c3152a38146f786af2d5947d63ad8aaa9ee710cc7b95185b01a2a5a54ac75f15293e1e60086449be334acbdc446181ae092c230957101b132568cc82a68a6b275464a8ace88c3092c06b840d08c214d431486970d3a09dc15682a91bee117229ac0d7049611846f8845d081a4b4c06d888f0a6a4c826f8c0d70496))) (q (ReplayFast.packedGroup 6 0x29744de84052a3d2f9e2d8884b301a42d44d98be7134d3f5e7eb8a14a4771ff416451d38ec628327ebc02105163f5c8e9923b30560c8c96b523b851660ac0108fd705160f248e9923b25af5f044de523ba16242d421d95832a62308c85f827b02b61c5c165823727ca5d5c9f394110ada15ac94a96190a6d474e396843b04e6106c2728db9014a027c06580110fb20e3289dc32310953f5e010828b1fae170458096ac9faf17045808779182a305c7dbc7fd0e430f2478c82c98766474a145ca1500420b2421b91250eae0a2c7db8c810e413ede21b83c525891c8649e858d2d0a2b621f7d12526621dd2145cfd703b60fbc010843705924b141d091250eae4b947db8721163a3ddc136913b0a825fbc5938ac1086660cc331828b109944ee55f826d221a02242c685b10b9a213452e83ff0fc62c6433182fd05251c8621b8139046a063406582d905ba0fa413d839f0e421a4a7ebc3ef004210dc16491250b821ccc3ba4fb7a5ca09cc91d43ef87de285228dc27325ae48ea230c21513c904e6207968d027241821f7c2c900421be421b91250eae16341f784611f6e146c7eb4461804210dc89286f9258a0e842c692e52276146c56784330b621d5c2e69413109e02dc3de8b2b024e06e402f810687df16c421b91250eae4b142c683ef1f6e0f1496b893d0b9a213485c931108c14b5e05391ec9f6f10dcb5892c487df16c421b92c5224a1d5c207858d25ca44ec1f7893d0b9a213485c9311147a3edc2018c270cce29921f7c0a707dd44ee9728437224a103caef968d0272418411a80cb05ba1b3cb5e42c9a6f60b2401095d325ae44eac06c84b109a42d43e1917730194b5e96b8020b06b1d5c9c255d38df22c72a1cd7ef28714dee9bd8a14a9131a0ca44537bb06a16c470a8021086e574cc19884b109a42d48bb89a12162308c38b90b52a62056c139826d0866076c1918fc907424dea145c7ef0fc60a2a9bdc7ef0fc627444c0899b0cc60a2e17e828b26f560d670a80210b6210dc2c698331096213485a90b12b061f0c8bb9531184609cc64b8c5302b61c5c51a8fc9148560ce2d8983198ae2c6270ac9bd1c2a2852c14cc9718a62762aecc5af086e163413995d9109a1f0c64b89f72a3a289c7c8c6731f2145d63b787a69c2b00841648e150b625f0485a9175304b45dc56c580d98a6290abe0c7c12f07314c52e5175804238542d88437216a42c4ac18323217e09ec1db82372f060dccb568b0b0ede45d2bc1c58d109a1f0cbb1cc9718a628f270ac5b1086e09cc70a95d986e62c2c63e8b1caba716c4ac1884b18ae26eaacec4090b1a5d8a164c75b0591277e2608a1285930b24010446188c2277a164c73305925ab29bec105020e008c05942c9937a0b2450a43ef84e645241f79813006e5f02400c58d105220049be54b58ebe288a7bbd3b50e5a103c0ee84351eee1f6418653058ebe274289dc75f1675359e3b784110e8e19cc1568d670551209ebdf923b04ea037408245658e9e3d3a2b1c75f154d00860108a9687a326042618091024a44ecb4485650ac61f1c3e28827106a0f4225ec66326090f4625e83d109d150e6bc18a4687a319641e85417a40645da9dfc2e52b554aee0ad96808ecb29dc3b28a7480f31d7c3ad8b3a8043008403c92998ebe2c6291dc40f014e4834aec969c8dbb130c48740218dba01e43ad875724760082867c2e5219d48ee2698b1c9c6b449421a8c49878a11725eec4110e5a16f421c81df099a31bc2d2911d0e92161c33484a70106021495592ba8dbb254c01080790eb62f7436e8a1497bb46b458e46dd80f21d6c3ab8021163a26f436e8b0b024a2f7452e826f0136314c20287c10f8e42d43f3947d15b21e9c55f82e5042a0a325eec4110e8e19cc36b86db2b3a18a430387110d3a1e9c6248ad925320d441ac83ad046238d236ec41118de31f42d28abf14ba44749f88401013619643e387e7277d0f46377968680f301e41e881598986243203cca97004201e41e8815917ba16f458e84070cce1b74ae98c2697bb285458e826f080e4c4433386dd1102222461391830fce24f414980892d1901e61e884c32f522a5c1e8815900422c7403c8a5c8dbb5ab403cc58d086201e405395df2d3a041408480250dba0314a0b46dd927a041405b9413142901e6c068079087216f45ee94b5041a03140c1818926b601b40844079942a26f421885af1712224c3e787510ea6254ca98917715b21c5c310868902b606847e49439157e1bd436e923b00f160362d7858d0b9a21345c489bcafdf24d42a08a64af53035c46e48db923a4c4446d43d187a22a5abadd61b1b1d5b8e46a951b121d17462e8884d0f865b8aa62c8d122e623f251fd4c51306453451f54c58f8653144c0573393023f0453b56e398a645cc45e56c7923e4c44468561b8126586aae9d6a312793bbe46e891f173a22ea4b3ca252622278a2a5cc43144d1186521968512610f46777858d0a9614e42188bab22ce1c5c341893d099a28542de93e107a21184ae9454b8ba2212c85885af08621d4c34189671e7a574c2a5929892cf259c777ca970b6216342e7884b23063bda15dc2bb1ddd310e98889e492cf4f8450a492993e6259c6218928ad7b573c45256b199020f12b14d629094d574e77b8f4305763b82496c92d13f2310c4b854db9a06533e70d819d1cb5) (q (ReplayFast.packedGroup 6 0x38562c68e1507f216342d785cf109a215c3e1880d18a6390c1d589a69c2b16bc2e78857101a2604ba38a469c135c94a764c47a6b61392614c5af0b9e215c53b9637148d2f9e2e0958095ab0bf410a8f8a94ab1be47204a2585fe0fe4b7a49e385f6419249ec4c32a35043e4a9893d3056043a49ec93d0042043c3ab931700f127663af8a74927b008437c8deb021d241e3d58cda91b71d6c53b421b93c6199c512410f8436043cc198a14821f043c50a446581623824b0d8d7d06062792087c21b0b82119426197bb08ca086c08788db1096035c01089070b821dd4c0248db88ca130c08780d7016245446c244658436043c2e09801021e086c23288db1096035c0108907a1624e6c34184371f4d236e2d8884d2172035c46d84c12dc5119642687c3021e035ca0c438daca2241a10dc10f127a0e340ee810f01ae0084426885110ae42e43d5880d08ca27642a585a9083a44349b2807d11961704a38821b141a2b5417f89e48437130c5a78cdb043627724ecc02108ca213485c810f0df2035c2a5446590ae203442590b1216a0e3408780d7004216c48bb89d908ca130ca98939b184623ec0ad86830e2e10ec7d384c30b821de4c1787212bca4a5c1d08e4288cb043c4ec838d0b1a29542324b4f8876464a52ad10d083a035c2d4936500fa212c85a85b122ee008452a8b4f01ae2b4452e82ff1dd92d3e886841d0b524d9403e97a294ab42d42d891772f4623ea232c5c1021e27643bc884b216a16c48bb90b1071a0084a988c1f2736308c0ad80b70d061c5c2328ad91f261c8411a841529625622232c857101a043c06b84652bca29461da8e4293b3043c0ac80210df227641c6810f0042212c85a85b122ee213485c80d70866294452a90b1216a307c05b90bf081e08d4a588cd494a310dcac18279081e035c2d3936493b30e3442590b50b6245dc08789d90df200824ecc40f004210dc42690b91096035cb6383232b060edc13c80d726ca169ca5948bfaeb6363c455809b117d0e36087838d127b16bc2c6876782b2173a1c6c10f01ae008442687c3071a58743b3961728be25ba3b3c6f91fba5cca1c6c857101a212c85a810f01ae02c401085b11c2a1d9c2128203127a0e345f3493d8b8203a43bc844b1b1e038c7774767821e385442687c301ae53b21c6c84b21624e6c3418c230e2e42d4a98815b183e02dc7c98237087644ecac183c904f64f94bab93e72c8615b42b592950a6e122436a428b89865062087c10f051660aa1b9c9db2a3628121b7d36f06dd043e0878a148637109cb3e421ba94e27620a6c0c701960042087c10f051616342d8814d06360dcc62b8ae515e216c48bb90b51006311c215821b16750dce0a6810f063616c442590b522ee2b9442b880d05160dcc8748a47109a42e42d8884b216a45dc572858d0ece215c40680210b82106413980a7241a43bc57485a9071a52e49fe438d884a564c2d890b522ee2ab21b9c28b063616c442590b522ee2b4a18dc10f051605342d89831169e00820fdc03706350536087828b00420e341b985b10b1a07ec52885cd029a10942d883f725fa2b620fdc4250b6216345a785cd03f6200cac9814d957e053449e4b4f83f6212a52ac58d28724c44574437380420a2c087838d06e617043bc85b10b1a29542e68c29169e320449e4b4f8b62477cb728b4f2a1e1964b874c29814e3e6c32c8b4f241624f25a7c4250b625b946598acf15d20fdc97e4a5586e629462d8884b216a6092507c43b03ba106413980a71f36456cc09970286e710942d881dd03f6200c425959306e6294420c8cc7141e2b02528c42519422972526cacf262228f2507c1dd083209cc7cd8cc7185248321c6c28b15e507ee8588c230e2e4e6c34190b52a62056c60f80b7217e10ec19182352b064fa41e483db28560e3483081fb0ada15ac94a85370916040a4bbcaf1239e2bd24b0c3fb12c22d3ca0187c1034e5ad24b6c7c3141e2594a24976a92c342641fd8b4f035a500a169d44f2b39043e145810f05a612f62e0946930110b4e087828b05a612f44bb90210f862014526896512c2258c4b684212cf929365069747140525de2d88be7306112f650a802108760b4c14585c1021e037c3be98330e420c4c25e880f10ae203442687c30b821df4159913b1e0a0e84526897728060fe4183897e92ef25dc17e89b0949b314c5c88a51149a1304a4144bd909619f47b384bd07424b7225ec857101a295425e8983245a25da52ac857101a213485c87c32c6a314ca018a51239e2952169c28b021e3edc7eb85c10efa0f1c1694fd78b8216343be9833078e3c6442590b5183e574c05b808902093ede010828b0b8251c4087877d182a3eda087c5c1051600847eb937b021e1d5c58091d325ae16c43b18ad3282e53b296bcc7309ca19cc3a38c8f014a18542d2846f28265b94380868f0dad043e50a810f1fae0a2c96b410f821e2852169cccf1e31043e010828b1fae4dec08784e5014a022433985b10b1a0b4c1118c8308de504cae9893d0b99574e425884d216a54b43e19531033e079c4d354139e223c1c2588f0a85a7008463986732dca3c448a38f0709625f72087c0210b821de478c810f05a6212a087c5b10b1a173c0878af285a709cc85a90b12b0654c485f81a703460b4c7aa8d19092a1b629bdcfd705160f1a96bcad915e6) (ReplayFast.packedGroup 6 0x19f451b853f0eca173441e8966946f29a4598866719090fbe21a83ee93731c249ac49779372277c1e88a370a7e16b42c685cd109642c460d8ad10b1a16b429f85cd109a42e442590b115e24ddc54489ab12ee0334bb28db9149528de21c853f0b5a163401085cd1096213c85887bd183628dc5728a4f019a5bc453c815b2e7a4ae405980ff00be06dc70483a11a39293e2c685ad0b9a212c8589377183629fa51bca37137a16342d6853f0b9a21343e181df2eca325c5278ba92de24b942bc8e8f1479293e2c685ad0b9a212c858937725ca29ea51bc9d10b1a16b429f85cd109a1f0c64b92e5159526e64ef81df07a2163401085af13722bf44d784c12eca173c9aa8a4f109a2a2c3e1843f019a2ea4b788273192e15e416c9799156526e64ef83d1004216bc2c68a37165e130462b9355109a1f0c5498a7914b2314c4dc4a79887209cc7044a378b5e163458884c126aa272c62b884d0f86077c2c69765192e29e45d496f125ca15e47478a3693bf2f742c68765142924a629f858d0eca277c972892898531cb488693ef185202740c396f09ddb589c5694bd5887a4304104856b17a938565a58a030e3a3aca704c0cd2a025bc25ead3d32dd60604830885301fe00940fa454ba7de152a390caf52622292a2a5d1b727690f461e8858d00421704390854b0b5e578c2e6884b109a42c485c8bd5019a5bc457f8c1b1c1244349f7809d030e2b4a704cc070ef229047aa96eb0ab92f5601083d10e42152c4f8caff0b1a27c22a5c54b019a2ea4b78856b24fa445c0889061104f012c083454b886e2ef428d858d0b5e2c4c29f85cd109a42e42c687650a951c862e0802107a2209caf18bd5180e163457694710b5e173442590b118362b4c3908c29a21a02749da841d0b52077421e93d320c244ccb1792ad0cd25f62390c7791eaa15746408720980f4cc4aef87792ee52f562c68021104e2bb44f8c7651419276e36c86d50ce61de2413c3d10042209c589853f0b1a16b42e6884b2162306c56c89db166e46b420780210b824b949e995cf02721574bc48ecb14ba0a1c7a686d116ae08f4b5e49e7a62229724edc439014e321cb4e856b29c6083406290c312db009408448278b822c4c29f88270b1a16bc29f85cd109a42e442590b10eca306c5018907886a2ef42a54827abbe209c2ae819316963992413c0a72d3a577c972882687a326f41e8802112da241c2c685af2bc6173442687c3192e033421f81df29da09cc8978ab90446104c986868e920f25b41e891ad13b6008448396e1256e21343e18c5312c2291a483c021120d276eb788ba90af2033421f81df17aa44bc74780570d2208fa4b6c3d10b1a00842d789db2bc6173442687c3192e1f0c2e094710b1a2bfc95b876513f627c4b0b843b04e630347c8896c93b72f74b70884d0f86314c42590b10b1a1d9460d8c0713b660a4189840b076e1e9c610876f13cd301e20690fb2bb12f760108b12970b26a4a8d897494ab1d9460d89628ecb10ccb7943d1937a00841e88765235a2bca3b2c58d0eca16bc52a96e1109642d48588fbb1563306c5014a558b822b8450f8aff22ee5a143e78b2d0f8631bcbe147658b1a16bc3b296e11096213485a87c31f76325c506917513ed1d962e08a1f15462bfc21a876f08221e9c22b8ac72f860e843e087c70f8642d485891830fbe2134a988c1f27365edc2e681a5058231f48e5966c87a326f401083d10b1a16bc3b285cf109642c45898a5198362b624b0c58d120e5b8442687c318a65d8ca768b9914ed241ebc38b3287a300844de858d07a21d965898b1d0a832e14b7043d18b5e173c42687c3192e2bcc9728abe8317200c60394f482b34a3cbdd410f87f616442d8842512c2173464f928d052d024e17e95aa8043008404981591dda1d8cc1740218126043c2de802117524a3c010810f02b2024c37c85bd17521d6c36e40938316056425e818b0042043c2de8ba901ae05643ab8093082254aa049c7570eca5f240498b370cfa02c46dd866325c1062e0ac818b07a21d8c4a543d18316056452a802083170564c15818b1dda043c0ac87570b5e0f445ee8b370b1a294445d89c50a82172c483885094a3314c55887c7120e24421e8c757166e1d6cbe789d518a6241c3e3418b9dda035c08781590eae2cdc3ad818b17ba163446e8a652fde0f420c5c0d714ed05664a98eed02b2163470491810d0638540c58eed01ae0084087843f1f4d062e5288e090b1a5e745288e090b1a00840878eed01ae30a42c68f1710ae2034bce94a7214a1c5c21f818b060a438a528ce091dda035c2c685af0b9e215c40688dd07f2294270ace091dda035c7c98e149c133bb4704928f1f6e3f5c087974915e53f5e77680d701623f5c7ee80931b093f7677680d714b93f5e77697a91dda16342d785cf109a1f0c62988ba9f6f38242e08eef8eea3d22704ceed02b2382408780211f263bb477797490b1a035c21f8ad322da1a0c7d34eef81ae16f477785af2a362c72777c8dd14a616342d785cf109e1ef421f96a3258a0834bf783a102b601840db4e099dde3bb406b80210b1a1be47044eef9dda3bba7cdc8ad192e233a777c0d70b5e16342e7884d0f863bbca8d8c5313a93bbeb998eee947f28fc7774f93a7c2043a5eec76f0e5a16f40ef85a517ba4e943348e2e9ddb043c2de8ba90041)))) (q (q (ReplayFast.packedGroup 6 0x34605f802101a203d4478858d0a7e5b3c38e87650b1a2fec42b880d109a1f0c55689f7049628f4bb194d11336057c53d424b88861704603899b105e492a07acac701a316342d783f70762109c64f853f162502fe07a80d1017e3c5c42887ab0986336c529421f906a0b820dbc7d902a903d606880bf01ea17040db93fd0042130c589853f004217049da87b51e7906de06880bf0b821de4c0240bf817e034448240f581ea02fc06885c10efa601448240f5804202fc0688b130b1a16bc29f85c10b9a21343e1890509863d243bc9811190606da068c0bf0042170407a8b130a7e03442d4890d09863c5c428884f0f561ef493e910d023e3cf42ae87b509ea136c640963b1e3a2dc47648b6910321e3c66d919b043d086638e851881f3306c47d40d1921a03442618b1d0b5e546c52e40d1921a130c0108b130a7e17044ef80f91dde49940689793036f157479e40f993be24340108b130b1a16bc29f85cd109642c460d8ad9163a4b9421c92c50742130c2c685af162614fc2e6884f0f7a03e453d8061233606dc08f815b182503e62d7853f0b9a212c85884310ea6173442690b9157e100c07c873881eb02fc12580f517ba14fc2d7858d0b9a21343e1828b17ba03d410c835d137a16342d7853f0b9a212c8588c1b279a291c29f858d0b5e17349e6884d06e61f0ca64811f229a104451e8a65076e26e21aec58d0b5e14fc2e6884b2162306c42688bb0f861044396853f0b5e32dc62988cf11a20edc18991dd06e6235c63787092a5e0d74327914086e720cc3e1853f0b1a132c092968927da0a4625784e6849702fc07a8bdd0a7e16bc2c685cd109a42e412584c3052222b4198d31111790a463e18b8918a6237a125c0bf17ba16342d7853f0b9a212c8588c1b01ea00841258291170a2f7407a92e50b5e14fc2c685cd109a28fc8b989d4852316342d7853f0b9a212c8588c1b1f824f344b08a48849716342e6884d0f8653142e88f9b115a2e6446f40f587a24a3c5ee83d104960a444de85af0a7e16342e488510f5621343e1884b216202445c683cb0ea61a0c8d880b701e90a465ee83d10b5e14fc2c685c9109642c460d829115ca4d54542429197ba0f44198824b0b1a0a444e89355130d0a462d7853f0b1a172442687c3012253248a69689023e0a448298aca85230edc63487092b49092e2d7853f0b1a172442590b11836092c47b85af0a7e5d7c148433187a22f7419884c1098624742a088b886632f742d7853f0b1a172442590b1183621341e8840d06620dcc7fe84650a6a26a2232c5af0b1a172442590b118363f044d343738b1a0dcc2328fc115ce4d54543446595ca4d544c2437391f24d54470433187a22f9c5ee83d108ca0dca07cc5c9109e1ef442887df00c20bbc8cd83b301f20cc4160826a88cb16bc29f858d0b9211944c6881716765c7c4e84465909a1f0c42590b10b5e2e347e083cb0ea62cec3438aaa86e716bc29f858d0b92213420683732ebe119445c88bd2f1a22c21b9c5af0a7e16342e4884d0f2e247c5cb83728f2f22e49aa88ae87a3086421c8bbd07a22f7429f85af0b1a173442684c3116e2e244874535909642c460d8fc115d1119665b90fb11e50f465ee85af0a7e16342e4884b2162306c10c8439177a0f444d38ae91f8223ea1e8c21908722ef45ee92e50a7e16341b989bd1f8214d21b9c53f0b5e0a4645d8cb711e108662d7858d00422c4c29f87650b9a212c42690b10f8642e410c80b12c3a22fc23284c3183616bc3b7890706e508660108b130b1a16bc29f85cd109642c460d87651406008458989290b1a16bc29f85cd109642c460d884d0f861d9410c8a55118602447e09689140a31f44fe4219886a4b945de88cb098624b47e0896e817f25dc1e8858d004216bc05f821905221304576853f0b920fbe42590b118362b42148cae515fa306c38e957302ca225455b87971902439457b4219817e16bc4bb83d10b1a00844f893d3305a2bc4576853f0b92212c42690b121724ddc54480cd2de2283c0c097530e41057617e9064817f25dc20785af07a2163401080bf02ba08642608c5726aa212c42790b10f7a0a4429f8c1b14fe2ea4b7891970ad6056c1d090d724f90a46260858d26aa103c5498ba92de2465c2b5927d229e015c6c6979115ad08660ae858d15ca10b410c8b2e82bb17049e9815f07de0a440ae43ef8b822c44148c53f02720fbc2ae8f550eea44349da8f77013a09fc3f0942b2fb1057e0668bd4817f16bc2c68021017e057c62b884b216a42c4148876515610a460108a1f0b5e45dc570415f8b1a2b94216815f043314fc0dcc71d175d057e2c68a1d10ce5a1205fc40f0b5e00842e083ef017e315c425884d216a42c43f1815f26064b943ba910d011206e44f2866313ee118417e82908373103c98185c1273642fc11b823502725e242ae95e70d4a1aac7a68b6d1e95057e260858d26aa05743b289ee82bb13042c6978e817f17041f7840f0b5e163401080bf2606465c97283a12b9e219c3ba85cd276a212c427811f216a42c43de81b900be057450e90bf16a208d409c855c817f1634010883d221a022405f815d8eca288a05fc5af143a29a4550886703b610cc13796712c3e57bc2e691650e2e056c0ae815f017e2134344868b057a3f243f18ac507fe567c14686e1043120f62d7858d0b82) (q (ReplayFast.packedGroup 6 0x4322160c43d17490afe92e81d485731df44fe426ba6b603fa10bc59b06c9025e17c95da811b1d84531400385da0fec2db8427089624e440188051012234cb8990b521621f7c04680972a62080c9cd8c23021a00fc15c868b0d120afc160878b00061e7c1ea83710dc217a41888217075e018c1354a638b6e0fec2cd8427172235145e296d71006025c08690b500ee080a52ad3df22b9043eb1f810e949f031c0084a3f9ed240da51bc0650021283e0998143002127fe2d490d326e627f69ba92c718d527ee2d28401083659d40f5811f0112140439f90ee93e31c744a249b9937204224efc5a10ee2177a4dcd66100f603724d2c2210021261e33389872621263ea579310930f470c444455f898a157a4c2c7732ae125de182946092cf167c28049618826331a4a4c40921c124fe1d489449273109c3e087c323065142496c3db04f24d92494c70127cd247662987c1084e596c61b4907861e46aa47cc415213a04dc83081f885c342d440183a905c1239e04d94bb18a517462cc85d091c30b9c1d1830f1725237ea2b93628d5f237c357959491bf4e7477f46c78ee24c5a2afd3270abe1b1a469c59b2c59233e27c9630909f106c42748bf8d623d62457c41b0cea181c3a6486787922d3c1e34851a56e2512427d52f2a8e1d3241ec273087624e241bce1b09be3be241ac921129204ac49f482f894218b424c4819905e252a40bd0eb2e251ef63408f628f6b601c60f4797999646c23c7c10d17a11d961d0922c8ba30b9c21196ec8ad35c1c850456582b61a322a0c42f2b5914d62d2870927c514663b78e348433306c0b2821885871dbc16144598816116227ac279002112be015966885c30fe42119512817f0b843b180be85c312bc17084bd017d12ae25984ab0ad112be1b980bf0eae2cdc01080bf05c21504257858d2f7a276498285ad09e90de63e083790f8913d662987c3109a174c2e544af895e0dce05f82e106e6146425e80bf004213d43ab937518d6183433d864b0bea2d7c2d4854100421704391927d003a1ed42b2451985c213d41b98021017e15042c68b130a32130c2d48c87266d146628c94b486e702fc17094b5004202fc17085410a6a008405f84f509825ef43ab8fbb0f9e10cc2c689d106e659fc593880f1595150629f97bc8a6b5ef4a5a858d0a33058c7b944f580f202fa273c4c30f9911960b2816313f5061e9e996eb018a30acb5b913307b2028c830818726910de641a81d923290b861708af3017e37ac3ab84d285c30b8405f982b017e46b46f542e1817e0b84c15436fa40653b2170c021017e0dbc6f584e700420b8405f435d842a35ea170c53f1bd61d5c2e0837918de1e9c2ae835d16961c9c70a8eb31f761c7417087ce86f326f420887570b1a5d8c3e087c70f8a42d43fa87e70fe23eec4f289f7080a026c0918379140610d422b846107421192273caff0eae16345358a1f1396314c04d87c10f8e1f1485a87e70fe251f45708435080a10443d38457158e0e8410a812308cb563c19d83d30dde0a5432c968687a31d6c4ea421f8f821f1410f879486df008405f836f08ca0f443ab8c8f0b4a1d1c377867326ea12bc2d6858d13662be40ec812517963ca49de84ab2d5e20da257c0bf0eae55c2232c7572ae22bfa1e8c0bf0eae1704ab88b0086df0f4405f8757191e1694339937500421704b05855d16260dbc8e981631cca1ee405a89b317462be21b7c0bf0eae28543a386ef191e169433993751f761f3c3ea88990dae1a0c98384650f4e0dba232cfbb0f9e20cc2c68465138a56844cd44659f761f3c219858d2cfe0dcc56043d19bd602fa17bc2f728410f2e1818a52875705940b188c286bb102c0c987b906260edca9b428b94c62ca2125c4c11621057e13c8b4e821f10fc70440d1882609cc90790da817f02fc0af80bf17ba163429f8bfb10ae20342138ca114ba034405f858d0042092c145810f0a7e5b3c38e835d266223ea1aec58d021e14fcb67871d11ee163429f96cf0e3a2fec426836f10ae203421391650d061d941ae9827140256f4541435d8b1a14fcb67871d17f621341b7884b2162110c9bb835c86df320c170c9a706e62b72087c91505c24cc42d7810f101620a462b8b10821f16bc2c6836f0982315c8c0935510961a0c1e590b52b7a043c4d2896a821f043c5c883ab13fd0f2e540974713150dbe56f974713910b8622185c1190619ccbcd8b2d24962ecc4e5428b84961cb406880bf0b1a0084145853f17f6215c40682e106de07743fe93312b1a609c473436f8b1a0a2c29f8bfb109a212c858844306de4ddc29f872d0b821df4407855d19761ff44c6837315390dbe2c6853f17f62134221835d8b821df44e8880f06e62c9a170c58d0a7e2fec42b880d0e5a0b840ee87fd2662563447442e18b1a14fc5fd8857101a0b84ac683b524962632145c915266216341ae828b304e0ed45c889c886bb110c2e08c830ce62cb45fd8857101a0b845d985c1165a56341da924b13150b8639687fd181a15cca36428b8b5e1634405882917f6315c433424b817e0084589853f0496247c2c684270b5e0ff41da8c9e84971634589853f0eca110c2e08c070b1a2fec42b880d084e4594341824b076a109c5c8844907fa263cade8970849716344698bfa81a302fc068815f9e2e215c40683b52ca903d604484af06dd) (ReplayFast.packedGroup 6 0x49d491086731716105c2179279161a14e44de83fb1272234cb898089023e0ab413a919902e60194b158fb2961b10bc2d882ed1619431e21785b10b9a20ec8c1884a9faf00845f58fd70b1a1e74010813f24f22434af593990a724184863806502fa0e840e64beb97d648823cec4c30f39432613782e526fd431e2d8842f2183026464f90bf87f2297a84fc1470a9a5192845c0bd121d321e21785b1190e0b9c52e472b8b62173442b880d29a210bc3958978a0a71a7431486daa06f04149918108a04316442c589689fc3468484b4fdd8b1e5842655c06b002119962c7858b14350bde25e895902b22a5c17b866515e62c6454b89bd0ba632aa586cc57137929b64f296f912dd25660ac8a148ccb19947f08beb126702fc4ad47818b1e162c58646659fba170481089330efe2bfc4ac9399011219f47b3866516621e0453446658cbe19945364959965e3204b05842f0b620bd481b8b20926716c42548aed017e24cc4ac858d09825dc281bc58b22de0fe453550218042154caf54ffd85ea296a7eeca1f1fae3f74bf58a0c9fc32fac0104fdd8b824fd27ebc4a900410bde58980d705ee1704a354fc987f2509a463ca23098e231a7e0c591084a16c426083072c8d3ede62a8071023e4aec0ea4fad8d621af487e4fa78626105409f93992e8a2a4a7cdc3fd0b1e14ec7c9c2f923a93e462c884250b62212c42690b50f86425c10190992c5a04a409080769eff43cc1f083bd08164b0a7bbc75718c13ca6101878f807e1e3c0f441678b6242d4a96909704063514b6b81671e5112b625687909ee706b40d396809e53006c03b4f038b1e5382777d11927b53ace2f9954e9d1f1c9c00e8e518e3a2ab271ac6eb063d05660ac8abe9c2b1d7c5654e098eb62b3a6dcc4071479363643a8be9292935ee23695ec94af213495f49b7936e4f4452b4d69a4d630e20c3c2eb030d056669e8159293a2bca6b3c53b138934a638e89a6998f1c7447d4c31817e252a4a1cc1b128521ae05f8e5085831c7426090a482b3056455f4221817e25020c3c5af0d0e198c4354159830e056411082c1186108860f9822100410b061608ad79546251695b8a8484432b5c0bc8cc700d6050c29c898d04420732498cc53126508861d0924a830f05642218d69044212f411081872662110c2e085af126235ec3be89d1101e4ddc2c689c51132130441485c90a7214ec66389ca92634cc449185af07f62d4c05f895c84431d8c0c393310b1a19cc20b84231a7a08844de83fb1acd061e3b18187218e34a20c3c763088617044988d8d0efa203c6dc81f3030e02fc4ad960b0aba2514393871d211536e62d7962516a627426c6c9311af716bc1fd8b53163124c62e08931017e008449a892712b60b9c6148c81128a1c9cb05855d0e3a407a6b4c4430b822c0422185c10ef20bb47824d67811207ac6a287c3074221346b385392dbd359e04f80a524ba07440ea8065141d085e1fd8591042e4d5c25a9170924702fc4914d3d817e254a694c9bd21a64e64051809d1589331e56b814315ae05e403581ce926302fcb7c8930986302fc49d4159952e2afc0ac890c907759dc62b916f07f222b20acc763186248841798cc7084605642548d3d1a5220ea69ec4a9190620ee17984230b5a26f441d8b0a9a532cfc91085ad251e16348b885cf07f6215c4d3880d17ad056661882f3198e035c22185c102b21704641978898631d8c6638c31095234a2618c02116261d8c2d682f3084630c2694c58d137a427c52e4c31817e24d41fc858d1861331e663890c9a3b0b9c46b4cdba9f246d2665c0bf114d331e22185c116020bcc22185c128e920ee29d8c568d431c7460d883b0d4132ee38e8baa996f16443b19794992f20a495f4c8f8ed616441fd90d0990f03a44e3916e990b16b45894c578b225cea609cbe70cfa3e2a603c42522f52f9e20795ce8da7089cabc86d28a8b01ac0e385448da74e0496d86d297ab05c486c4bd1861e08c4895816b2a192e960ae943703d509565d28d291f5a09547bf4bcb893658e48a54bbb87b24a0a5d9c3d902392ebe004800503312e965d2824904c234f25d2cfe1048e35a25d1c05122aa21ea5ccce251c1e06946714b9780b206424fac007000a50524f0c9e1042a27d25c9c00717751c4e0368067002119fe30687130cfd2e2e052924297130fec3dd47058cea1c14b1d4b8580ca154cbe54b6980e20732110c2ab055a08841f1827524ba083410485750192283cc104b59861e575a5a8cdb90196311cab4883c82f705ec0b8935a965b17ac87f938c9653015c0ea484f8b4a213a573c76f08ba5d846b34ad7a7ae49e41584ac5a4ba15b42b5820d04160f840648b59056105b62cb84051006201485a87c3183e54c4b1681e9007e0254045816c956f1dbc6304a93aa520732543d661016644c4a2d4a83818e4fa2540c319026a4d2237ec6fd172129e69ef8c6a94c7475c5f480fe93fb21048fe8d8c908710149cf480984fe1f8442147f384f6441a0b6c12102d91fbe13794d1171654fa0c3c5a9030e4f4c47c89fc8fbf488c1cf479f883a16a49bc934685830ee4160478b80e250ea18bc3e9062e5c0a370c72715c60072345c42710a91a260089131263d19be89881ce8bd309bc17387f30fde1f9c40282931e06220a1b8c66f0e21043e139810e86cb04f40fa4311884e))) (q (ReplayFast.packedGroup 6 0x1e065f192bf12f511363c0844d10751e0622688d70f02202c2d8893d1609235e22688d19016294a456c58f0b22260a438c53b14c920ee4058904902b44ec4f2480ba72a34f23c6c13f082a0c4c1dc95288bcb44ec2f24781889a44ec69e85e5a72a2832226d13b089a232c46e82f92dde243a226c44d0b1a0c142b38a7707f25a5a2b3c30509862052226c4432276179218bc96f196e2792099c6ef2849026669e8133077a2bcc22685b11a7a026418b84a902660ee41d084250ace14e43c088dd07f211245e2880502b61f0c0e7811f229d1e062c68d3d062e12a4bfb844c8acf10942d888e50ace22b417c883a8acf16c421288e51a7a4a04bfc88e50b9a327c42b83f9101a2f5c4ba444d9a7a026418b9281095204cc1de83a1227640844ee43179a7a04cc1dc83bd074244ec18b8539089a04fc86981cf0b12056c2f285670c2316c45e283fd217d17965138a0d13ca211c465456795a260bc5d6444d889a0c5c69e8133077a0e8457985b10a7203a4b118bc5100a056c3e181cf023e42644de444d9a7a04cc1de83a12276113218bc0991a7a04cc1de85c12e9609a469e8133077a0e842b34269a276285204ccd3d02660ee41de83a122762c4c04c8417095209a429c844d0bca051ca9787090b4a073c281850118ea183c268836303320f84a2c83168bcb14ec6b395ed0c222b72226c96f0b222772134cd3d09520ef458985ad07720e84134844d0bca346c215816b21ca0a5a2f2c5ad084a23944d385ad02d658945e2444d8e12051c26d8733077a0ee40cd8321233e3c0477c8e1b1a065c5400a8e5b021a04bc3c688710bc909a62d68269089a5fcc2e6884b216a44ac569444d8b5a10944688781089a23944058c97134509a68cf90210b9a215c406844d11ad026669e8133077a0ee41d0913b16260264640858d13ba09a457949dd92de232c50696c313c9235e4ee95f31189234621285ad225605ac85a8297178a200c2c583f92caa235a3c0c30505f223422b3c78115e616c42e68857101a109464f96552bc909a62d6826911f6579422cc16b178909a6b2a8d2f15b10266589809902fb14ec58540998f0216b40be85cd1096215c85a880d22562b4c7818425013229220bed19f0cca173442b880d1e062832099d13b1a7a17042b381d503ae04cc0a1826922e21cb420b910718d205f486b823f0bd618bc9e191da84d334f42b381d7027e050c86581d51eaa346478c8cbd08b209a47bf5177937a03945795175a23608fc317849e88b310ec0bf8459223145c6a8e8778a2db1dbcaa5515fac1214eca4c8adc8a67446c299823ea20f0c4c9b4815f141d31a60cc915f00ae35a23bfc0512a21159e69e910722e234f421d831326d21dfc396841702be283c634870121e60c4c69e936902be283c2b386df087617045a29361046e1df469f477f9a7a10ec8b890f30b821dfc8b68d18a2e334f48b891078aa6441a7bfcf7f1ebd45c62e0951d28e244ec69e831326d245c420b815f141e31a436f85670e021a3c21d8b4526c208dc995415f83c6057a8b8c5c10ef234642e0877922db3c641318f049e073c0c226515fa3b6525402b8199047e0024949514fa13222ea781cccf07523c0c57449fd8aa648fc24d44f5ade205d40b7963f019a10fc03584f481ff5bc4066843f01fe13d44fe8547005e12728a0c4c32f3944ee21f8d3d22760c4c0bb92a107724da48e0823727aa1a6c9ec8575019e283c0e6811d2e5a009c919836083a7154c03781d2a27710fc69e93d5220d44be2c592bf0996493288ccb130b8257b46b3853b084e1644587945314c9445e17d830514a5441e58992b715b143a600e8e630a2a3cb2524c8fd05f62922872c5911365438e08f8c90a16f42dc8744931804224c449241e78b224f3c0f350e1939a44ac4d450dba2365214299c6390a6543668c595c490a314fc428489d9196058c44e50d79ad25252777ceef10e541a63eb923e9fbb098c1338f0e9faf10fca8082089eff015c8af4e319c6206a468c44f589ea53f2755ceab0a2a41a2026c04d00e535ae95b89a899f33bdc12d8f3e997b35ac9358820992310142c881e88a8f13e42a382dc984316a4923963a8a8f0b6488090ff0c66151a5f5c273082632423ccc2ef0f3124ce65e8cf886e7212c8588ab085c30b84895421786e62c3410b840b02b23dfc91089331fae0ef45f58fdd0b5e5dfc22a8b3307c2107c50f89cb18421f3c4268201040617340ad80b70a72075408281d100ca027c9844933956e24ca7bfc373161a085c7eb8ab718c21d5c5998a6b1efe2e744e54fd7961a24ca1b9ca9702b2085c586837308161fb4393801d23665eca1b9c44306e6256a586c21700420ef454b8159161a28547eb8ab718c225643ab92af0b6226f458e959d23063bc4a968ad89faf2a5c0ac80d7142a297466c890c9eef130c4654b0d842e00847bb8b0c971733644c04b0d952e2c3410b858d0042102c3f685d3085e57d405b80db1ba2154c9274b0d952e05648d98a22946f10c40c34959a4f204fc9cc809d014641840b9806503991d6e3ad8ae892731d6c59546c98d920a3a469c06b146d1da6b6581d48e971a1c50942f79882284a13ac76907f616c421194d1031620143a590b50f863ca484b421796262bcc3b1895915e62a5c01082f71fae09d421785b1163a26f4176821684eb) (q (ReplayFast.packedGroup 6 0x4861de8b6881830c8401f8a970b22079410b85091a7a0c5c0608ab70e56294a060c3211a7a00fc10b8509062e030454b842f03ca1e0442581210a120c5c2d68a4b1ffa315a090c3b9062610d496e40c1864200fc10b8a97085e164414b816b148502669db91fe811f0c8401f82170b5a14240ac808f2c1203044f2408f8b220794190803f042e142454b808f013244648638904811f0c8401f8a97042e1644099808f1a7a0ee4189812082670c8401f82170a1205640998167ac120dcc5f140998b22079404c965682670c8401f8a97042e164428485c102662c3c217829702d623da099c59102fa595a090c435080a14242e08121161e0ba4117412197c603a696e884a811f142418b965711b9022e1908077807e05644f2403f807e34f403b913b17a625bc045808f007e20ea047c08f088600fc03b913b1a7a2cfc4f28a030842333c61b40c1a7a2232a047cd3d007e1792045c815007f00fc060808f011634f403b8bd313aa0be4b77403f811603041fc803f1a7a01dc2d88147082e1c24407952f0d9a048429c858d01d1048621294250a060e8463a94032c0e0d8c40183e1216a5132074c3f91f2503060478d3d00ee2f4c4c0408f811e0304045408f811634f403b8bd3011e2cfc1dc81e8811f023c523949914d5023e045808f0183109404b408f864234f403b92810a9a022c1fd8591084a2f4c2d884db0336023c84b8203018204cc3c740c19a7a01dc9408a76811f42d4ace8a76811734f403b8bd3272a26cc03b808b11a22e7469e9395167e2c12045cd3d00ee2f4c9ca89b3011e00fc69e93950b6201dc0608a530116164469e9395028e1694384880f2a5e1b3436887270e064f9c64d85cd0a7201c424f84a10a02446c23f8d7b09a2293c16e40c19a7a4e5403b8a53173a34f49408870807f163403b8d3d02ce0ee40a3803f17a6109459f828f0182328440290b9024214e44ea8fe52849030603b83211a7a2f4c01f8167167e0ee414780e90b62136c159819b0b22030413485cd0a722cec099818a84d303a442687c304d10a3e4c081e9915a03a421285b1064234f40a384db033607a42e68539284a1bbc53b873902661f2c44041e9915a03a421285b11096213485a87c3212e080c3c78a7682cf00fc2128407064234f403b8bd309b60acc0cd81e901d2059c6508803100a42d43e190b90c224384147858f2cf244ac4e44611818209a60c58b3a82cf00fc1908d3d00ee2f4c0f480e9084a101c2d884db033622b453b87af02ce425c101853902661e3c4c041e99a7a01dc9ca861082cf16c40b382690b99059e42590b502cd00fe69e807717a64e542d8803f167e5fd439080771a7a4e5401f8b3f14a6213485c87a4807f34f403b8bd3272a26cc2c8803e81172e74582403f9a7a4e5403b840714a62f4c2d88721109642d401f899f225626ba01fc84d0f86212c85a85b109b60c8469e819b080a07ac0f480950116202c1018201007e043442d4407864234f403b8bd309b60acc0cd854d2502427c203842501d2239448e858f2cf204cc4e8818b8b1e10942d8818b0f97235cb5a41339a7a051c3e187cb100a2234b118ca3074204ca48ec4db1676066c06089be91cb03a421285b109b622b43d79097040629dc472897f148a1e3c8758cb891cb16c4b5044079a7a01dc5e993952502136c5298b05080e4c44440888b0f360c8469e93952fea16c485a819b1356202c10088d7a16a3ca2405c42b15a51ebe4568a7725a229d2390d82d0b9d0a3e4d4828f15c91846a25880e84d316444c0407780ee09a2226c1d7039a14e4b1040779a7a01dc04781d30b62113421287210c222b843d792bf15b91ebe42b880d1942291a308c4251a7a12a42d887af02d60ea430847af96261c8669e90d30b1212a4af589590a720e84860444d9a7a01dc04781d321a6162425493950b621c84af68aff0b9a212c42690b521721132390c5b11a7a01dc04790d30b1257ac29c85cd109a42e425493950e411e969888b04889b44ac520416782ce291a0e9c3b91f4d05b62c7858b14cd01de03b8a5c82cf44ac535407780ee09a2094c4c1188901de4de812900ee10942028d3d02ce202c56e416782ce01da094c077084a10141598d3d033604a429d816702da0be4225412981ca16442d88f910b9901de22680771a7a2bcc20b83bd22d901de4de812905660c8469e819b00ee2c9c060c0e50b2210942d883012cfa5a444018805216a1f0c84b82032cce00fc0868095011604bc06087a50f5d01de094844d082e1cb469e807711ae14ec597816715ca0c4c1dc817f220e074ca84416781ca164421282b302ce1f0462948d78b2210941fc85b10b9a327c42583a12db20c8c5724077856601da094cd3d272a2bca090c3f923aa0c044e8407781ca10942c885b1060259f4b488803100a04a409090b50f86425c10180772ccd11362268a5c918f3eb46e74871a72a2c12226d13b089a25bc226883ba2762e74513444d889a26f2405c2f907720c8c960444d9a7a2e749ca8b050136247460c8ae8811f023c48640fbaa6201dc60f408f9a7a11342548d3d089a105c04785b101f60ef48b68a5d137a3ee49e647ab9ace272a18bc87114d503ee8bb808e813357b458980e51acd023e22684170132017c89d8d3d13ca25bc17d8317011e4f6c50687c7077a45b43d588c701f5) (ReplayFast.packedGroup 6 0x87e4e581d911c229aa0dfd31114c904ce585821f037e05640998269162631942e08779007e1a04486822f0b162c148a08a7684d30564134890c826709d4099821f18664f5c58993d9098614ec2d7858b0b92212c8588a5084eb087c48641bf843e2efc58981bf121a092c134c4c30a7616bc3c38b1c849700fc55f41bf8266087c5df8b13099614ec2d7858b007e4ed49f7966b049609a4418815b037e06ec41c851708e21262134c43f2e5a0834098829b0aea2eca125c43f03be1cb49da85a927de4434ad3841d023e04c49b284e904f21bbc1fa8c6b2c765bfc965422f8dee3dba10fcb0b0266087c125822f007e1a040668159007e297458e8af30dee103cae797108497162c10f8133019a31349da93ef221a04c404e97410562497493d95ed15123bb4b38421f961629741258133019a056401f821f0d02110c2e0877904de0b9c2118b1d0dee32b44c3881f199a0a0a10fc24b088604cc0668159007e17049da910d0572047c0448c29043e2b62125c133045f033454b418b87ee062a10fc26f05ce0fdc1d185e911060cdc40286ef0fc6518cb1d40cd97525bc4066856b0aee05d40b790611b420d94008417d807e28f2099c17d18ca08bc10f813304962baa0bec21f02663214583817d136d092e65b8a648267087c0998910845f271410fc133137a087c11795570f86213495f8b1318ca2bca117c22f007e3194557422f807e23bc55e85af007e14ec9e88a34843f26f42c58133043e04ac1d796d6843f109c2c5803f03d2514c51e41e9807e23c20b6c80d2d0504ce0998b0a82cf306c8518c3c8267162c0f48159137a555c200957d0f86201442692bf043e04cc6328c8502ce05b4599421f82b2109c1d7844883d3033427a810683a70b9c0c5c3a3062105b663291ad062e2a8c51b8b2e82cf31940b3824b14b246b49c98b1482cf172442687c303da2962099c13302da059c9f08aec82cf00fc0b38a4b14fa2b443e48a8882db2efc576416782b22efc5594133807e2abc09584cb0a7616b40ec81331496087c0f641338b92213452587c303d9048642590b118362682074c4110fd9030629d96aa81332ebcb3091350165023e0a1806f03ad022e4d3807782d61a8201fc08b013203040478321007e056403b8a27173a25ba060c08b1a7a2f4c045808f064200fc10b85ad02b22a5c03b896f14da2834bb28c6f144501de1908077011f03042c6808e8183022c04ccbd31a79023e190803f0132023c54b8d3d0336297458e80c1173a26ca060c27513790266190803f152e10bc69e808b028e085c284815908160ef406085390b1a026422681d100ca58ccb2795288133023c04583211a7a00fc10b8a9716f603a44de8099173a247a074c58d0f3a2372060c58d1a7a0ef4205808b007e2a5c2178147052e056c54983e108a9023e190803f152e10bc04582171a7a1c24a978b3f0cb2023c5e980c101d2534417387ef1006084c85a946722560e8461b89a681d334f459f8ad306de44aa060c321007e085c69e808b167e5264523408f9a7a022c2e08c6f077a30741f0881a81170c8401f8159042e16b4045808f018225bc33285092c12173442590b11a7a03a40e98ab081d30c8401f8159042e16b404780c113ca232c49e8a268183023c0458321007e085c2848a971a7a0304074813302421eac18b853b2bda074c1708adc824303a40608321007e2a5c217808f0116085c2d68d3d0b9a0a5c426885702d642e44068121138a27544c08f9b136504860e98a4129a2291a074c0c1011e0c8401f82170b5a142454b812101d2578429d95ed0f6e2caa090c16d15f63f2448940e9864200fc54b8217018216b42e6965710ae241440694d111b903060458321007e085c2848d3d077a030407485390f5604fc62a40e981820c8469e808f026600fc54b842f0116085c14b815b02d6048409f92af134d03061908d3d011e04cc01f8217152e03a40604133a88e271a074c509062e3364af040c1864234f41de803f152e10bc04582172cae0a5c45d816b027e11343c688f6811f0c8401f8159011e022c69e84a912dd023e0458d3d09525fe4190803f042e14240458d3d09521eac0478a970b5a173442b880d018253444d540c1811634f42548978811f00fc0458d3d095216341908217152e10bc0478435062614243d58d3d077a16b407485cc811f14243d5858d052e05ac4d3408b864200fc10b850902b22a5c060960917c6215c40689e529a22834190803f042e14240ac80c12c122f8c42687c30b22022c4f29645023e023c69e840b077a04840998313086a312caf495fb28620e5a099c321007e085c28481590182059a045c321007e085c2848159018258245f18857101a2a5c04594d1141a0c8401f82170a12056406096090b222a5c69e8ab705ed03060478591064200fc10b85ad0a122a5c69e819b085e0304099818b0a7214ec59582752bda0ef47db418b82660c8401f8a97085e023c2c882171a7a2f8c14b884d10ae056c3e1880d2c8a534408f812115e504ce0608321007e2a5c0f282170a120c5c0998c8715e504ce0f28321007e085c28483170f0221343e18a97085e164414b815b0182023c69e8121023e530452f40c1864200fc10b817d064234f40608591007e085c5f1884d0f86591408f808f152e10bc14b815b0242215c40694d115e5)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x465c3c589ef02fe46bc1878a0283cf079c03b810d012e1eac0f68b210a72457c14b83bb0f82438c62a41ed8a762c4a0f3c077012e58220c3c96b0a7625a20aec663041101de03b824b07fe199c613412980e2154c64c810900f6028c0b981cf1eda2e1423e846f0c86127a03bc07716390256029917480ef043404b803f082201dc37c876f177a1fb422e92ef083e057404a81e7030e4efc4c6409593ee061c4cd408b861e0854aeb407781160cdc03b408b811604a406f8095137904a604580df007e0f32045c077066e025c01f89f70b5e07b203bc10d0b1a022c0f485b102524ea42108b33165601dc57444218f264c42094c03f011607a40c3899b0b62076c2c689d522e627144e584cb02510e365588a1e8413085417e8c1282534c4444088110719022e0868097082204a437c876f177a1fb422e841f011605769da81c91ea9022e01f815d03ce061c04541e792de28644f787c9140505764fb8187041104a601f8097021a04a40f385af08420574597810d164e01dc9d48ae488432b2c9da910d1eda022433184c11002226455e8ac100ee308c66b8aad0e2e2a5c1dd95d083cf27dc511815da21a022433184c110021fa40ae41878b62163404d94fa825300fc21884210b6204a44e881e7164d04a6094810d0822022c1dd8433030e465c4c641e78136079a218c097007e27dc50f85ad03db1634511896f1432130448481ec818304ac06040958b6216342e6884d0f86555c04a8b268117271404589ca8843037c1e6cacb012a266a19ac2311f0108264cb899900ee2642086c10d15e506fe5e586d482db0ffc10a8334821b29740b6810d144a24320b6c10d0b1a025c8a088ca821b04340df816d0b62109458e93110412220485a8203016e041c08280651ed905b60df8097007e27cc513931102da22321c6d187262106fe0868337037d0d962d78364866f4ed48868f6d26e659ac5c24209884a4c441e6888b0a7220a4b6241bf837e109c25f964a837f16bc01f81bf16260cdc1c6858d0b9a0a5c10488f0837f025c1fc810d037e050450a8425084210c433383cd0a72309a218d3731665108604b810d142a16bc2c684250282108498883cd111614e42824421828248a405181f707b60f5c9b992b708622ba4555837720c20534ab543cda622199c4408cb3216a0e847f041bf821a025c01f85c1084206fc1e687790d023dbcbd58b32879b1634086966b079a14e488693b51eda019424c8055193106fe04b810d0842163422683cd0a760a5c5958881037d11362c68097021a10849da93ef02620f3429d8431153a053464c43cd879a02dc64c44218b5e0fe42c696090b9a215c210880d276a4434a688f6d143e4adcb678e43140627bc38b83a12ba110c621283f929a252ac14b88028843213485c9311144d101e2c788c6871b0fe44258857101a53448589403074203e419188e886df30d495f4365884e327a19ac3a50669043604b810d140e0d9405b836f183d0dce582957d15f104361b9836503d216c405b8425040604343e7437782e22a021b9c36502fa02dc4c085b1084a080c85a880319410a6e261829a851f224c3e7884d051e17320f3c12b03cd0d9664c8365305e16bc4d58591180a173a1b2cc99012e0d9450a80e512190d9645b84c32f3e25e219bc097119504363e19782812b16c42c885cd1882025207dc5b12ec9025642590b52a6221343e185911922599c04a810d216a03ea17bc3fb178a144437e4297a16a42c4147d5a32a6109d61d184588413200cb4141e9812e28520bec09712dd05e66c28133a2a62dfa04bc17d012e31945894097826605f458985bd02f247bcba780970986163438b85af0b9e42946024097826605f404b8b132e9e07a42c6803f136a16f40bc91ef0e2e16bc9ea841f121e1d4444990b924821cea0f4c13302fa2c4c2de817923de1534266852f03be1cb42d2852303d24aac540805501061a220f4c5bd02f247bc0ef854d099a14bc2d2872d0a4618dc39285f5094e020c9eb417d84ea04cc9e081f707b2510c1eb8141041209d40998b7b03d20a3c0be41e9826609d45bd81e909860a5a104c1770ab2082214bd79f15e507a6099827503ee0f64a2183d702824f045bd9373012e07a417b820902b605dc14b88fb061e0e8c3ff4209ae9a082217bc55902650b8610682b9861e0e8cb694297871a52bc47a428f94a6059c5234275851e130c13a428f852e0a3c04b803f147a453446e429ba1da173a14bc981051f16b44de859119910a0e0b389a684eb025c486421f898e16441fd964881ff3ab483b850f20d5025e04b813315b24f649e98177018a2a04898801100d615640e74097812e04cc1418b12812f025c60d88932172279a04bc21f02660a0c04b80ff051e09d4579428f95a6291c574828f150903feb1f8ad301fe2ba2147c431030e46b45724097884e0a3c04b8a5c851f04ccba189bc84eb4f649e98177077603145408cab1e71087e09982832e864adc216821f04ea0a3c57f813305062ccc5358aa3235a061c597428f86ce2bfc07f8b3284eb04cc141803f158e09d4535421f885a00fc147897d133227344c5821f030e26bc8d689c885074f5c06480c522620a0a10fc21f13150a3ea5189ca850705e42a691e281ff5bc40b7817509ea10448d69197038a03fa13ac42d074630da134c3a506ed) (ReplayFast.packedGroup 6 0x2d24c0542bf8c1a16a40ee871122fe129c005800f2ea506fe3ab8b49097903363ab8b49019a1d8c618416f8192209c93d410d817e254c060c1bf058e05bc2d8840701f603041398591021a1034932939525d2174c2e7884d0f8643ec56797b12aae022459585592f5909ae3328b02837f030407d81bf021b0b1c0b785b1080e03ec0608071021a10ac57982bf157e104c1358203016e040c0448c1915b109ae13587ce857f11341d18ad8821b1704163877902de16c420380fb018201c428182bf021a0b4c567410d821a0dca163c16f080e03ec0608273058e10dc37c847e858f19bc163816f0b62101c06082b30b22037c2e985cf0d222bcc0b78335080d1a4642687c3109642d4381433587f60cd2337c2c701f60304139816f080e10ec23fc5d30e410b1e07d80c102de101c03884e518e62d4423f8089256210ac163866f15b23064a4c8afe858f16442e0956313b61284341853922c90afe21d827300e20ddc15f82c68cdf49e434845038772305c606447f84e61a82163c10305b208d49ad42bf8196031c038855922620ddc0a6846d27ba140c250817f27d65ce494a416f81f61bf40604101aafa2c9a060c0c10b62101c2c880fb02de59ec54b842f057e174cafa85cf016e212c426810115b242d43e1808922565ec410b8abe857f030454b842f01f605bc203807115ce326405b874b163905be0b78af301822a5c2178217080e16441fd847f052e0bb4960416f957e2bcc20380710182043621983af0899030607d810d057e2a5c0608a1501f659ec0b780b716320b1c56c40c181f60afc0388ae719320424052809f0e7a2854038840718ca03243378b1d1616030458942bf81f60afc190810d821a285215fc0fb057e1cba211c401109a481c42b42bf95e60afc2038a970b2203ec50a842300e2326408480c5011202946a2925d07421e2c58942bf8b5a01c407d87670a72285464c81090e86031405283a1057d1d9e20380710b22173442687c324125ec23a5c5b104061f3c3e1940902111d0e03884070b220424044965e8e7b497443d442b88561094569472f821a27da395c4c117551c862d7859122851c0ea98859115a658b484c801b0f691bf60878a1484d743ec58e416f881a10e422a927b02ea05bc0e0826a8d232e1462341bfa72a3264065956900e20424052814d04e61034b3d9303086e06fc34886cf0d9a330c15483f50fb2451c08b89fd039d06fe21b827326964e3488d8641037d19be2ac866e8d930ee460646a18ce6213a344d12507c64cf2332d78d15e9101e4de80fb014e3314084401987fa163c2d88dcf080e5dbc00c42698d0e0c3c134465b85ea062a308c3b9220d17a629d912e8bcb10ec93145c9884a21522dec40511cd08662d982188b1716546f345778a123bb2210c4190841148e21490c88a2f579ca174505897a539a27ac0a517d513a62848b0c8503078441e405d8502017210bc321042d134608d8e34817f066c05f447f884652aa22cc72d0e8511361fd8fb288631d7432d442183ba37c21e6c1e11c5d0cd63b196d884971cbc69541e987be2fb20b6c76b21a10436087815881f7297402ec05d021a05b45bd81e901f616c42c881332cce1f0c426876682db07a407d859100ba15642d8810d16f601c464c8109016e01ec04496612cce44c43e09519039d04a642e8ec881f7043402e8b7b1379025e3318ad480bb29745858097007e162c094868100ba03ec1258b1d0dee21b44408887111642d43f8882902da16c42e78c1f01d63c020b6c10d012e4ea40b68a0284972b3c4fb85b11279017602e824b066a21b4445879b27b626f219ac12916390176094803f00ba0cd4478886d11161e6cbf6433591e65f9c45e417d8e9627b2094c05d021a025c01f841102521dbc0be910d16924b4c619953304720f3419a8def1bc90cd601f879f13ee11844f7833514050f36478910d0ede10449da92d326ea1964044811f1692082647493b111f505f608681290ede017405881331b1d04a658c8129007e1e7c0498abe82532c6407d81e90b6236044de40fb80ba243203bd2df17d2075a02ec10d007e01dc29c80fb275201740388c9917ce0254104405d821a017407d93a900ee14e401f853b00e232640948ac717ce02540be420982fa2b020f3c76903ad03ee07d810d00ee14e401f8071193204240ae83bb012a475c0be899b173a2b3a0bec21519fe3afc1268ec082bb01c43b48c5481f7043402e80970df2022e03889b91931017603b8539021a00fc045805d0b1a03ec1d083bb02ba2b945938acb16760ffc18786f70cce085439e415d811600fc08680770a72017401f810d17ce01c40ae867d007e28ec56784c105fa1b246a482611f1503ee03b8539021a01c40ea808b081e465c01f805d0b821dd49698be72706208202ec071081e077439693b527de4434b3589ff066e04c404e906101f60eec0de845125960fd4404814d0a8e127402e862f2ea103ee9da8131221a4184b35807103aa016424e9751283e4f7cb1d408b811605f40f380fb164d079e4e2808b82fa079c125810d137a022c104878a81170ffc1d083bb01162b62104d5570f8207b685a815b2a6105f604b8a1903da05f412580972726289a0f6c09714320434208817d03b2079c1258097144608242d781ec84130ffc1d083bb140611845ac41ed87fe)) (q (ReplayFast.packedGroup 6 0x1040c381b912c509c61388a1485a70104169428f8b6201041474325880616c4020884b109a42c414b90b90ea61d4461387390e361c6432386f510b109c654b833912190876310885881cf0fdc7ed40e3817202ec0208f17109a163421985b103b60fdc8b7836502da038c07385c310c61e0c5d8827108ce08741ea83250f1105b61fb816c8673010439b4335808200fc91085ad11f605ac1d48bc4862f104c1dc815f0c220c4c36f936913490ba654c84bc85a744dc07d429b80422c4c2d6858d008226cc14d8904858f1f0c52b42c3822a055215bc6ef246e12ea010c0410042035c07d4293808203ec49793d112410a364768900846303ec45342178b5a010494785ce825743ec4d340cdae3a26a204dc041021901e68c2890c808360ac94c8079013603346378041306a05642c68d3d0952085c2d68a9709d21d5c1ba9609098625bc0ec8eef10e621344f280910e8e19cc37787a71406381450c82ef0462132c25c84ad1f79033604d8079008227dc37c8158813701e404d8c6f306a34f425483bd00822a5c27484110eae1464066867308ae0f8c156808909861e62066c58d07a20ba418b84e68137010455f40798eae0b4c70480418b820104282804110d601e404d910d0112033402087570256276499a8b370986158c3cc94b482571d5c04d8b4907fe01e404d910d01121d5c9ba8659019a1044020845b0ac610e413782e9296a0a4ca37943e8137010498282b70b221d5c03c80cd0082026c99a89d881375c743e287f10f8e1f9c048840105f6085404d89e3051a19641e993a52d0e1694377833902562c9a15bc041260a16440668079082201043ab856309865c743e087c3216a1fd4426943f296a3194a6597bd25a60e84b9f85ad0a7600742e5830f085208c415b40cd8082033499b407980f20106c1580410df237aa136c26d26010106c1580cd0eae0b1c02082c318fa5ddc3a392210dde26342038a9c858714640208a3106420b1c16184112f150b0e0208a31019a25cc05882c708220c843ab92ef06b901061638411017e14640668757008231f463c97770e8e48842c486ef066a033491085ad01ae1d5cab892d309860b0cb8e837285871f043e190b5109a50fcb0485ca80830b1c05f8519008210bc01082c31256130c2c68cd92cda1f32217c2c70eae010428c80cd276a30cc22e81c719a9010606680b1058e10443ab832125de1464020842f2c3611841778d928a4734a44e5442f971650fc3e787c3019a164421743d1ae422e2a163d1f5017e390419083d1081e0b1c3ab95712b9e4b4c46d875b2efa3dc21e8c2c70eae55c42c6851907a2236c1778215080253749e442c7817e14643ab97cd1c8250fc05e87cf0fa61f0c3f582c711b64f6c29183d10eb6103c96942c7819a1d5c206922125a60b1c3ad454da56e23ea28cc0cd121912f684588ea889b169cae444459c0e380c2868dfe8857012c0c8421388020c8410991472d1e10aa217c1332f610dd606688ca866f0fdc1d7830508890ade288837483eb475c96f81f4819b1d5c066982b085e0cdc15b8e14866f0adcc1580cd0eae10bc19b80210eae0334c15842f08ba0adc704931715ce56cc19b84bd152e28f48678aac885f4e1410b4337819a2b1a15bc2b7275a60aa15bc33710d61d5c19b844d085e60ac1dd851918ca4c5c208832108b60f8c20f94b5260a14ec2b182310a9a0adcae08007000a01ac0529414856f14ec18784010b2216c40ed8563054e0aa404486752f621f0485a8203056e4d44a0e86af16310ade15b8ed88a9b0c843ab92ef277e276229dc75f15c9146606697bc889b01e419bc44d066e008225ed251047612f42a68a788a073afc1268cfe866f60ac6f586f915ce11346328337011512f694d93a127e608e2226c0cd017e256cc1580cd2efe104419087572b661be457392ef089a2b5a23fc2431ded11369df8a6a86770ffc10a83b30675026e200809b0cc62e92217d33113fd10aeaa69674819b34f43af80cc86e725bc16389a6819b03341b9875708564b4c20880788857033495b8ae4880f14ec6454373819a12f2172c3d92cc90b1e1d282c6819b60ac06686f9017e60ac3ab8373256e1d6a066d82b019a2b9c17243358a12582c4938c8b12ad0b96c1580cd017e0b94b3d8e4085cb1d5cc1582d31c1260ac06682e50eae14243ad845d15ae0e8416342e58eae55c4be640cd8eae60ac16980bf01990b4e6308d3c819b60ac066875705ca56cc4a08927126a0b4c49d42e5866a60ac8d684110a121d5c22e83a125de1c9c56b801d1ca20b949df82c7148d0b962308ec105ca279219ad82b0eae0cd41b9d5b31c810cd63ab8e0911b6142436993bf15ad0b4e10a82e504de16f2163c42f17a10afe41a81c51451082e92e820a83fb17ac91f41c58246049c4d640cd838a21ac0e280cd26621d5c4ff41c58eae03349ba8c6b0a1217040e291ad2eea146433482be838b1d8c61881c503fa03343ab93750cd231ac28485c1057f16fc15f41c58ec630c43b18a0d019a4ed409893ef05623262066c0cd0eae17045808b37224a02fc22e97cd086a39041de875b16f61a247048be702d624e446d82150a760b1c0e28e58858f39d49c181c11a4106fe91c8c98819b1d8c16381bf0eae4dd43348c6b017e03345a485090b8216fc4a582bfa6e612a415f42c78eae) (q (ReplayFast.packedGroup 6 0x35c07ac5772921026e04d80f501c6021c090cbdd008214248a685c681eb021c1b2804101f6106c07180e702da03d42d283750b4a109c07382730836164421d80410b821df49478749223a459c37f94892f7103d6020914d1109038e00c89bc810f026c04340cd803225ba043c04101c6021c06685af01ea16442e6884d0f864fc40908169051a09ac45341698b5e01042c885cd109642c4454894727a2306c9108936824316bc02085910b9a21343e193f110ae203442590b1003208c4090832f24960a4c4a19220824325344a383a3249503d607181210b5e010407a858f0b9a21343e180f88243038c04380f50b1e01042d785cd109642c400c970d134d03d600c89d4819b006402080fb06ca03d45f1884b109a42c43e18c1b02420a3406688fc824301041b280f517c6212c8588c1b109a0484197924b15a50486020836501ea2f8c42590b118362ba207ac3650b5a010400c80f506ca00646b540f58b1e04842e6408781c6021c07a81fb02d10a36073804124421034bc28be283f710042c880e7008207ec2d78c270b9a196442687c327e25ec404488a7222a09ae9e8893483f7164402085af0b9a21343e193f112bd05a60fd80f581ea021e043816904d60ebc925426b8b2216bc02085cd109a1f0c9f8894a810f038c0b4826b00820d945f18857101a021c0b6426b80820d945f18041120a109c211891e82d3038c0b48019027e27541828c2481c701042d780e3051a09ac0fd828d80820d941468be3109642c460d829ba29a23ea146c04101f6035c393827186ca0064694801c8463228461e889e81c716bc02080e3046209ae2c885cd109a1f0c9f8914d114d08c607181fb8032248a071c0e7008203ec07191890082453402080fb01ce16441b28be3109a1f0cbd8808909ca16bc0b6842718ae0c1c48d416d80320a6a071c0e7008203ec8c48169008203ec07185a503f6106c00c80e70b1a05b41ba89d083f7010400c8f17109a1f0c8844169803222ea09fc0191365038e2c6804101c60fdc13840e38b1a01042d785cd109a1f0c07180f9817e00641b292211261038e071801900420ce2071c0e31a7a03d602080e7231203ea071c0190b1a01042d785cd109a1f0c146835d058e26aa00cc0bf0031021e21383368033254c07c8019010e039c02080fb298e0d9409f858d01c6130c213804117561c740b48a0481c703d404380e7008203eca63813f04e6106407189f902d30c14bcb40e383ba038a07ac08706ca039c02080fb298e16340b38a03084e039c139841901be0774020843b01ea3ddc8b38683220a0564a9a8235046e001c8a49813192503d63d680f4827f163409f8087084e130c073804101f6531c1b28bab0e3a280a09fc13f0e5a039c02080fb298e07743fe89f2827f0c842d4804101f610640738375010e039c02080fb298e1eb42c680f5860a2e3a071c13f07721b7c01b8b4e810f039c02080fb298e0d9404380bba56e280a05cc04124aa598a043c04101f6039ca6393a914190176858838c803303e42c6805d0032021c1b280412932159c574405d8032110c0438365051e20cc3fd80412932076c2d6805d01ce0acc2618f1723024294afb884b0c421c6405d80b9216a0a5ca9881690a261e5432480e301e90066043804101ce006434f8365293207ec1b284330082526407382b315d22b4c78b9395064a2ab20fdc6f915a5021e02080fb01ce09cc21d978080330d9414788330ff60104a4c81db0b5a021c22181fb15ca131c00c816d22c64604afb85cf0e361c6434280bb0172212c85a82972a6205a4289879515d203d61b2804101f617049fe8aad0e1203d456e41fb810e037c94780e70876010407d827323024514afb408786ca0104a4c80df01f6035c073808715ca131c8b18bc11dd903d6020846301ea0adc2f4408786ca10cc02085ad01ce4ea426185cf1756212c38b90b52a62056cb2e8aaf01ce010407d84332752130cafa80b704e610ec1b285ad0b9e212c171823503b62eac85a95310a261e54251826b0b520a04bf08007010d0566139843b22b6441411b81fb26ce0aa207cc09b114e03e4073815904624e54478423186ca16b4073804101f6531c0ee88cb120a23c448f949907fa5a8447d89611235056607c80e7008203eca63836511961064a4c88fb087605642d3844d06ee0284bf0823521650566020891106de247a07cc041021a056407380411a7a03ec1b282310e5a077402085c101f60d9407c884b05a6580c47842d380824afc442858d17f6240207cc0e7216203e43fe88f082b3026c1698159114e039c02080fb04631be4a63823085a70dcc16988a686e70dcc19088a7008210742d480e706ea03ea1b9c5c10efa0dcc1b288a286eb19ccc07880681f3010407c42318082163410b884b0462039c21b804104e63f321b9cc6b06424f7c0208911257e212c858823101ce01041398421087603e21b2c04101f6030491040e781ce2a5a138c3af06c905b62d7842702d9039e05f895301ce010407d840d04e2037c91092b70fda2b6219cd2b70e4e007469482c715b909c619c80e7008203ec20680c124421fb42a6415980422452073c37315e601041388159097e039a1b9c33900820304486435d808245344d643398082043466542c780820b1caab42718082043413841b98082258c2618cba830f) (ReplayFast.packedGroup 6 0x113a06bc09b01ca02f42d196e7263216ec399832108322fdc89b9505089e002c0ba820b00a6015406b80f912221d7417980fb83162b7207cc0f905e6243207cc75d2b6a2b6206bc5090e4e1a04b6d85771fd63af4838850f21120724568836b20b902f600c8aa501ca1ccc04d850901ae110c5808779017e0bcc07c8727017a40e207cd3d901f244dc66d93c081f3006417984430e661de45808321147d039607d8aab01360484b73931901f6039419080f9151e0fdcbe98a85154e0e8c3b083108243006455280fb81ca03340718b1d01364ed4098832101f244349b9841d0e5a168c2dd850903ba03ec619936524de01fc2c38c21021b0d4c26c40fba76a04c488693730e5a0bcc2d193190b760c8428481dd2fb60284253858709b21b94635875703162b6207cc5a30b7607749b9910d27de1db49a18c6b22d24dd2071c0cd01364c6428487272dce038a072c8e9013602fc2dd85a301ca247c20e93b52686561499796c081cb02fc04d80e50eae03d62ad8bc681cb039405f809b263223ec0c580e785ea246a072c09b017e5b9c482409b942a039404d890d2a862a5a072caf316f62c2c04d8af316f6243419087330d02036437b91851bc1038e2bb801c81af02ec00c850927521b82068c019154902f600c8ae281372a5c04d80d9121a4614a19409b95e6026c05e80b901b2285c174840f0ee64b4c97f85090e4e424c0de80d715b502f620783210a1244349da93ef0ede5ddc044811f02624dd496982252a6619640cc80bd01c623044f480d113ad038e2848727145629fc0b5871d042a39ea068c2fb0fc902f69da840f0ede4b4c88697772a6604c42848199142a103c3b792d30a121c9c2d49777265e034405e8ad901af05ac38e8dcc81a3103c3b792d3276a44349ba8659023e0224bbb820911a9026e57980cd163a4bfc96c8b7b06421dc4638839d274e2dc406c93df08ba08ec04d81c701a227bc6f78a2e81a3285405e8a2e8137026c48d40cd80322c5a060c019164902fe00c89188177006457740b980322ce204dc8e904d223ea020c3a5268900fea468a8880430f5c10640198082039c00c8021007e34f4209827301820d942d6809b03be10fc98680b904461a3c88282df00a650d406786590ce6163405d80e3017e02245b3962d0dba4f2a05fc27308265fec06840b9817e109c69e8365008203342c883fb01ca02e460d871d1126226c5d587c3101a58b4078844a8173033405f80e5043e0084020803f1a7a039c13980c101ae026c21f80b915c9039605f80cd008234f41b280e51836226c40683a9172103960108d3d008200fc07382730182035c04d843f017223da066c0411a7a0d9406680e524aa306a072c021008200fc69e80e704e6030406b809b087e02e400c89a0819b02fc0108041007e34f407382730182035c04d843f01720d9400c967711720b0445940bf819a02fc2c88021008200fc69e80e704e6030406b809b087e02e41b285ad272a130c1f785ce819b02fc2c88021008200fc69e80e704e6030406b809b087e02e41b29395120623d4216871d0e5502fe0108041007e34f407382730182035c04d843f01720d949ca8019133e26c445a842d0e3a131ca0740bb8082008401f8d3d01ce4e54060827301ae026c21f80b901ea0d9205cc41323ba05dc1dc92a12d6652fa04dc0211a7a0d94020803f01ce104c04d80e5017202ec87d8893156102ee06680b98082008401f8d3d01ce0064072809b0b1e0d94209949902560a3a04dcd3d06ca02fc04d80b9017603960208021007e34f407393950b8251c436440b9804234f41b28041018200fc0739395293202e456983fb01ca0cd205cc96107e61b2204dc0bf01f234f404d859106ca16b405c842701f6323c3d68ae50e3a429207dc0411a7a030404d80b906ca230c16088c88173008469e83650082030407393950172231207cc0411a7a0d94a4c809b15ca02fc07c80411f8103e60108d3d06ca0104a4c80e7272a2b4c04dc0e70082008401f82731a7a4e5420985c101361dec60a8c17169d02fe0208021007e34f406080d706ca039c9ca8019017e03e44b889650136320c2139021030d03e602080211a7a0d94a4c803f01ce030400c858512c2269a05fc0211a7a0d9402080c1007e039c9ca8019017e25c44b288ab0136109c2c681b8817f00640208d3d06ca526405f8ae50b1a13046949162817f008469e83650b5a010401f801901ce10ec18983b901364b74bb489d281371cb4140831680430104086813f0042010407d836501ae026c20680f881370484020809b0f865ff204dc09b004202fa09fc0210441048601088f081f31fb474740bf9572517c478409b804200644cd4021808204340104087a516125a010c08701360484010409b817e026c073804101f61034071836501f243ec4498c1b229a010407d840d0fda23ea07cc041229a247a05fc0bf0082453448640bf827e026c2e0877900320104a2e88ba81370104086809a80430064010853f124d026e04d8d3c804302fc01089248137026c043836501f2010407d80d70e4e104407386f904e2164413984370e5a14e400c82170b0a21341fa87c309a24cd44fd833881f303a404dc041021a021c04d816902ce0fdcb728e43100a1f0c42880f882cf0d94020816700320a6c1414169813630c402080fb06ca)))) (q (q (ReplayFast.packedGroup 6 0x10dc06a814d0196209400b84550056254c1a9818f076e0e1c19a4353976e2d0c0ce8bce81ab078c0ef80d500a601245a18bf3049a2fba19acb47066a00145a243398ee64c0a19bc3dd086e11540f081e32d9a0eec19b814d0196005c5a2802f168e421411f4337877a07840f196cd07d600440298335968e31ec5a0432fae6a0f12192cf111a2206a47144317adce033217fc41307ea58041aa80a505fd0c46019846e8037473c5bc8b671102006c85a8201300e080a181d07b21021ac4361908c85ff0f64a4f42fb83821512179c24d1dd10ba641f91ea85cf3d2c2878f3085c7340c06f8ed92c62091c760956318f6583c070423d8e5a105c8ee843d0b76077c2d085f50be2193c32a87232c8654bc2c3924709b2537c006823c85c3066c0f29576803300647b442df80324732169c01914dd0b1e00c8cbe858b006451642c18032245a15cc01909910ade00c8ab4856b006446c429b80322cd20a0d3c102820ddc2ab809d2e8a234c0e74297886616dc63688930f9e308c10087170ac90a4e2ad81d4851f127c37d849a851b38c478c42838a7a1eea13ac77725fe1dd2138c07b01fa55d2003c007000a13d406e426f824a388c09285970a7a132c2da81db06f212acb44426b8c0a4372134c07b016508ee1eb9128844700644e741d39e1a341472e81d5034a254a0c5c5a3213905a61838ef0821f0334589810f04464c6497c8169167a09a40ec8b3d25f24c64135822f0b664be41fc823b03a6062c1808aa684774be498c8ae504762a12135c5b3084e0fe453d8acb155a0b9c13787610d0e2e9c8d78311112e0da4162426987f2266c4d3898d13a21d840e94169821e088c13492f902d109a698c8845159e263c55642238446285211dcba711261f8c4214223821e088c4de422f8ec22c62111c5c9157d088602a928a843f2554b26801c821f006458b8abf043e297408782210aae167c42f85e10aea1d5c4de8b1d0b3a28544a48805075e48b2110c2210eae508a110c9bd0442088c5954221aafa2c2a087c10f162605a62dd885f01f64c641fb8221138a269c0b489d484434c6458e8ad903b20fdc21383a3061e1c740c58c1b2aaa224c44a8a9d07aa1fdc15a421f843e297455f8221045e2c4a118d35b0211088e1d78222845f2c642d983f7045e2d4c54b422f942a0ebc15980df011a26f2111c5972fe1088600c8b172632043c5898b190ec22c6456c865b152d087e00c8b1726862972095c04102562c4a10bc019147229cc4368a6082574f5c09593d48417168c283416b82d60f2c58140ef9a823fc40778d9c841300644f041fb9aa203ac0798cdc83731b447e341879de23b641298efa82ef43dc6114175a2f217da0b6c0cd0b4601042838b1282cf1d7460d4041808205669dc80cc81f30154bf140e581ea3d9a020c041157d026e2dd977a8083026c02087571692010407280f881f71d7458e40e5819a039404d8f3515e6285407d8ad881cb01043ab80cd0136039407ccb1d0eba2bca07ac0f50eba1d6458140f596761d8458240e58876168c0ee841d26e631ac9ba860d0e22456c06bc27312590106066809b01ca5b9c5bd92ff023e03d407c804101ae3e14501858b1431035e0728b7b0136033407c96e701ea010497f811f0d0204c409e92d901125d9c2d1815903ea297406b8b2715ba244418186610fc9035e10a84030a121c9c37b859510da3ec406b8889198e2b943f382fb0cc241920acc403013610dc139926507422e849a2868315ca23ec18490bc8083289c0208ae881f34ea407240f596f65d9c3b88c71073a4cd496340e5819a026c07280f515e605dc07c815902ce16ec21f820d05722b620b3c509071a280c449818b21720bfc43689e5226e28620acc8fb02ce232a07cc0f902b2289c57481678b7610fc17041599e6a4d0c501816713c903e648f8f35119503d604d80cd01ca4c6421d80f515e62c740ac88cb0b6603e44368a19226e310a07cc42707ee220444690b1101a1d4c34180f913ca0bfc1d7844682b3033404d843b01ea2c7448682b3060a10c207cc1dd08324284050815881eb168c0ee841d26e64d0c3b6892d049631ac1b8937481cb033407280f90e661ddc57980f5030e100c0b640f981ca03340ba81b915d2247c07c8b3a8373026c79a8177030f280c46580f9144505de1fb816d8b6a05b20bac0e5019a026c5828ad31e6a0c3c50683a52b6105b613a8ad882d70c2c17f8a7481cb033404d816b01ca1ccc3bb8681045e2c2a0b5c43b2632168c9b981410aae07dc9e0877707b617742ba84ff1576184c38691012a6903960669319142a2bcc066809b01ca2cec48d816b14ea1e7c17f95aa82d710ec1398bf7046a0b8c1d788032ca9039657980cd02d62bcc072910d0eee565c48f40e595e603342d1809b01ca10941fb809b121a0c2c225880306460a5c0e48ef881cb4ed422787770d0229dc072829f1dad05ae1fb809b087609cc5fb8235121a1094185970b089505a637b859501ad059e17f818a8243006453840fb8746241a07cc30b031503963b084272e61038e00c8a208137033404d93b9157d035ea578738817b0064564409b81ae02f404d93191289035e07c80e301ae026c07280bd26321d74090814101f60bcc68e40f981c6026c07280bd263203e209fd26f041a04ae1eb932e8243168c2dd887725d6) (q (ReplayFast.packedGroup 6 0x1a0c05c80e30032167420481e503d61f0485a822505ba08d40c68b670cb2076a112c0b7183d005e00c8555002d07fe97c8a14802f10dc14d868315064b9405c83bb01c600642cf859d081207949d192f9042e17842ed844d021204140c680170ee6114c2bc85ab23f602dc169871321de089418c83f505960e7c0ad940b0dde1ce444090b503fe088c511429ba5ca038c00c829b0cb215542f0875716de0b4e2aa85e10ee61c3c2ba859f086e4e8c08491fb303619f214dd2e50172038c00c81e5086e4e8c97c85550bc2085c3ab877308a6076c877812105362c620edc5550bc2114c38785b90af615e42ba859f25ca076c9ee8107228e00bc03d8fa90165076e8fd80fd0f2e076c059429b8b3a1024111865f21f9085e0658827042d0a563b980c084eb1684066418d8eae03062aa85e0817b12f469682431771006607180b9031a02f406092e50e66006434081e50776054c0928e2c817b0634972873301721a0407181e50776054c05e8275024638b213ac7330d0238b40928ac0817b02f499a818d01c6079405c83bb25ca054c20483a10bc2048429c8275158204943dd8e1b04b2385a13ac6f70246134470b418d81720eec4a940bd81c606343ab92e5017909b60f180d526f9076e13c95cc817b02f4abe80c0831b02e407181858ee61d5c0f283bb25ca054c221818503b62b044ab81230319076e0f2815312a604940c6ce231c361af45bc418595960e9459340e381c606143b9875725f21ccc05c83a125ca26f428d92d917ce09d433e8089023e076c104818d044727dc4f2924915a908260ed8acb14ea199c9888505110e22243f887e706660f4c14a41db880636e20c6d2e5030a1d5c55f818d016e30b4abf418da5ca02e407181850eae1dcc4de92d90146168c39982750a362f9c0ee8453020e063409c804b042d063655f811f0776254c21d91b702aa137c0898507046e4804000869304da10cc0ed957f1102221c3fc87f1064e0cec52e4185969226f2090c22523ae009c08440e381c62d2411140e3a5ca038c111869f0e66146c5f382d30cfa048456a80bc81c70a6c39992e501c6056c10b82230a362f9c09c80190d02048405e82151da5038e05c873307764b941aa80e3016e088c4a98185031a085c09c80190d02145c2ae8eb0831b0eec4a9851b25ca2f9c1c382dd0d9e041c02581390a2e15745f84185816e08240c6818520c20412104c0b90a364b945f380b70e6610ec10b84df027208dc1bd80190d0239e43768e97243e096c3218eb681c702e422992e501c6085c11187330a362f9c09c80190411085e05c83bb25ca4e2c06584de8413048439986671912220485a955f041239dc6e38e79019630ac33f40e38446146c3ab92e506ba1cccaaf87cf0faa42e444c939b0d061dfc09c9311042d02e621d92c5137a465c208845d0a26038c05c84e58ee62c6a071c51309ca465c1ed9301016e10ec1ec839902b64bcc22e875724ca038c3b98a750a32288a071c45d09ca465c1ed92f308760f641cc815b26021d5c93280b701c6048428cd5232abd144e272919707b64c0405b843b07b20e640ad92f3082211743ab9265163a2854aaf87cf2172437c52e44e589ca1172282cacb042a29d2272d2e50876465c1ec839705aa1034531841109ca14143b98513108213a2289c6830eae465c1ec8411081a10ec282877325f20e640ad851328aa086a289c65f0cc629da274c4e90a263e2c1328faa8a27097c12b90228a0b4b9421d919707b20e5c16a840d14c6141409080bd01260a6a282d197081a4b9421d83d9072e0b5453186cf09cd13a67fa905504b63e5a273c61b24fd1396366867c89bf10ec3ef44d194ca085456044c98c962d5c34e42bf8c5a4f1a0e2c2bf038a264a263c123024e27121eacacb02460f52261c5a326d64d92260c1ad1e1112fe1da890484971d2488e824b0bfd0e3e2a4925f071e4cca25ecc111f890fe61fc875d2a421122174c4df05d112ee1fd8c4f1fb512e605d933f136512b60388108811b1a64046401b8b6e006a255c82f0c8912a61da8b02894746e4251905b0d6a415a251d1b909461aa482a44a38d4646e2233c9551ce5118e7a78d13034a39aa230ce6b1e9e069c78944578a02452c7c7444d8ada48aa225ce9b208d10be734842f1a2110c62799658885f0674714442d9cd6067471543118c1e0c421d6c3b5075a2b4a214d03f209612cc6d64423824a39ca1adc3c706b510860d78e64880f2e64203819d03563992203cd0d034233ca200c48500b24f721ffcb9f2ce6127a1f9c2b124dd0fbe2b7927087d74a549d943d59596049c4e143d1884e237a1e5c4cd09aa05521dbc5b90aa243321d7c5a12da10e963ab957d05362c6c58143a38b3a55ea1bcd02f2b8640a21bac5e126e2176a09ed6e90b76168c7b6813d05625b221b9d0330d7a421a1b8cb95189103de29380f70b0d060e63b80c501925bf4aa2836b06e2060c389869f02124d6c33e8a5d05d6198c77e4371adfa0c5c1b58b13163a26f42d9840922450dbe2dd870e86d74be454b401b8cbe006a1b4c5b7086652f41004365a90a2ca411f435d81c60d5618b822286971314ad743379b8233cc0d48e0e866b0cd449981af035a338219accf51d3a06ac70842c1838e0d2a15ad69f18e20ad433182c082cb058c0b28a0081ab0cdc0f083dd03be) (ReplayFast.packedGroup 6 0x48fc16c41c58336071228bc0711932156c25680cb0a264f748f4802f2bf21b52071c77301c5144e367928b093d141629e8af889eb331c48a44dfa516535c24040f381e603b46d543ad875a24fc4a544d180b24a2a261c4291b5212c46d544bd81061e8a251cef70d523bfa236cdd30986396a0afc15f2b3511aebbc83bf1a09114e2139593100642c41d885b72d32308c5e2815b0e2e1a345894403a2a222c21fcc09118a10f762038952856f0ed41d982b687a7143c79b43a5a67e05b21aec35d070e03342dc844d0bf50dfe361909086f7109c1fc4373889a03321aec4f923fa127c1c381c116aa3f0c0c9954906ab4be40664347832e432c4a94209881a559c2a18605041108ee99d823a8523166c41981250a7a132c148879086771db45e1433396162afc37b8b1c864f1dcca11431d95962cec37b8b2685ff4cfc4b742fb8b6e2182169c551039d0a6eab482fe852b16dc5e2426d83422f12113c273286a3f5a068c2ef01a1021604283f4844b0acc17682392801088e04184ec842f0fa4a8142159c761ad471e413984e6048c3b984372746005c596821502721cc433b8cc2842b10dc00b827302461dcc596840d00ea4e542ad84ad00e2029408394cd029a08ac04a8499063a0aa443482da827310dc00b827302461dcc5969265267e01d49d183c5287a13d48f68151029a2e84a43950112a643741a98db680eb04e413981230ee610dc00b80750aae2cb48f281ff00e258e4c0f8209a83a4d2a03ac13924ca4cfc139840d086e4e8c00b859f0aaa1c3c22685790af60fd403a84ff068e0a2203ac46b08da20ac03a850083ff41a42a341398aaa04e20c2cb4b13e104e609c83db04f206140838109019630ac8f293dd08da02ca0fbc6a31ded06168f2801725f2061421b813907b6115413c8193078a4a143894185886e04e41ed845504f20fa42cf8557089a0614032c06505f506161ed81f704f22a1c08441398272167c0918773086e4e8c00b8185272a155c226850109fe3acc309870d22024e320f4d30f15c9061609c92ff04da048c3b98017086e2cb40c290af044d061621b93a302461dcc0c28a5d0cfa0a120c2d1e5002e4be40c98953086e04e40c294fd01fa155420341db9eca0dcc35286a3203104e609c84372746048c3b9867d002e2cb49e1828514b904e621b80170056061409c80b3018e53f20c2c4370196598416c8c81081e4b140fb938a8247508c0714101898e28f2071c437002e0dc204bc759144d005e21b92e5002e03349d180e3012e1d5cad99125266a117422d838907160dfc1ed83dd07be0b6408085750b7208240bb85e1024615540a94123844e031c08e855512a61c4c26391d91c32091c70b410185b20b6c3ab89532fae04040918be90bbe167c2638e1b1c32090c70b412385b6048c9c0867d0d962292091c75705b60b64beb810112a6101c09186db0bbe123c2cf84c7085e388c2588e1e8247153cbda410182a613b497b4097819a10dc9d192f9002e1c5c0808097144e2ccc61188990faa3eec4af95b30fda1dcc0918b1a812f033404b81fe82ef17bcb5340978202025c34f8437002e048c22a83890e2e07a405b8c9c82471a7c9728017086e03349d1820901c60f6c20697b5046e0e2439185ef24d21914113909b0606128c8408123065a409c35a902c82471d047c4409781c6076c9728017086e03349d181010412025c97c8717024605dc1dd818502a64cd410a4123819a4be400b8717042e220485881231846288a10bc0cd03b6167408080e325f2048c5978a23086659fc4ae9189262229d20edc09701c6033421b93a325f2005c38b89d512de308c44990b910da27140ed812313a1076e066809701c610dc9d189d5002e1c5c97c81db12dd040604b80e3019a10dc9d180170e2e040410b822303b62752111c223019a10dc9d18b1c8447085c08080170e2e5db44498c22842f07fc0664101819a025c071843727464be400b871725ca479434081770776054c08092770ee608560908ed682032cec08089d082ef11748498b1b144605dc59342099d6648ca0f4c2d90fe60b7204bc0cd25b2022497f811f086e4b141d0851b2ece4e8c972809704122cea04bc51b086e03349d197670cfa103c97295cf01c64be400b8717012e088c0edd5532afd038e066843727464be400b871725ca038c0ed899b13ee146caa98a4c83b7038c21b92e50eae44944cd40e3819a4be497280e313ed048e14a80cc81c7005c38b81db25ca033421b93a301c60e240918c23112642e464e80b705b20f6c19c8acb21be2b3a0edc01701c60e2421b87170eae116c1ed82db05b21a0c05b85b708664c4c3aa4123a5ca048c3ab93351479048e972812304e628f2091c01701c60e2421b82d9016e1c5c64e40e3819a10dc9d192f9002e4b94932845d21261d5c4f98a3d15961c5c6118891159d02e62ad84ad00e205740834017819a10dc9d1801701c602e459d976713a902e697280b907420eec97c84372746005c07181e5144e2cec567895f24ee1dcc09185b70866048453b85e1042a14e470b94f302a6058c8f28b3281c7005c21b93a325f202e410b869f25ca10dc51380e3266a10343ab90b32ad209cc0c6c1e916c1038e5678121012629da04bcacf0d3e103c28d95cf0cfa025c53b4019a0461a8c8124017a5f2285400b80890536))) (q (ReplayFast.packedGroup 6 0x100a19bc30506120bbc546433585da0c1c54d42f18e4e07a400e42c18096523c43f819083a7075c0cb8952833f074c0cf8336836301448cc4169839e0f72043c42d1a25001e0038071066a0334003805f267e09d406f8953010e47940b482c106aa09cc42782f10eae1cfc1a1844d00da1404033811f191a116494282c9137a06c45794343853a021a178c0870183030406642c1819a021c2aa80cd2686036c0b4808712a60cd40038275089a108c24988af283a13fc14482c125661c24164970882d303340438771068e4e8c407835a810f001c13a80cd0836021cb7e8771073a277c1a393a326da1e142ba83e107c610d4153819300ce4d6c1a1811c810f033413a841b0e5a11042ed857b0b72021c178827310ce0cd4066934304ea108c4578645283a18ac2f2801d075a05a477642f1810e033422082750bb616e419a80072686108c457848d0c8a18ac00e824b1dfe378c178826f860e2a2a043c0cd2686001c87f9321088209d42ed85b9267e21041379539010d09be066895304ea46942ed85b904dd110619a80cd000e4d0c20d872d088111669ad814d020911060338495092255a42204457a0ae41243588ff28883254c29d842321fe036c880827310ce110422b8f0f24760eb222bc6c31e823c2c9fd91a888833bec77e8ef127f6094c76c44238a4e1564251435b886a0f1219ac0cd26862c6217bd35b1929020e0418104836328542c294050f7e06c2137c0cd267e4d0c13a80df0bb6178422685ab0eae1dc427f826f076a0bdc18382810ac90bde4e88a2308460bdc5974281906e3bca137c4b915fe28341378af8849757f458c41d3866a354c0d081a519cd073637f84ce827712ac250403fb02a16340d081ab19ed001e0038275007e128445780cd268604ec3168644827700fc24c8007800e041a063c63b1d5d001e066871f0ab6001c09d80cb018e033409c835500220a040e983c3039a153c0c941d38276032c06380110502001c1259569019a106c09c827306aa09d43969601271e0b5c0e983cd03260f1c1ad835f12a60d4422b41d382760a0414e80c704e60d5401f80cd2686106c2f685f10cda3e3c154917903a6064c322851e800f092c14e813b019655a4063827306aa033499f827508361cb41f28153000e4e3c00890c32c7a161c253864d1f1e074c15443e58ab60332125c29d0276032cab480cd083604e4139835504ea15d42dc85d5223a1d24084935b05460a04125959905a20f9408e855b2e3630e21f2c55b0325092e20d83e1062a092a14ec555019904ee0668555027505f60be81632d4904ee066827508361cb409d817b07ca110422c874d0e92196433685d50026129c0848587053a5664375850709b1116613a803f02760f9422080dd00aa126c4578b8710f603349a1817b17264cfc9d1845902ae1c4437186e7073e13aa22cc49b267e156c2a7895302a249cc00e94df03d23bb456b82f529b50f961f28441813e04221f2c13b02f62e4c066934310f603745c3805508b20f941a384350ab61dc44a980db078a158c58c43e58882116401f849b019a119c2ad8701019a4d0c06d8275115e18f41f28539267e1cb44a981510c8a489c2a785f107361364253845f0b0e17542b195ff1c4d119e0668275007e126c457934327be191222cc275007e126c45783e507c2033499f934308360e743a687490baa11040848459054613cc2ad963d06c6119a279d2250735119e2ad83c882f7003c00680dc8277033413a841b0e5a077cb7e85bb018a032408485df26b602947a3813b02f60f8410384670e9a0a8c22c811506c613ae0e6855b078507360e689532dca3702233c27508361cb439f82a90c2a074c2c3917f022a1c441a881cd12a6115e1d68dc083a715f4253811d06b24aa20bdc1df019a566408b930a82770f8c84a90e6807f00fc0bd84f303a500fe01f83470276041a1a3c0cd0ee2117209dc13b03a7042413a841b2d7504ee0668275234a115c00384572a5e00fc09d870908361cb408486590026027c285829d068e5904b65960111c60eb40e94457819a00fc09d8275234a106c8a380c312a647940cb82c910de074a061c0a5018504ee0f38108807f00fc08440c3a2922e4a01fc2750186106cb5d80a502f603341ce8107089a115c01f814d050204d409d83c2807f041c061841b02f6029413a80cd089a115cb65874d0a0e0a74b5d809f234a1964009839d267e037402a803f028e0e160878af2807f03349a180db023e0e8499f895310565664220838508c600fcb52846702f905ee13a841b0e9a19640098749019a1754084809f2d7613ac22c40c384ea106c06184f32d760422061c27508360424b5d80c30e12163c2c881cf02f60f022c8c3c90b1f03343b885e08b1b392c70981a519d514162828afe884727445978b271446108c581458582c6023457f456f87aa0c1c0e24565964e2be450c808d1389146e2b2851b1fe1159636186ab2099158e2b18565017a1ab436285679f1a352c1238fbe8acb117c1ac8d3f0d5a1b146a58e3f03523fda2b1cd3308be31fa2aeca0b02c62bf20cfc19f034e068c67645598d8660722a6d4971b05151e25a903c8a8b3bf429fcf410d863d5a29dc53d0a7507de77e81f71dfd14f635a86b71ded14ee79084b11e7d149e77d88bf1e7d147e28f849a8a371aa47fb451989f2) (q (ReplayFast.packedGroup 6 0x1dda073c337120a039c474456d9e861a940fb456587aa0c7472a415d8ab65c1424c41419902155c0a093c1078205722b1c3c92b5115662d188f88a8f594c85a8803221d14ee1fb8c06898338842608f2e8a4f16e488d85fb17c1147ea2094ee810b02142c344c3a5725cf405944298852151c26144ff958604944ce44bd89623cca136c42707f609b2079c0fd01e511de2b5856d234e14b2226cd2328090dfe35e837e836f09cc21d87fd036d0ea61d485c487c33be42868ef482eb4d9c0ba435b8c461ac415c43398bea3dd4986432b849e3b6a07fc0ff1d5614442868ea685df0cac72741ff875a341209ac30515e503b688d96308157036406d8dd1152d01de03b9823019a01dc06780df21261dcc1de805d04f20364177934301564bd40ff40ab8d020ccc80e4077819a02ac84980770b3e4ecc22640d1a316055a03bc0cd086e4e8c87986810156499484983e500ee11dc78a82571da502ae25c80cd086e43cc1f2805d015610341399277041211342dc857f01a203b40e785fb2c6103b62068273086e15fc0de95dd0a6253f49c391c501aa0d6a068c0ab081a09cc066843721e649dc226857f00ba12e41f280df01a206f427f813481a309cc0e792892a02451c06882a68157033405591e5019a0c9c22640ab815601740668437274643cc34084bd07ca033c06f8d15203a03b4a2c919d1b1502ae02e84b9019a10dc9d190f301be06f427f81350d02345480e80ed0156362a09ac1bd00ba033421b93a321e60f9409a8145067211342dc868d220647148e38c0f07c2407227fc0cd086e0f9425e833923ca1136393844d00390ce621b877306724bd41ed8b130e4e0fac10f44bd819a4e8c879833288ef0c2418e444d861207a2020c04116250f66ab7840d07c63f1a1e9c929075d0bbe06f80b101b20382068c02f2345033e1e980d1064e033c1ec80d0819f033c632830505de2a3a21fc55122250f862cf84cd266612f42c343d3819e608a0ffc2ef15ad034606880cf819a10fc9ea931907a610fc879809b00125bdc06793d5263212e41f080df0ab65b340ff844b81624c520ffc273081a08240ff8b2d09365fa4a6643e1819a0c9c066843f27aa0f6698c83d38e4e00741828eec868300bc24d42b988ee20b415c432d9aaa0cb4821851520a10cb6287844a861f1f3c85a8d5910061d92140cd051e1a069472e42798b4601049968b1283970cb455f41c1973e4bc494d849a80d730e497891da80bb0704066805d077655141de832700d6072c5658b2f14462b940f493528397033413c81cb0bc109e6035807100ba0ef40e380cd03820eec0e583a10eae1dc4589973f04f24adc5564279a5fe551413c896f1196280c51383090e3a0c3caaa901f1d3228642878065201909e697f9345134e2ba4abe821f00ca2b72035c0cd00ba0c9c034806f077a07041dd81cb0a660e3c8818f870a4d0196243924480bb01ac02e83e100ca03340e081cb038e0e84038853b28461d5c3b6844d023a5b341e9828104f24a2428f83b907b215c450c84e329ee0d041a6801d071e0fd477684f50a46107cb7d43d9838e072c1f0806b00e2033402e94230eda0f4c22692890a3e0ee434f81c10a0e2c4c393801d043e331c776848d060a28ca1e9c1cb019a017422694230eda01bc03583e10382071c24383d91626087c0bb87270bc60ee4566896707a50a0603883e100d627ac0e381cb019a017422694230eda1d5c03283a105020ee427f870f0bb65f44340858909c6282450d842718b913fe2b584ff0a3f1a042718a1085030a042dc851e850327ac387828080d7017403280cd0382072c0e385bb263201ac1069585087e5ca4a11870f0ada1d5c28f91e107b253dc2718aeb153a26f48fb89108a3f2c4c3938ad7003a331c28dceed23ee148a271c95109c50a061408a1080bb03340e593ab00e2146c1f08065019a07040e581c71626147c10f84870bc21d5c226801d07420dd42b585bb09fe496402e83b927be25bc50c85f913ed01765898cc71dda595402e88028a3f147c393453b83c60784b6645278456229228fc3b924b601bc0bb822b114a146e06681c1039612342268be10a332c4c10f817724490f4ebe88f5107a639b2279c21f16250f8603289bd039603341f085e086970fec185834a87c32bcc2128071121a0e843ab96fa87b316e4243844d0a5d0476b028f8307810196066816d038e168c22783d910ee072c04e844d00c901ae2dd820d07c249bc03582b1089a047211dc3e307ae08ea173c2e71ccd13ae8038fd104863e8a267cca925f65a6a22bc51b08ad030e06195be87d71f5c28c438f8aa20faa11ec23d01990ad632c82b4838b071441a42c98b720e3a09ec19b059104c6098813c86371d8418d41cd8b4a0732135c6cb04d512e606f816c8957219406644a3a00a0332233c2752821117e9a080cc88b3571c0664183830603321d7c3af01990dae1b580cc88831b1c066442d967a033220dc2752c85000e0ec8002880716744a443f9ae6e126a136c5b70b3a3dcc13696d6858b0be417682c482a32e4c0bd815087bb3fc47fa86b51fe5087e10f8bfc86b709cc206843707e90c0eb1485868437492410d4019860642041ad8018873b178c283435ba1021aa435a902a868f18ec02d85b9090107ee0fd8ef081e75b2c0cb40ef81de03cc669434387f2) (ReplayFast.packedGroup 6 0x1ce09e881880b703342d18419089e0334050805b083209cc039843b0fb215a2039c0cd267e05b402d8419296201cc139823f019a17ac20c85a303f251eca6680c68143033499f816d031a0f24ac880a100b646fc03983ed07ce5acc1cc96e517f1016e066933f02da03dcbdf818d00e608d4b7283bf00b60284ac8855505b1028606684190b46113c0668073267e05b4050800500b6015cbdf83cb0a922f82050c0cd0ad20334039818d267e05b4006954909aa044c08880ef047e10ec72983890a9e0282077c0cd0b7218e431d85368143033499f816d0526254a039c0cd267e05b44a980cd267e05b4050818d078603bc0e68073033e52547378c3880e70334039875701de028499f816d2b22168c2ec819280e7033499f816d014206341e180ef039a56440398cf1035e44e40c992f52f7d01ce066933f02da02840c683c3039a1064139807303725252039c18d00e61dda0d7ceb51d4606bc0d38cfc861b4d3c06641fb8a9e0332077c0cd0832168c22780cd267e05b4050818d07865b940e680732b22153c2aa8b132f7e0c34077919d03f50c3634081932ac2227474f41cd819a4cfc0b684190b4607342aa91f3089d082e7868e5d0a1e3c220e6c0cd08320734050818d267e05b4ac883bf2962013c10542c9809e4a2a105d6e505b1073610580cc81ef033420c934e80e7028407b80cd2b220734066923d267e05b48f380730a9e013c2b08be0839b033499f816d031a0f0cb7289532686564458981930e4e0b243938193039a3a847fd8465061605920e6c1931dda07a40c2830b1d1103de050818d039a03dc066933f02da0f0c20c85a30aaa59ac24d81f92ac630e207bc0cd039a4cfc0b680a1031a0f0cb72959101ee0b6658981930e4e0cb207bc0cd26864cfc0b685a301ee22bca498f8724be152a07bc0cd0b721cb499f816d0b46077424e966b24be5a2c07b800b227d0736066933f02da02840c683c3039a12148a3825c839b033499f84192b22168c0e6862d0c6607e4a9d82dc8593331c1d58ea0839b0334164933f02da02840c683c32dca254c39695910b460b642dc847d039a5f6c1e6830c839b03342dc872d0b46077438284cd039a4fac2c385f7094a44ca16cc0cd267e05b40c982808593033499f816d0aaa153c240800d0619028606684190b460284227429385220a4a054d0a10199028606680a1015242820a7c273267643ba050c0cd267e05b40c683c9019a10642d181f901420774139843b22b64cfc0b682db05b2430c1cd839507da0c640db814f00aa0b24929418d819a106413992ff086e5d9c93293a308da0634ac590ff21ba4a8c154418d819a5d9c20c827308da49940ee818c88db0334932933f02da0f12235c25b1d25108627c849a882b1aa481a43df88160d8a1d3c7db08f10e9621a90ad0fd90d0632782da866344449484303ace6041a14ac75d07fa0a52162c50b26ba1b6a15fcd25049a3dea15bd0530dad0ad67ae8ff0826f12c425a8db4805300a409b4097812e288a149ccf31d9e0a02148c05f0502068c2104279819a098c06f827909a5098e3b880cc8447183c990420f89aa2f820f9c8dd18a60cc20c5c18b03e6083c3bb817f05260e3c2f3921c841f0eec3bb41f38eea062a0ecc5e10199062e06685530bc105ae0b588dd05fa246a0a5c551019905269d980cc827f109485b8200826f00bc08440858e4e0212098c1311d8235cc6a682612ab2368a098c267049a09646c88d712ab2365a00dc433003504ae86286d117b503e62d981d91f761f3c3e182912d1102fe2ad89528177088415f923e815f04240518107039e03e47b640a78682042204ec2b50cfa3d92042c4f50039012604283028043012406683a50b76168c095813110ee113c051809d24ba0082024c049019901ae617921304710126035818b026e052402481f305620fcc1608106809301ac0c5813728fe105496a8953062e012405380af2b225c1c05080bb24de02dc9d080bf1de2340c0d1846c8177012418b8057017602fe09a84bf1db6093468240bb862e0eb477840af814e0124035818b029251fc20a92d50b46254c18b81dd017604fc057948b1de22fd4681807f035e5502053c06b28fe1632035c953062e01ac09a80a680d701ac4a98317014f0f241ef8ef080d7052c107806b014e02fa05dc8cd236a5bda053c089062e096413180a70152158a053c26304b221f41df8fdd18f63b0a035c20f00be052c18b80a706aa028c8eb80bb10fa01aa05dc3550175083e0a58223014e0d5410780bb858a02ea107c0a723ae028c1aa83170b4621f4107806b877e01aa111c953062e02fc02482230832485c23583b5074d088e05f80490b760c5c4668f350b21052e2ce82b710ee42842cb813f0222168c8868953062e469411192e302960f2409e95611e29167615b85970092254c18b813521f10ade18b8953056e165c05f81352d7d165e06685bb0b464b5443b96c907ae03144b696d4841f2e04107926f20ea113a2c8c5a3222e07d44a983c90e1e1a0409e95611f3209646ab43df862e04f209fc5a30b7604fa111d2d507be0f5c2dd85a32d9221dc0ef96d50446214a024c049009617f4a548876809316ec937820d00920f5ca5840bb862e02ea2c6c317078d15fe2bf8a768b0b1454744457f8cbe29d22bac45d01e90cde63b820f1f1e))))) (q (q (q (ReplayFast.packedGroup 6 0x73c0318499020e01443d08609005e00443d8846f02e64974085837709b61c9c91c812f025a3d9403a832103ca043c77644bd88320762137c26f15410fc6266963c86c31ddca9783c886bf2bfc3ae8b3284db272c57f826d143d0a564b7829513a90d661bc913c86af13dc1f292a90d02054cacd872d04ea4dd40ee84bf27de129c05043458106070e0e185870a3a0464160c2c1056210aa012cc8d16ca00940c0c43d03025d7217bcd290aee17140c64083ad72020c9e240c381860bda188c31d07aa393a136c75708ae09b459942eba19657ea174ce870a1e3f4a157c327048a01bc01384710296134c1b9852f02fe097e26983bf06e6125c27e91030a59091601384710296134c1b9852f0a5a05fca4941bb85d623a2013c25f004e0d14027805d03763c2c2588f108377052c26983bf04ea15c40ec85370a12066c1578f3d05d2388c0dd838f04a63b8458594d30d020c4412242af809e09941574345804e097c02e8f0704ca3bca013c25f068a009c7904245829601740e890db0c22179a013c14b06e6134c1228027091a0d5c2964245891a052c269837304be0174296852f20763e741c982451f9d0d160278345091a12f4796435798f6182c0a1832724490d2e8be890c868b3cfc02784b11ead0bbe1f882ee86230d5c27d425f8a6e4ac42438ec704be121c02e8f0884bf124c243825f1e610afe58c834b1379050e0a584d302860dd2150cd071dba091c76241438296050c246848508fa49e40278225141e0044a32911b104600b469982bf050a0a8428142bf9de60abe2588efc8543096412184b11a610a1615f8259048634e213ec079145d08960a581d90d9e190c0a1848d090a18b402785d70bc209f42fb8285037a073c295975706a20892142c1430c5a190c027814b03b21b3c13e85f7091a178424285d703ae0754295975706b208962f18822828714dc027814b09a60dcc0a4852d04ea44840a1849325620a84014802f055e4c54142414389a6052c1b9852d044a440c29b84d302960dcc296814904ea44843158143044a1c94374849900ba0d841af84132599050e0a584d302860dcc29781bb09320a86304839c844b052c0bf83730bb9072658e8b192aa226f20e3d62529dd062e1fd9612830f3004a8b404f829607640a48275039214dc1508311023e052c1b9865909a612840128071038e06ec1c7852f0c6e013c0c583450d36455c5bb8187120a23ec11288e8830f033c0c3418b82960dcc26982a1037614bc1c78637038e052413a854b0cfa49940c5910325ce1c921a2c14b03b21d5c2eb834515e626f450a83a9884a25da1a2c14b094201c40ec8757029209d42eb88bb16f2247a150c14904ea052c0ec81c90bf218342f485e500ba052413a853705423e548f842a18bf2052c0ec85370bd2179402e8b73029201c413a85730bae0d1490282230eae19648f8839105421a7c20c841f003a28cc09a88bb120a247c1d488fa8bf317940a581490a6e088c03886590bae07643ab82750a6e138c4e28b2b2e5e24422f4c14b03b2052413a81c90bca01740a58b7306e601bc293933910e917960a581cf03ae0d74b1885e50c1e052c0ec837309a6121436892250a5917960a581d9029209d425081c98da244445b641bd877207241b981bd09a614bc23e8a0f069e050c0e3838f2ffe175c881839d09422db42f085e3262a0aac142c28511b9178e058807d214d1786256807b020d105e00384172a110336ac280cc8283050406645278a4e033219bc3370199177e88f80cc8ab3156406642d385a603320aec15d019902fe05f80cc80cb01940664327864e03322eecbe10199176e94480cc887f10fc0664347868e033228bc5170199038e07180cc85830b04066445388a603322ecc967019904e609c80cc8baf2dac066433b8676033203ac075019902e605c80cc8247048c06645d5adfa03321c7c38f0199174e9b680cc876f0edc06645cfa42a03321f9c3f301990e761ce80cc8b9b3e8406643ef87de03321b7c36f01990dd61ba80cc8b974cb406644e589ca03322e4d30b0199171e42f80cc852f0a5c06645c3a8460332147c28f0199026e04d80cc8b83277c06645bf930a03322ded591019916ee93b80cc8b73498406645b5a83603322d8cf8f0199141e28380cc8b5f5ca406645ada5ea0332144c289019916a6b7480cc8b4f5b7406645a5adee03322d1d47301991686b4980cc8b3f4bfc066459daa8a03322cbd3a30199164663b80cc8b1b30fc0664569976a03322b1cc71019915869a180cc8ab74b640664557a39203322aad3910199154e98c80cc8aa34cfc066454fa4de03322a5d0930199152693380cc8a6f479406644fd8bc60332276d1a50199135638780cc89a716e406644bf8baa0332252c549019911b62ab80cc88cb167c06644578eda0332227c5bb019910663b980cc87db177c06643cb8bba03321dfc5db01990eae2eb80cc8733168c066438983a201740e742ff819a0bfc4f2437996be001c888432d89160b661108106858701cc1e4845685270de41bf8a9520fd083e06697c7041d07e677e853d1df5073691f84f905b906e6066859f09f906be5ff80cc833f3aa47568e99058e37320c6c71d15d104f6ab087bc81ef033401596cb02220b048f285070b4602d2077ce3304b233ba04ec4f5013902862c384ed0585) (q (ReplayFast.packedGroup 6 0x196430280130cee17dc25e854b0c6a07961f283c4838b103413b8fc70cd64a420dac6291da90356040840d027210dc06a82732a6a06d42a19566836b09cc21b951d0a8636da040c40d010204e413995bf054e47b463d4081881a036481b955b0212020415681a9092a12f20d4c3790c8904be3ac8b1c824f113c1f6410faeb2288a085c6b30d764042072d0230d8a0a4a03ad0130d8241e200ac53907ca0a740fd8015004a01b424a807501ca158c1e4807307ba1adc35e904881cb1a04072810b0d6a1adc80b410ba04e1af483e40e580321a0c4a9805f157e0ecc07281832fa2042c3ab865f16662cac9cd8163024e06d444a410b80321a7c0918293231e46f435c865681cb0f24b6d830707b901d6012849503f60a741f280bf00ea1b6c36a875708ae10643418abf00e62c4c0728b2b15f23024b4c89c500422862072d257160a0fdcbaa4075817e2b2c1d9829d0a720f940fd8025017e00e42b1831d0d02124400a80e5078a01d42a8815307aa042a03ac435063a1a04565828b024e01d489281530217042c18840758a721d5c03a40e5a08212c48274039879201cc01c8b2700420b844e84039964e2c0c5658127144639cc589402587ca00944a9801503f60a740848107007203940a9802b03de21bc1cc8b130aa200840fa810f025e3b040d4821b048e058c73e8e8d10921a8c74a41a98aa20e640fa812f0ac658ec05183c900e64f7c35a915d1fe504be35e812184b23b22087c3e5053a054c01083570b620c7410d81631d2e096473c40e5804a2c641f2801501ca028c1e480730d7a3bc2072c0390212041c03d83e512a600540fd818301ca1af4a678193002e21ea072c107004a00540fd856d04422124420849b228e34ca01cc3e5004a254c00a829d00722c64097859f020e04240878d430ada0394090410f8d7a07dc420810e825f0f240398d0b0d7a350201cc10702120f940128953002a07ec14e8153005607bc43781dd07322c4c2a8802100720d5c2d8831d0436058c67d4039825e1af435c86a3169a353c01c8d4a825f350c5ae86bb0d4a359401c8d6082431adc35e8d5e821f33946a18d470d6a0f52085c4b11c9103be08381530aa24eec11681fd051d00e625f97d7014100961f280250072041c077848f0db61b5420c88490792530a077c01507ca03bc258810b0a9601cc783410b820e04241e484190dae1b6c4249563054103be08381090146106436b86db01cb2124ab18d3281470f240398f0a8073005414e83e50212041c05f803901c6158c20c854b0d021b6c1e295632ce6123c1ec843508b644945ba80a31ac612c46ad40a39a6602f439a84b119d2131c27f403980720f940398d0480730f941e440259a0600941f2829d02a65efcacd8107021207bc83080a308320054072848f079201cc7f684b10071039601283e5053a054cbdf959b020e04240f79061014612fc01581fb0732077436a82212fae0a3c0508ec104c2319a012c015004a339471c84b11c6e120c2478e3b04c20a3c7604025802a009436d848f1de612c477b4039879201cc7f840259a0602fc20c83e503525afa00acefd0242009414e83e5002a054cbdf959b020e00e407785b901ba048c07240ef802a00e4012812102161dda01cc3e5053a5efc0a98025021241840f781072b36028c20c8038814715442d186d70b72037416782d70fb1005605f80250212005407780a302421ddc07240ef814600940fd829d07ca042c087859f020e10bc03d81932f8a02ca051c025014610642cf86db020e0f6413440a3804a0f940774015804a0f9401680a3002a03be1e48324802b07ec06f84190dae1b6c0838221002a03ba051c0a5014600940fd829d07ca0714087812e838b0a740908681004a07ec1f281011caa0c74b6d82f506d604be3dc842e825b001c0594101838a0f5418081008243158c1f28039879201cc788402587ca122c24a8491004a158c1e48073209641147fa9055058e37e407e8428804b0f9414e8495092204bc0f2848b0d0204b4033806d03f600e483c906d1c16010c090869f0d8a00941bf4121a0f2302c06f831d05721b6c30c86250c4e10647b28fdf079205dc64984e880731a04096826504b60004090855102a600e418e86db08320f248259045058e37e201cc69f0d8200e414941e58922125424581fb053a0f9406f9023202640246f982df0d3e1afc1498025897e0eac012412f81fa04bc800901309663692097c681025e3d5c132824f03ca0c7400c86c310923f620f2c6d50db6212420c83c91f9504be84190670966370a012c0df004a04b43408263079201cc8258ff920aa41146fc86c305bd04b6841902d20de423c1638e0c804b254c3778337007200940a98b132c7615440fa97d100023d5c0b1846a807300e4131800707922fa42744039863a14fc80090232026402410a8df300721802085c563053a1a041f2895303f60424688810f1ec60c74be8812d064a3bf408582671ead04b6083810918160eac25f802b236e2c4c7a0816317ca3a4c05086b12fae3aea087c5630d02169c18b81830ac9042e0858d10807b00f41ad410b820e04241f29563078a005cb398285295a3ef203acb2f164e2cec265925704322b2c9728ae4802b344408f801512a63bf4217832523fa018e1268ee6802b3ccc01e8015023e066c1f284ad0bc2) (ReplayFast.packedGroup 6 0x2ae05c83e50832127c24b8b652b7202ac47f949d228e058472240ab88321644055404b832602e402597af001e034c5b295b9175e167c20c91bb02c202b4b8b917d11d1050e003923110821b3c3148185002a117a0a0c75703b104f61f881ae81c3038408ec29d23d103ee059966122a90386017810700f60144b658559016610c490840cf853a0424147819b006e064c18987b900b22e5c2ac91bf001e02cc003829905360e0cb0695fb090103361cc8507035102be248800300e6026e6bf8f0b09663c1a045cb4b2f4d013e111914b23d227d2013ce8b1d220b7c6e4400380060c9c579400381c203ec0278003097226f4027808b0006009c2129460804f022c013804f000612e4213896f144e1d74a30408b809e0c140014027864e013c00184b9004e154c2e187270eae022c037809b003a146c56b408b8116170c3ab85af0b12009c2a98727064e013c00184b907ca075c08f80af03ce169400e85231dda12ec56b40af809e4c54001408b8b861d5c0138553089e0f94066804f0006033c19383a100ba1c9c25c9315003a0224291818d1dda4ca45cd404f804e2c4a001c003011616bc50a8027064e0f9422f81d90eae02e41d0804f015e05641dc8c99016e04744019313071a04f47768c22827b050ca028167134d047685a90b1183e0e32045c3e5000601c464c80b9009e02bc0ac81d906e612b42f08327004e145c09e808b014a5f8c02a8011141e050408e41438e4e063400e41418006013c05783e501720ee40ec80270a2e06fc09ec4ad07ca01c42f085a9158a00a49ee40af864e02e41e0855307ca32640ec80270a2e0f9403885e11726037439e817b28b202bc0ab404f87ca07641f78373095a01c42f08c99064e009c2328141150e013c32186410d9e05d41c28465028e57c2027c071193212b4013963909f2015426f850b1d99000e070891f027a0ff43ae8599009e050c85c873b0cb21ce4377802700821f0c07081f329320f940cd88bb11f6000c0f588e9011210ec13992870556560cab08fa511e20ca410941438eba526421385b307fa224c3e788050ea21d4c60f953129d6112447d8717057a056c7d2965d11d1013e09e80e1064e009c02785531195013e3ae84270b660ff42cc804109ea013c9b18893113642e440687390e764c44223865911ba0bb4465844f09aa558411388e8827b0c9c48240e188ae170a027d8031209009e1f284d30a6e0dcc070802703aa05fc02784a1256203462fd825c809f0f9401380e103ae07540888373027a05242b883ef0a6e0cec02785d709a60c9c0a1868103e20342013c3e506e614dc19d84d300de009c23885dd0a5a05fc1c9817329ee440c12f822504560ccc7808ed304863baa09ec43f18b211c401340e18a6e0f9402e81e5071e03842a981c522061284bf2846e81c30f9419d853700ba0794169931d03b206f41b984d30a5e0e3c38b81490ae21d5c1f7804f0bae03440f89587020e02dc09e80e11e8904f664e97d081c33d8c78084b11e4e12149588f5b04b63b4a068c109027a0384adf80d0827b558409e8f45096a362a0f2c53700ba0f940bf81c509424ac41ae8ecc838b0c9c0dac143078106a6bef923e830f1c9c31887230dd20e520c2c3d30bbd06061cc84190ba5058658c84c5121904de0b28adf02c22872072c1371ec901d603a86bf0d720392085c2ef2d2901d6085807481ab10f40c0820c812f10e40c94087aaba45741de82ea803702042068139020e0414011809f003600dc305956305320354972848d083248944208071092a019c9ff895306e606bcb00819308a20614230401b8102041c0828493013e008c09c80070aa2037c20681b5010e017406a87570832025c24a80670e260aa4a0683e9003603dc0c3955d0512054a0c3c107091a124c97294932e5606161b985dd03dd006e24a83730926176c00d952707bd006e24a849306e6176c02e848d2aba0f1410780010036092c7f382432061006ebe8831d09c637444c4801b153d035624a81d8812f181420c81a8810f10342a5845517b618140d44081810201ec06a80dd00aa036407e80070aa22e1c43d8b93011210340c392e5038a021c32c82a3252212f420c845b064e07ec14e81510e4e3de4377801d0a4634dc0c68b32810f071406a80d901022e4c03d887b170e03f406e8055030e4b94003855102f6022405b840d1986021c25e854b0832116c0f2829d077a107c5ed888f02a2254c1a8842f03f6061400e8097143d061600e8523012e16dc59994a10405025e0c2818d1cda1cd47384087a5ca21043229493010e17bc2f68609094e025c24c41c581aa03640408b9300f621ec5c380fd01ba01540c380070aa205ec2f985eb0be218ac31484a7038a330c0f28087012e05a409d8f8708de051c4a9846303df087cb524097853a12fc1d580bf03f60f94a9c83532935021e0f292e503b203042e185cd091e02fca9c842f012e021c0be86a3096207a475240979bb23d0c04b8caf2d49079620c86d6838b19041bc4187881a31ec0e281871f8e0de425e854b0832116c21a81e4830f0714315840d036a0fa41f187e1073e16ec00a818703de07d40fb96a509e21f74690824305d107de7d7903304863fa20fac1e91a661a8c35e856683df0a14125902a838b07141f187e10b76191400a9218838b0714003840d1f8e))) (q (ReplayFast.packedGroup 6 0x7a432f818c8037002c034800500e2017422e8b1304c61d5c0208003081a49943f6823930461c9c00d4087801601740028071008204cc206926508aa023c11d405980160014038805d08ba2c4c13187570082000c2f5817700b201dc1b2801b026610345ec98128037369c6ce8d9b03d2148c0c6825300350166002800b00ba11740bb826300e2010400184350fda4b945ea840d0d02055c5f4867d02c243fc764810b15960d0c6de400b828e01640058087000a002c27c849e810f451c766405980161282025c5ef2a4900be1848a7480170014001809500160eec07480b900821fb41d2840d2e6e02c433e8161262a04a446e401b881242ea005c0ad0006021c04a81d904c60014198800b07321194bf1813b005200bc01a82ab00b1002e043809503b2000c056804b21e650741df844f0276451c00580ed095a006c01480b316f65f8a076c00301a30584699400b800a000c005800f0bc20664589816101fd012e002843708a2012c0ea40ad810e486204ac62b000a000c0bb8644810f121404380050082057408340878c5a001404382cd03a9021e0028401090a000c2c78087051218b41de800507125774240405988960162002c53701a2000c12283b70296319400281d9017212b4083875707420ef41dd8df7012a295400d8c631a420c7455f809314ca29dc52384e10b1500160b680d10006091405683bd077603b40028c7b14aa0edc632814518c602dc04091a32ac204cc098807719a103b631791fd047e577416940058006034405683bd077609140a58c65000a03b496d95bf028a47f4299414584fa210416e40ed8006034405683bd14aa09141db814b0412494442080ed2ac2242c7f39031049a35b2076c14b24a2000c06883bd07760914632807705c502b60688003048a052c0eb80ed0c5e02b40188c38815b0344076862f000609146b480d101da18bc001824518ca499404080ac81db034400186450c16052c12281d502fe0d9461c40d1855e051406883bd01da451c1dd83b70296134c2e383730d02149c0a4956104a905260a5849f0bae03b463285e1095a041c014847d016604e406e414581a20ef40769147077601dc7608d0304c23bea076c0d10776052c076849c81a3051c0a2814b03aa05fc0eb80b902da04442698157006600c424e852501a105160a581d502fe075c0a284cd09a617ec0dc8c38828f0ef4a8e808e813301e46fa408f877a02e404781810006036c2c880791bbd023e001824a80cb11b403283bd011e432c205814707121194276814901323294b1997ae813301941de846d028e11940a481d907124994b3d8727009501962368147071211940ac8003035201942d780b9095a155c1dc80070131019603281a988ca000c2e592810eed06163fe816a80cb2c4c232846d0006051c0ac8185010a1c9c09a801d0aee34a41fd806503ae073c1d0815b0352163440783cb084e03d42d5851f142906a61fd87572caa06fc4024065828e11b403283e0830b11b40018b3f0aad0606a4e80d881830614001895303522bcc06089bd0b3e06042dc845d081e076422d811f162628541d08539083e5752060c185018206ca0dfc7c3171906f67dd8952836706f40d98b0a837b06a45798409080a2c745738a5c836706a4579854b074206140ec8539037a285400189530366058c2e68b12837b06a45798185087217542b485bf172a2c742328b0b14ba4e4c55f41a98006254c0c2842703522c742168a15037a2c2c2d6880f09462c4c55f89bd0b3659fa0dec1a9163a10b450a8275084e000c4a98185037a26f407c81be837b10b450a82750006254c0c28c6b276a1bbc2e9811f0b261f4458941a98006254c0c283fd0eba06a44de85b9142a06f455f90d508a62c2a0dec3fd0006254c3ae8185035226f42dc8a152a3e2b640de890d2a862a5c1cc81dd0886258488b8547037f174c58941bd8eba06140d489bd0aa23c1417c8a5c83531d74221800312a606140d480c116150616001895308322bcc213875708ae2c740c289bd07462afc0d48b0b037e29741b78a15061e06f20dfc75708ae2c740c295b6837b2f2414b8b1283532bcc21383b529b106163ab8457163a000c4a9841915e60ff40108a152a3e2b640c2855114ba4c441bd85d111020e841918a96830b115c58e841915e60ff400189530eae008450a890d0352061458541a988322bcc0108a1508ae2c74aa18a9707fa000c4a987572a3e2b642db81dd084e1a7c2ca83cf157e258452e9117076a53949ab83d12a1e1bcc378865d043906166408453157d05d60ba81670502066c8e881850a12034a0c2c3731626134c283852f0732121c7a9809a82eb059c140806706e605d426985070a5e173c24685710ae611ec243819b23a23bc47878153013612bc95a832a82eb0a040698b1282e727045be8b2281a739741058511091a121c06941679cba119429b84ed1626058c50a40d3ae020072055d7a129b1027650f89cb15fe10cca6c404b883202e402080ab0096014447f94e9293a10e422a840d0162016498a807717d23b040b082b480b3098c20c809c809702ac58983e50b22012c0eb81110332016420c83e50b2202e40b08079088902b606d80790496337c6fd82511bd902ae05c80410156016405685910332561c1a540ad8156449c05c88ff293a10e422a840d1b19) (q (ReplayFast.packedGroup 6 0x5f4013402f8122022c07e81d9091602fc021829d03f612540338539001604b4076805f04ea049c01780390b2e10d43938193026e07a40cf4039801600e42ac80ba805f01d435f802f0a1654f49c4402f8d8200ba048c08b03b207ec07e84950db6142c000869f0086122c12d80908117010c0ec829d03f601b40338539001604b4076805f12a6052c36080af0ab2022c05c80bd018202ee59389d1028202ea05cc08b03b2002c1e3812d092203b404d408b815e010c0a5800b12a6076424881fb02464b945ca8105274210e400581930116093c7418d79096639fa057c043025a052c36081d9053a002c05c8007015e11741978554815f002c4a9829d03f614e41e480af007102e6096800b03b2124407680b90792026a05cc1d90172002c24a845d02460f140a284350db216ec264414b83b212440a4cef7028f3bcc2598d7c804f037c0138e8c8263037c7608de9271209240988fb4828b002c1e483c5086a116c2cb840d0cf902e602181d909220a7424a8067025a01d436d80150bbe156405c8fff028a367c2588da4828b12cc25a90008173002c0768429028a051c05c84b50422418c3c28b828173002c0a4834f0172391a0a4c25b1f3d051e25984b71706002c1a780b91c9905160058145028e36ec12d82111d921e146df41478962096c6cc834f017235d20a2cdb1042236cc3c2825b1b2905065c4855c8087010c0ec8495092204ee79f8f210966361a021c1d9092a3bec0ec8495025a010c3628f3e808703f40ec84951bb6076424a8f3f01fa076405f813b03f6125406f8141024616440a2804301820ae45888a130c32189c3128163231a3f8c2908e84828b050409181d90916124424a905f028a051c28584b120d9051e27584b1231a0de4836414583b2122c24a81230db21b6c8c7850b09d505060ec80bf02760a740338539001604b4076805f079215640608b0913762e24578413b83b21254005812d01da3c3a099c52b243504c635f82de825b04b40ec4129818204a4588412d9e9204b42488495026203f47af813320060b1c6fe4133892a04b409880fd1ebe12c46f280df058e0b7c060802f06b240ba098c4911b1e12cc795412d89163cea094c30715d9047e00289528237050c135410b8056057c0db934c81ff572c65340ed81820e8407687570ae903b6003895307421d5c22e80730952177c1d78707076a19eca0f8a530c960bf401740e98a7a07e435e8f3e81a70b545c340d18282034422f8a2705fe12f450680d306f5034625e8a0d084e034c001892b29b2286407480d1144d03a625e8a0d000624ac21380d329b228642328b91100a0dcc20140d3897a283400183b51255034622c89f70ac21a2c4f240cd830a039a05ec44f01a902ee59389d119622c0a05cd5ff12b902c62ef80f5017902b6862910481573fbc2c28ffa813b0b041f9409786be027204ac33515ed024e80a902520160b7c6fa409181be3bec67c8dd305be3bd2034c953002a006497281e9026e064c034408f897e254c14e85390e5a1d142c380db2c7a046c1b182c3007102360f78460810f2bf458f80ab1391021601b9147287a31d203bc3d512b901c61c18097078d01be05d849e80d3067c75c4065876214ea02ece5b034a3be2018c3e1003900be0178031082a40a2018c6ad0d7e4092017d011202a1a9c80d400b87ca0014001855707ca01c408384ad0016127c2508b63005e03342f0812c805f0f94256800b16c601c42f08107093e015400880b9000a01941bb83c080170f9403885e106e612b40028003001611942ab9373000e2a1a005c02f07ca01c40058389095a00ac08397052fc500be00280030b69002e05c8005001605fc0da400b87ca12b403881072d96056c0ec8757016e02e41d08003005e002c39f9227245e295413a93b5000e0ee42d783bf0b5600c421396250892109c40190b5216208141c64031800a000c5818eed03b500be0388107095a00bc018841b23d20572018c3e5000a000c2ab402f80e2041c02880b90bc200141e08171002200a40ae401b87ca006c0ea81cf0742017401b834f254a4acc8a392a3006212742f688cf000a05b400184d30b42055c1e6827501ea00ba02ec05d00362c4c0348ecd09f243c4173826119e634242878d0c80d3006c001806909f20342034c0030a3100be0b6802f084e01a4a1489bc80d3232c04688ba80bb134c002800306e9012e0698f0c805f0014579401b80e200140b683e500ba074408f801b0b861d5c02f800300962c0c48289b3061200ba025c04b1236016651183a913a1012e18382bf119622ec40b818a805f131404887a92991006e227800500060f941ba400587ca0012005c0030096557430380650e15001600580710006006c48d8059000a154c3f6840d11ba242c06d81bb005d0016005800500e2006c0424059801601c400d805d24ca2374a8e800300e2246c5f4809311e100be06c809880370014005807100ba0104001802f0036113c8be80d924ca05840bc402f800a002c038805d08ba2c4c13187570082000cac380b104e2103493285910fda1c9c03b97af0fba449c1b68ae915ca55444d3401b801601bc2e38059010e002c002805d08ba2c4c131800300364b3433e806925ca1a046be802f1b5a370c0e58d98805f28ec8b0802e80d3098c001867d000a1c9c03b8da71b4a) (ReplayFast.packedGroup 6 0xd5400481192b76536c24a808e804b041c0058953007e126401281970932127c30480350016015c3dc84fd00a2064408c803f004a5f8c280849f06ba002c01f8035006601ac2c784bd22b25572035c00b07921c24060855680af01ac01fc49f0932182401f802909f900fe083850700a2127c24c8609006a002c3dc8191237e13f4bf1811924e6140201ac49906de00a4bf140338326063c08c81ae804b002c019886f09a6173c09e401f80ea00d401f815b003e125c04381a702ea0684711847325d9007e01a8f3d1e5a00fc022815b00ea00d401281a70a1e05d40d08d0b1c4611d402b8493254a207478e8ec9102611fc301801f08d23b8426e966f1e8900fe0488e63006a0d7404e900f1faa00fc1279072807f027401a800b004a3574036805701260d747ea900f007e124c038807d01fa501c0458a91067a36ba03ed00f00fa041204ec03506ba0764012803f1e5a342c77b8ee100da015c049809d003a143404f810502521144ab2807d848601f4764409f806a0094685806d00ae024c1ae8ee11dee00fc00580fd2aca090c2498ec900e2022c548833d10450276936809386e6141c0d784772926097a048ce631e1600d479e803503b201d401281ad1a16388c02b806d001602441b7854901690246088806d00ce002ca5291bf09a6173c38a80b525ca0c4c3bb80070a69022e9678c750931021e01a8f3c80d70dcc0d74057804e01b40338035097a01d4796800b06e6015c2ac8f3d00d63c2c1e380bd01a2021c2ee8e6302c609b2043cf0b1e7a0dcc1c581af003a1434136406b80da002c1d681ad034e02f47118e63191a14dc05a4057897a002c0514035804a342c01a8087011602fc248849500da07ec3938f0b1cc643a4ab2805700d65e92045c491092a002c1d083ad011654740e0981881170e8424a80152ada14a2043c495010e3bdc1328f3e810f00d47858367092a015e7968e6319f23cfcab280451d92187c92d878521d200747a2847910f247e201ac035004a015c7648529092a4af202bc035004a00fc02b8ef71e7e0994785406b86aa02f40e0405783f6002c24a8c7f00ae4a7ca0683550f7100d6012806b006901f6057956280d712546854035806a07ec005807d004e019c0358193070e4e22035c4bf06aa01ac9c4407d804a342a01ac03703f6009401f800b00e200d4084802700ce01b416084bf07561ecc1148119002a0d240244035801607ec038829d254e0a7c1868034807f078c0f0871316b500d62858015005a416468f807d0165009602f807f00ea022c01a8107021200fc048849b010e04740ef8207004a038482c8c748123017c08380510212002c8fe8091005a49acab18b4520b2114494e409180be34ca01fc03f1cc500d601f8e6300fe0d7402f849f093202446998609001600d427e84ed0a0e064a048c05f07060d743048d33228e00d49528d1718ea02442c08119015e347c0d8810281231764237408b83b201fc01f805f0116042404e805f0212041c7318207012202f40168d328123002c1b883c68117022c03f803f0126027404f809100160f1c1e4805f070602e4699824d18be02ba05cc00b079230ec69980afa0b24d7204fc1fb00be398c083812300162e8a04ec08b00be02740918302813b00fc03f808b23fa3a345ef805f091e002c1e483c7070204841fc90590589024e02f810881233a341268e82811701d403f803f00be126c045800b089e16e408381090052031406a80b32ae20f1a045c05f0212398c043c29d23d200940fd80e10c2e033a03fc00b12a600fc731805f020e0424b659478807f00fc03a81a31e1500fe77b805f04b23b24964803f053a07ec12c8ec900be02fc0ce807e807f0964764815b00be002c24f92a5007e254a03fc00b1c460d3c07740758016254a025c11d093d00e627c83470a61008e060802f0016254c0828089020e009c011800700960de492c822306de155c21180388097008c003800b12a6041c01387770032041c01381050112164401cc9bb144600e43e08b9b09c900e685a8fbb1621008e017800b12a6041c0138757020a0224033802326fa003c03e809d058200e400c804b00ea4c044dd8a5b144610142cd81eb173a1f045988541155101d64e884a90b36043c581404b804e017c005858f13a212a453a840500ea0a0c0258361164d01d62c784a90eae002c043836102cd00e61bc92590902183c33d85f50e4613ca017c105020e008c013800b092a122c25f802f001e027c04e80750832170433e803880eb0a74083802f001e041404f807f03c6009c25f83ab092a01d42c384d90bde17cc2fa808b0cf60054233877681171b542558d3480eb041c013872d008703043bb402f8182041408380230166001c24a80432222142c017813900d346344524043820a041c01180b3000e1c4c245829d092a14e4005895300ce017c00a801908264e3c02184d7023204542a7942d074202ec01cc015001600e2021c105020e008c0598cc3092a001c38981e1004e12fc1d5848b053a002c2c384a70bea17b42f8870b0e460cdc034802f800e041c3bb8027811607640218495025a009c03a86bf0a164bb2013c02f0122022c07e81d9091602fc021849103f61254096800b01ea1174091859101b6009c2858015007301a49728726804f036c06f800104b604c404981c1070e)))) (q (q (ReplayFast.packedGroup 6 0x9600c80750022069401a80371cd212c472f848504ce399a008c00d021201d400a8019080e00ac01b810700f600d4004800b1a2233cc35e863f1a0a009402a80dd0022044c01984d30a6e173c0598153069e42a2019c0550012137c91f912d2e3204da012c00d00ea005400c8cf30c7e341401a80371a221af40848407020e01ec1b981d90012037c24f8d090bba4a94022850f19fe0d6c14384630d9e426c06980db026e29a45dd8fa88033003400a8019007e009200cc00d00ea005400c8039035600cc01b403f801a01d400a801906ba1214b184039801a041c084801506ba5b2c01a8ce3049a386201bc00d0212041c00a8f3d1a1601d40d281ab1cc65b2c711400d806a00540058037020a003400f8f3d091a00fc79f895300923c2c029803924b6605a01cc3730072605a029c01f091a3cfc2438f1d0012002c07b81331c46187400e40498016069c0d68e6301ee388a006c0c1163200d401f8841001900de01b803f1632005405b81d90eae002436a80d10d06542a01bc49300ad00d677b8efd006a3bec0248493006d012600a8ef9020e0424681807500ba06acb658e1a806b005477c800b0c7a00d408381091a0601ec5b1895300ba06ac8618e1a806b3bf477b80351dea121c01bc4b11de500d677e8ef70d6a037c16f8dd301fa12d46be401581be00d401b803f00a600546818efb0922122c7798ef509660b7c6be80fd1ba5005601b8053006a012400a8d0f092212c4790406381822c62029c01f0916342a00ac01500921244245805309623c6a029c4910092014c02bc0fd1045014e16384b11bad012601a80371e8234447ab849109163c8c79984b3058e362407e8ddc807f03a42a2403780be00560848035001200dc014810700f60054b188b8700a60b44165814d0ab2021485380b2806f00d40fd88cf093500d606f84950912123c00f8035006e00fc2588efd1ec200f4799403f803e037c78d8ef3007a3c9201bc033003d00d624a8107021201ec00480d30912007c24a848f006600d40318efc806b007c2588ef3049a3b72019cd110962341a017c3b5005a058c14a402d812e2c82010d3f91969003635886bd1ec10026006827506aa00bc21c800901b612f420c956f09922e5400a4009805e00340168021001200cc0fd83ab00ae117400a80c1028900ce0178355097a092a010c02f006604242c880c5087200841aa80b30b76092a019c02f06aa009c20c824a805b00bc2c880c503061674016802700da106405e818905e100b60b7859d06aa3bfc0168037185e50348ed402d82121644062816f08721674010836f03be00b4958850b031202cc9ee801520b243d2017c00d04ea00bc1d58027021200d405e80a50066030433e4037806e093412c8f7c806f349c1218d3a8067003401783ab004e042401a80bd005a00cc00a803729fe0e1c06080b0806f00bc00a8035001a15c40ef836f06aa09d41d580270212041c0628033040e5b2c05e802d014a00dc8ee802903f6002c4a995fb069a48fc24d95150e1617d415b80f5051900de1ed827f2c0e0ce4a784035801a00bc1d58027020e042401996cb040e032406281fb04ea15c4005802106aa0dbc0ef84c3032a045c01b801508260a6c01f829901b603d46b795fb006900fe36b8653056d00de3f082a48067002c2e4843d078e00ca01ac24115ae3c1415d8f6a8067003401783ab004e172421e8107016e0d5400583ad03fe37541268ef0805f113c06083748033041c0798108801f002c1e3400d89da049c010836f089e077c005800f002a054c041800d006a01ac01f80070b3a060c1c89325232201dc18e8bcd0b0d0036276800f002a1964005802106de054c09387570a0e254c1aa8009001a02f400c841908ae29f41e196e5005e19c42378727003a3c1c70e8f0b0a460bdc0928172805f049c27680150da2115c05e835516ae56ec12088a4803313b42838009017a003c00a8083001600841b78153024e254c1c88019000e098c01983c32dca040470e40198e4e002c1b781530eee060c03b831d03d2395a007c1270042113c0ef8071001e002418a8019021202cc0038413005e00dc3bb84392156169c873944520b248d498d8cc2806f00bc0388009001e008400c81090166104c05e81270016106401b803b078e51dc03e40378042113c0ef8cc30b0e046403e402f80e200240078021003204240598413000e0c54093844f03be15f42c180490872010a00cc071001202f400784ed0a0e008424584950922007c01b8083094e1944394802f0daa006407e81e901c900de010803700fb002405e831506de113c0ef800b0b9216741eb83e7078e161cb1e84d7082e50b201bc4ed001202f41aa929b092a113c0ef81c3006e2292038c0c10a0e015c09387770a0e015c0358071024e1d5c276800b12a600841aa836f000e036c01780c505625f5438985f1047a042491f973d14fa0224257801f085e536c35e8b0313a25aa4b9340718a0e015c093836f089e077c3bb872d0836161c38084d880d7049c01a8007007e1dda02bc00b0b3a4b940b78194807f13b4093850700421b3401780c501921c4c1184035810613b4093850700420dbc22781df006a115c36886cd16ae00bc062923f05621c4c05340358cfa1cb408685868067077c227872d0b0e002c010836f02a613b400a81270a0e) (q (ReplayFast.packedGroup 6 0x2432004c0012a9210aa003c43b090244b41f583e92e310006004800b01be003432c80130022001c00a8001002e003c033806d00323cfc7ac801d1e620d6c02380c1008a3b941bc8e67290a0e1c2738191022e10ec1144019801e009c00c800c801f005c00080150022003c00680df020e04246858d131a1e142cb828cff1a120d6c023804504ae340467991fd1a09005e000800f001a150c00b8d0e8003003431e801d003e000400bc017004d007e084804b0935000600a801d000e009c0368757000202dc0a680210046007c12d8ec7010a0b441278ede803f005400e801f0d86004400780090016037c1ad80c1142601144a98b1104ca3274286836880470004010806d000e053400a825b1da20214168824f1dd1000600a8011001a0414285825b0001008600e863d092e02fc29c8015003e1b0c008800f001202dc0608b111426099407f401d8022007416482d8803b001c00881cd001a03041bc4015800e00440078ef71a06019c00a848709f24a2c77982dd096603f46be4015801e340c013800d002a3bec00cc6d106f22db200ac00f1a06009c0068015002f192c36683790d25005677a861f0c7a005472d80451dee037c21182b8802b003c681806d004e2fd400686590026005425f83ab0689005600480110016064c1b38ef5000e0acc77c80151de20e1c1c58ed90062011c31383a70465005600480110016003c6818c8d1c3606b44a94007802200240058017000e006424a848d12a600547788ef9004a06b46468e1a802b003400b802700321b443029225003a002c4a9849506e6019ca06848d092600540038011001200846468ba30326064426085db020a374418c850b072e0f5c21a9477061a09bc2b7850d1c490086005800d002e009c00c86d112a612343029225092a005400380110119006600b80070022002400580df0032008c2488487003e00845d1802500523c2472e804506b500a600b800700461244243800b001200440108ba3004a003400a842301822c4413282e6804b00440058ef11df23bd472d81a70a1e253a011c017004a008401180fd028d0096008801f09f25592011c00d002e001c033802700220024005802101fa2e8c04d802309f248fc896839b06f210641d640238016002400b802101fa254c0bd8011174600640068015084601b401380df092e0a741d5885302a215341ad8045018257fc7074021800e0034082850b09cd00660068017002a3d6400b8007001a005478982651dfd005600a8026800f003432c8013000e006420c8451002e01b41bc8b6d231a2294b0a833d267100660138016802b1b3406d4007802a005c01380070085005e007800d0012041c0848d0300f6142c5c38016800f001c0068027092a585422b88a506f2463200ac00d03b200640368015000e115c9cb837916da01a200ac0150033003c00681070212340c1ff850b002f52dc68040158012155c0688067002a0efc1b981d907420044006800900161b4436683c90ab2005c00c85f127ee104c011817b01861e141a785d880330dcc008918d24b222942398d170bb1005e00681d90d9a1b442d581d90eae0044004800b12a6008c05b8af3089a00ba00ac1d90eae0e84008800d0012002c2b5839908ca013c4a98375005a1b4424b84f901a23b8c0108504802303040fd84d30b9e14dc00680090016005400b8107002205440b44017801a0de400a86950a6e141c004804f04ea4c940fd837309a6173c2e6800b00da463400c8423002e0e44012872525ca0c74ab684ce804b4a5405a84e3164d00660fd8605091a48940d74017802a00341bc918d0d2a14dc004804f03f6134c2e7800b084622942858105029204ec0a8809504ca138c3c2809a802b07ec006850704ea19f409c84d306e9003e00680090016017c083810900f6005400b80190c0a003c26981fb0a0e173429b85cf02d200ec13a86d1095e054486e812b2209003e060801900be041c00780cb002e0054b828e81004a006402f8107001a003c0658697002e0bcc77f40258016254c00f800901be05f472d835b1cc1003e00c805f001a005c00780c1020e0024084807b01ba0094302864b028619da012c43b0c0a562c16d827b0cf5003e006805f002e0424007850b1871003e006801900be041c00b8009021201ec06e800f0c0a0024005812301c61104040843722160d0433c401980be58c400bc05f0212003400b801903f6047421040198212127c2508b6309f2183c1ce401781820034302941c802b017c084810700f60034004800b01be5b2c00881fb017e04740c98015018e034c1c384f900fe126c94886d1051a03b47788f09007a3c4a00ac05f001a0424008811d03f6041c03d800910f65b2c00a832d0236126a00ac0090016064c21d87b905b644141ed830d01f50046083810900f6002443d96cb03b20044283853703a609d48f4835d09421b4413580ad0cf900461b981d9020e042403d800910f60144b65800b27ba064c8f480170876074c2ec835d0e7e1ddc28991050da201ba006c011002a00d401b800d1a1a3d342588f1f00520424083807b0012002c12c8ecb0c2e0e7400c805110f6064c0c8843b01090066006801502d2004400a8037001a34347a684b11e3e185c005895325460a42008c00d006a005403a8019080e00440d28291004a127c95282591cb1) (ReplayFast.packedGroup 5 0x2c0008011000e4434031830b083a4ed439684b903ba0e64a4082fb152e2b6406b810b169e001455f401195e6002c13c8006801f003c006c011018200040064011826a002a007c5d5000f002c060800712a612e40e440098016030402c40078016030458e8009001e001c18b85bd15e61ddc33e88470afe3d9a003c00101820024007819b02c2300c00387771e91001e060800300020e6406b81dd0b3e156c207843708aa54d401587d907ea0cfc88090ff22d6055402d870d063e028427795330b4252c424c837d000d003e58e800b00c6197c54b93af14ba02a4044855e801303040e4800a800b0fdc229400389a62c4c0058003000a047c0b18010800b0004001800509a6113c00790d919aa000c0028008801f003c7318cf31cb6000422780f101d635dca838dc4801f000c030811e80070044000890d0002003c001801301b6113c06c80152e46000400a8013001e000c227807904962a3c3b0950a80270004269800f0082000c58985790866004c482891b0ec2526400b8803063600644c088b30d924d7c45840198002004c482800f0006246c3b0801710060c1c0c540178002004c0078003123610cc22785ab0031004e0008433001e113c2d58013002a2bcc00b801d1981005e000801515e60c2c00984d316265264219800f0082113c2d589a1002e00764018019a16a08040ad801a802f000426980410af2584c0e383f70d92265200ac00f00062c62009c00f00060072007c0c1001e00442698b13003a526456c400f8022134c589800f003a308c44c87d50379003e0008013001e134c2278717002a0d1c1cd84d1172e0c641cb843b002d005600a815b00220064a2a801d845e2bca00cc001002a056c00c84d3162600442d5857b0af21d3c4868af312a62c6409f830b00ca29743fe8abe80330004009844f01b6005e073824b0131005600084d316261c5c009800f089e005400c80db049601e400b85151c01006694b8072802f000422780db049601e46e540158022003c2698b131cba058c4a940138002003c2698b13089e03648c595bf21b2004c00b82d109f20b541658ba1018200541729297029e01cc0b580aa802f0004009800f09a6113c86c839b01820056000801309a6113c86c80b70022003c5898015002e25740b281e92d523a8200bc76115e5005660f87d511322942009c00109a6003c393844f21b2036400a843b042e004c16d40158002003c2698727089e036406081772b7e15ec11b8235009a507464991da8027000422780d909a61c9c21d82d5030d00462278a14801f03041e483c7000215ec2bc80cd001b058477b4009889e134c004400b8002))) (q (ReplayFast.packedGroup 2 0x2c4a002c2790015000eb8e800a8003003c50a800b000e018c0008af304c61044a409303152d0006002800f0012002c0018005000200444de8cc11006201485a87c32ca653545898b0b099a129462d4011801e2852000c00f142a002c0008005001e26f44a98cc1003607b44014005801612e44a9800f142a) (q (ReplayFast.packedGroup 1 0x1d5c0038005001a047c00485d5142a26f47dd80f90f9e2c2c3e1880f00062afa002c00100c60034002812e800f001c004c063025e0002003c2750a0e) (ReplayFast.packedGroup 0 0x2)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok38107 : (runProg 6 (evenMask 217) (s38107,get4 s38107 0) p38107).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.H3 := by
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
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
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
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z266 := (m.upC 5 0 [1, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z325 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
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
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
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
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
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
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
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
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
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
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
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
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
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
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1088 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1120 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1171 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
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
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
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
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1217 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1220 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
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
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1310 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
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
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1346 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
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
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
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
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1461 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1465 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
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
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1731 := (m.upC 33 0 [37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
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
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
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
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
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
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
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
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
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
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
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
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2440 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2452 := (m.upC 47 0 [43, 39, 63] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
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
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2499 := (m.upC 48 0 [52, 56] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2523 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2524 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2527 := (m.upC 49 0 [48, 53, 57] (by decide))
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
  have Z2586 := (m.upC 50 0 [48, 54, 58] (by decide))
  have Z2587 := (m.upC 50 0 [48, 54, 34] (by decide))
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
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2693 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2751 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2789 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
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
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2907 := (m.upC 56 0 [58, 48, 40] (by decide))
  have Z2908 := (m.upC 56 0 [58, 48, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2963 := (m.upC 57 0 [61, 49, 41] (by decide))
  have Z2964 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2969 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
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
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3169 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3216 := (m.upC 62 0 [63, 58, 54] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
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
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3330 := (m.bitC 1 1 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3332 := (m.bitC 1 2 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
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
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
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
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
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
  have Z4637 := (m.poolC true [38, 59] [16] 0 0 (by decide))
  have Z4638 := (m.poolC true [38, 59] [16] 1 0 (by decide))
  have Z4639 := (m.poolC true [38, 59] [32] 0 0 (by decide))
  have Z4640 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 38] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [7, 26, 38] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 10] [12] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [12] 1 0 (by decide))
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
  have Z6006 := (m.poolC false [3, 51] [12] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 53] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 54] [12] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 58] [12] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 63] [12] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 10] [12] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [12] 1 0 (by decide))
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
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 54] [12] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 58] [60] 0 1 (by decide))
  have Z6106 := (m.poolC false [6, 10] [12] 1 0 (by decide))
  have Z6108 := (m.poolC false [6, 10] [60] 0 1 (by decide))
  have Z6110 := (m.poolC false [6, 15] [12] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6152 := (m.poolC false [6, 53] [60] 0 1 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6164 := (m.poolC false [6, 58] [60] 0 1 (by decide))
  have Z6170 := (m.poolC false [9, 10] [12] 1 0 (by decide))
  have Z6174 := (m.poolC false [9, 15] [12] 1 0 (by decide))
  have Z6176 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6186 := (m.poolC false [9, 23] [12] 1 0 (by decide))
  have Z6188 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [9, 33] [12] 1 0 (by decide))
  have Z6204 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6234 := (m.poolC false [10, 15] [12] 1 0 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6246 := (m.poolC false [10, 23] [12] 1 0 (by decide))
  have Z6248 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6254 := (m.poolC false [10, 33] [12] 1 0 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6262 := (m.poolC false [10, 39] [12] 1 0 (by decide))
  have Z6264 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6276 := (m.poolC false [10, 53] [60] 0 1 (by decide))
  have Z6282 := (m.poolC false [10, 57] [12] 1 0 (by decide))
  have Z6293 := (m.poolC false [15, 17] [12] 0 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [12] 1 0 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6298 := (m.poolC false [15, 18] [12] 1 0 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6302 := (m.poolC false [15, 23] [12] 1 0 (by decide))
  have Z6304 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6306 := (m.poolC false [15, 27] [12] 1 0 (by decide))
  have Z6308 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6310 := (m.poolC false [15, 33] [12] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 39] [12] 1 0 (by decide))
  have Z6320 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6324 := (m.poolC false [15, 43] [60] 0 1 (by decide))
  have Z6326 := (m.poolC false [15, 51] [12] 1 0 (by decide))
  have Z6328 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6330 := (m.poolC false [15, 53] [12] 1 0 (by decide))
  have Z6332 := (m.poolC false [15, 53] [60] 0 1 (by decide))
  have Z6338 := (m.poolC false [15, 57] [12] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 58] [12] 1 0 (by decide))
  have Z6344 := (m.poolC false [15, 58] [60] 0 1 (by decide))
  have Z6346 := (m.poolC false [15, 63] [12] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 58] [12] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [12] 1 0 (by decide))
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
  have Z6422 := (m.poolC false [18, 43] [12] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 58] [12] 1 0 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 63] [12] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [12] 1 0 (by decide))
  have Z6452 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6454 := (m.poolC false [23, 33] [12] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 34] [12] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6462 := (m.poolC false [23, 39] [12] 1 0 (by decide))
  have Z6464 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6470 := (m.poolC false [23, 51] [12] 1 0 (by decide))
  have Z6472 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [23, 53] [60] 0 1 (by decide))
  have Z6478 := (m.poolC false [23, 54] [12] 1 0 (by decide))
  have Z6480 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [23, 57] [60] 0 1 (by decide))
  have Z6486 := (m.poolC false [23, 58] [12] 1 0 (by decide))
  have Z6488 := (m.poolC false [23, 58] [60] 0 1 (by decide))
  have Z6490 := (m.poolC false [23, 63] [12] 1 0 (by decide))
  have Z6494 := (m.poolC false [27, 33] [12] 1 0 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [27, 39] [12] 1 0 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6510 := (m.poolC false [27, 51] [12] 1 0 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [27, 54] [12] 1 0 (by decide))
  have Z6526 := (m.poolC false [27, 58] [12] 1 0 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6544 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 54] [12] 1 0 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6568 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6614 := (m.poolC false [39, 54] [12] 1 0 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6650 := (m.poolC false [43, 63] [12] 1 0 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [51, 58] [12] 1 0 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6705 := (m.poolC false [57, 63] [12] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 27] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 10, 57] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 63] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 57] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 58] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 54, 57] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 57] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 58] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 58] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 58] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 10, 54] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 10, 58] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 15, 57] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 58] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 18, 23] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 18, 54] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [6, 27, 53] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 27, 54] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 39, 58] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 53, 57] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 58] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [9, 57, 58] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [10, 15, 53] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [10, 15, 54] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [10, 15, 57] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 15, 58] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [10, 17, 53] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [10, 17, 57] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [10, 18, 58] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [10, 23, 53] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [10, 23, 54] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [10, 23, 57] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 23, 58] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [10, 27, 57] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 27, 58] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [10, 33, 58] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [10, 34, 58] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 39, 58] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [10, 43, 57] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [10, 43, 58] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [10, 51, 57] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [10, 51, 58] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [10, 53, 54] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [10, 57, 58] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 53] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 57] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 58] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 57] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 58] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 57] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 58] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 33, 57] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 58] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 34, 53] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 34, 57] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 58] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 39, 57] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 39, 58] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 43, 53] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 43, 57] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 43, 58] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 51, 57] [] 0 0 (by decide))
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
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 43, 58] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 54, 58] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 57, 58] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 58] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 34, 58] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 51, 58] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 54, 57] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 54, 58] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 57, 58] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 58] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 34, 58] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 58] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 43, 58] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 54, 57] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 54, 58] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 58, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 34, 58] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [27, 43, 58] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [27, 53, 54] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [27, 57, 58] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 58] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 57, 58] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [39, 43, 58] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [39, 54, 58] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [43, 57, 58] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [43, 58, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  intro h16 h39 h60 h80 h84 h88 h100 h102 h103 h104 h124 h127
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u39 := negOk (f:=f) (i:=39) (fun eq => h39 ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u29 := Z1466
  have u93 := Z1467
  have u36 := (R u100 Z1818 100)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u17 := (R (R (R (R Z4637 u39 39) u60 60) u103 103) u124 124)
  have u81 := (R (R (R (R Z4638 u39 39) u60 60) u103 103) u124 124)
  have u33 := (R (R (R (R Z4639 u39 39) u60 60) u103 103) u124 124)
  have u97 := (R (R (R (R Z4640 u39 39) u60 60) u103 103) u124 124)
  have u20 := (R (R (R (R (R Z5394 u39 39) u60 60) u84 84) u103 103) u124 124)
  have u38 := (R (R (R (R (R Z5793 u39 39) u60 60) u102 102) u103 103) u124 124)
  have u63 := (R (R (R (R (R Z5836 u39 39) u60 60) u103 103) u124 124) u127 127)
  have u61 := (R u63 (R u45 (R u29 Z3121 29) 45) 63)
  have good : Claims4 f s38107 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3613,(R Z7647 u88 88),(R u1 Z4 1)⟩,⟨(R Z747 u16 16),Z5254,(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R u29 Z1506 29),(R (R (R Z6318 u16 16) u80 80) u104 104),(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u49 Z2530 49),Z7141,(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨(R u65 Z232 65),Z3873,(R Z7808 u104 104),(R u65 Z232 65)⟩,⟨Z1095,Z5526,Z1095,Z1095⟩,⟨(R (R Z1817 u97 97) u103 103),Z6510,(R (R Z1817 u97 97) u103 103),(R (R Z1817 u97 97) u103 103)⟩,⟨(R Z2786 u102 102),Z7323,(R Z2786 u102 102),(R Z2786 u102 102)⟩⟩,⟨⟨(R (R Z401 u80 80) u104 104),Z4852,(R (R Z401 u80 80) u104 104),(R (R Z401 u80 80) u104 104)⟩,⟨Z1216,(R (R Z5744 u60 60) u124 124),Z1216,Z1216⟩,⟨Z2185,(R (R Z6780 u16 16) u80 80),Z2185,Z2185⟩,⟨Z2979,(R (R (R Z7431 u16 16) u80 80) u88 88),Z2979,Z2979⟩⟩,⟨⟨Z550,(R (R Z5099 u60 60) u124 124),Z550,Z550⟩,⟨Z1391,Z6060,Z1391,Z1391⟩,⟨(R u109 Z2324 109),(R (R Z6936 u16 16) u80 80),(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z3317,Z7500,Z3317,Z3317⟩⟩⟩,⟨⟨⟨Z61,Z3647,(R Z7672 u88 88),Z61⟩,⟨Z926,(R (R Z5304 u60 60) u124 124),Z926,Z926⟩,⟨(R u29 Z1554 29),Z6366,(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u49 Z2586 49),(R (R Z7193 u16 16) u80 80),(R u49 Z2586 49),(R u49 Z2586 49)⟩⟩,⟨⟨Z281,Z4740,Z281,Z281⟩,⟨Z1139,Z5573,Z1139,Z1139⟩,⟨(R (R u100 Z1870 100) u104 104),Z6560,(R (R u100 Z1870 100) u104 104),(R (R u100 Z1870 100) u104 104)⟩,⟨Z2841,Z7351,Z2841,Z2841⟩⟩,⟨⟨Z466,Z4910,Z466,Z466⟩,⟨Z1307,(R (R Z5840 u60 60) u124 124),Z1307,Z1307⟩,⟨Z2225,Z6799,Z2225,Z2225⟩,⟨Z3045,(R (R Z7447 u16 16) u80 80),Z3045,Z3045⟩⟩,⟨⟨Z569,(R (R Z5130 u39 39) u103 103),Z569,Z569⟩,⟨Z1413,Z6118,Z1413,Z1413⟩,⟨(R u109 Z2358 109),(R (R Z6974 u88 88) u104 104),(R u109 Z2358 109),(R u109 Z2358 109)⟩,⟨Z3352,Z7532,Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3729,Z7694,(R u1 Z100 1)⟩,⟨(R Z988 u81 81),Z5443,(R Z988 u81 81),(R Z988 u81 81)⟩,⟨(R Z1604 u127 127),Z6424,(R Z1604 u127 127),(R Z1604 u127 127)⟩,⟨(R u100 Z2660 100),(R Z7240 u104 104),(R u100 Z2660 100),(R u100 Z2660 100)⟩⟩,⟨⟨(R Z323 u39 39),Z4770,(R Z323 u39 39),(R Z323 u39 39)⟩,⟨Z1167,(R (R Z5635 u60 60) u124 124),Z1167,Z1167⟩,⟨(R u38 Z2044 38),Z6660,(R u38 Z2044 38),(R u38 Z2044 38)⟩,⟨Z2858,(R (R (R Z7399 u16 16) u80 80) u88 88),Z2858,Z2858⟩⟩,⟨⟨Z498,(R (R Z4988 u60 60) u124 124),Z498,Z498⟩,⟨Z1337,Z5966,Z1337,Z1337⟩,⟨Z2255,(R Z6818 u88 88),Z2255,Z2255⟩,⟨Z3197,(R (R (R Z7463 u16 16) u80 80) u104 104),Z3197,Z3197⟩⟩,⟨⟨Z599,Z5172,Z599,Z599⟩,⟨(R (R Z1461 u84 84) u124 124),(R Z6186 u88 88),(R (R Z1461 u84 84) u124 124),(R (R Z1461 u84 84) u124 124)⟩,⟨Z2435,Z7017,Z2435,Z2435⟩,⟨Z3451,(R Z7575 u88 88),Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R u20 Z158 20),Z3799,(R Z7741 u104 104),(R u20 Z158 20)⟩,⟨(R u20 Z1005 20),Z5489,(R u20 Z1005 20),(R u20 Z1005 20)⟩,⟨Z1712,(R (R Z6464 u88 88) u104 104),Z1712,Z1712⟩,⟨Z2749,(R (R Z7298 u16 16) u80 80),Z2749,Z2749⟩⟩,⟨⟨Z354,Z4814,Z354,Z354⟩,⟨(R Z1199 u88 88),(R (R Z5695 u60 60) u124 124),(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨Z2152,Z6748,Z2152,Z2152⟩,⟨(R u49 Z2908 49),(R (R (R Z7415 u16 16) u80 80) u104 104),(R u49 Z2908 49),(R u49 Z2908 49)⟩⟩,⟨⟨Z518,Z5058,Z518,Z518⟩,⟨Z1357,Z6008,Z1357,Z1357⟩,⟨(R u45 Z2299 45),(R Z6859 u104 104),(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨(R u63 Z3273 63),(R (R Z7479 u16 16) u80 80),(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z5217,(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u93 Z1489 93),(R Z6264 u104 104),(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R (R Z2486 u80 80) u104 104),(R (R Z7079 u16 16) u80 80),(R (R Z2486 u80 80) u104 104),(R (R Z2486 u80 80) u104 104)⟩,⟨Z3519,Z7620,Z3519,Z3519⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3617,(R Z7655 u88 88),(R u65 Z21 65)⟩,⟨(R Z771 u80 80),Z5261,(R Z771 u80 80),(R Z771 u80 80)⟩,⟨(R u29 Z1510 29),(R (R Z6328 u16 16) u80 80),(R u29 Z1510 29),(R u29 Z1510 29)⟩,⟨(R u113 Z2551 113),Z7157,(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨Z247,Z3877,Z7830,Z247⟩,⟨Z1111,(R (R Z5534 u39 39) u103 103),Z1111,Z1111⟩,⟨(R u100 Z1852 100),Z6526,(R u100 Z1852 100),(R u100 Z1852 100)⟩,⟨(R u63 Z2802 63),(R Z7332 u88 88),(R u63 Z2802 63),(R u63 Z2802 63)⟩⟩,⟨⟨(R (R (R Z405 u80 80) u88 88) u104 104),(R (R Z4877 u39 39) u103 103),(R (R (R Z405 u80 80) u88 88) u104 104),(R (R (R Z405 u80 80) u88 88) u104 104)⟩,⟨(R u20 Z1220 20),(R (R Z5819 u39 39) u103 103),(R u20 Z1220 20),(R u20 Z1220 20)⟩,⟨Z2189,(R (R Z6784 u16 16) u80 80),Z2189,Z2189⟩,⟨Z2991,(R (R Z7435 u16 16) u80 80),Z2991,Z2991⟩⟩,⟨⟨Z556,Z5108,Z556,Z556⟩,⟨Z1395,Z6068,Z1395,Z1395⟩,⟨Z2329,(R (R Z6941 u16 16) u80 80),Z2329,Z2329⟩,⟨Z3323,(R Z7506 u88 88),Z3323,Z3323⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3675,(R Z7677 u88 88),(R u65 Z65 65)⟩,⟨(R (R Z932 u81 81) u84 84),Z5420,(R (R Z932 u81 81) u84 84),(R (R Z932 u81 81) u84 84)⟩,⟨(R u29 Z1564 29),Z6398,(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u113 Z2602 113),(R (R Z7197 u16 16) u80 80),(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨Z290,Z4749,Z290,Z290⟩,⟨(R Z1143 u88 88),Z5582,(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨(R u38 Z1925 38),Z6580,(R u38 Z1925 38),(R u38 Z1925 38)⟩,⟨Z2846,Z7368,Z2846,Z2846⟩⟩,⟨⟨Z477,(R (R Z4929 u39 39) u103 103),Z477,Z477⟩,⟨Z1317,Z5848,Z1317,Z1317⟩,⟨Z2232,Z6803,Z2232,Z2232⟩,⟨(R Z3049 u124 124),(R (R Z7451 u16 16) u80 80),(R Z3049 u124 124),(R Z3049 u124 124)⟩⟩,⟨⟨Z579,Z5136,Z579,Z579⟩,⟨(R u20 Z1418 20),Z6132,(R u20 Z1418 20),(R u20 Z1418 20)⟩,⟨(R u109 Z2365 109),Z6982,(R u109 Z2365 109),(R u109 Z2365 109)⟩,⟨Z3393,Z7550,Z3393,Z3393⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3756,(R Z7706 u104 104),(R u65 Z115 65)⟩,⟨(R u20 Z993 20),Z5452,(R u20 Z993 20),(R u20 Z993 20)⟩,⟨(R Z1629 u16 16),Z6434,(R Z1629 u16 16),(R Z1629 u16 16)⟩,⟨(R u49 Z2693 49),Z7254,(R u49 Z2693 49),(R u49 Z2693 49)⟩⟩,⟨⟨Z331,Z4780,Z331,Z331⟩,⟨Z1173,(R (R Z5644 u60 60) u124 124),Z1173,Z1173⟩,⟨(R (R Z2055 u36 36) u39 39),Z6676,(R (R Z2055 u36 36) u39 39),(R (R Z2055 u36 36) u39 39)⟩,⟨Z2866,(R (R (R Z7403 u16 16) u80 80) u104 104),Z2866,Z2866⟩⟩,⟨⟨Z502,Z5005,Z502,Z502⟩,⟨Z1344,Z5980,Z1344,Z1344⟩,⟨Z2269,(R Z6824 u88 88),Z2269,Z2269⟩,⟨Z3207,(R (R (R Z7467 u16 16) u80 80) u104 104),Z3207,Z3207⟩⟩,⟨⟨Z607,Z5179,Z607,Z607⟩,⟨(R (R Z1465 u84 84) u124 124),Z6210,(R (R Z1465 u84 84) u124 124),(R (R Z1465 u84 84) u124 124)⟩,⟨Z2456,(R Z7056 u88 88),Z2456,Z2456⟩,⟨Z3456,Z7582,Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u100 Z176 100),Z3824,(R Z7769 u104 104),(R u100 Z176 100)⟩,⟨(R u20 Z1009 20),Z5495,(R u20 Z1009 20),(R u20 Z1009 20)⟩,⟨(R (R Z1736 u33 33) u36 36),(R Z6476 u88 88),(R (R Z1736 u33 33) u36 36),(R (R Z1736 u33 33) u36 36)⟩,⟨Z2762,(R (R Z7302 u16 16) u80 80),Z2762,Z2762⟩⟩,⟨⟨Z360,(R (R Z4823 u60 60) u124 124),Z360,Z360⟩,⟨Z1204,(R (R Z5705 u60 60) u124 124),Z1204,Z1204⟩,⟨Z2159,Z6754,Z2159,Z2159⟩,⟨(R u113 Z2934 113),(R (R Z7419 u16 16) u80 80),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨Z525,Z5066,Z525,Z525⟩,⟨Z1362,Z6022,Z1362,Z1362⟩,⟨(R (R u45 Z2312 45) u61 61),Z6871,(R (R u45 Z2312 45) u61 61),(R (R u45 Z2312 45) u61 61)⟩,⟨Z3280,(R (R Z7484 u16 16) u80 80),Z3280,Z3280⟩⟩,⟨⟨(R Z694 u16 16),Z5223,(R Z694 u16 16),(R Z694 u16 16)⟩,⟨(R u93 Z1493 93),(R (R Z6293 u16 16) u80 80),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u49 (R (R Z2505 u17 17) u33 33) 49),(R Z7083 u88 88),(R u49 (R (R Z2505 u17 17) u33 33) 49),(R u49 (R (R Z2505 u17 17) u33 33) 49)⟩,⟨Z3533,Z7628,Z3533,Z3533⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u81 81) u97 97),Z3632,(R (R Z7661 u88 88) u104 104),(R (R (R u65 Z34 65) u81 81) u97 97)⟩,⟨Z776,(R (R Z5285 u39 39) u103 103),Z776,Z776⟩,⟨(R u93 Z1530 93),(R (R Z6342 u16 16) u80 80),(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨(R u113 Z2555 113),Z7177,(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨(R u38 Z262 38),Z3881,Z7836,(R u38 Z262 38)⟩,⟨Z1118,(R (R Z5559 u39 39) u103 103),Z1118,Z1118⟩,⟨(R u100 Z1859 100),(R Z6538 u104 104),(R u100 Z1859 100),(R u100 Z1859 100)⟩,⟨Z2820,(R Z7337 u88 88),Z2820,Z2820⟩⟩,⟨⟨(R u65 Z434 65),(R (R Z4886 u60 60) u124 124),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R Z1278 u17 17),(R (R Z5824 u39 39) u103 103),(R Z1278 u17 17),(R Z1278 u17 17)⟩,⟨Z2199,(R (R Z6788 u16 16) u80 80),Z2199,Z2199⟩,⟨(R Z2996 u124 124),(R (R Z7439 u16 16) u80 80),(R Z2996 u124 124),(R Z2996 u124 124)⟩⟩,⟨⟨Z560,Z5115,Z560,Z560⟩,⟨Z1403,Z6084,Z1403,Z1403⟩,⟨(R u45 Z2333 45),Z6946,(R u45 Z2333 45),(R u45 Z2333 45)⟩,⟨Z3330,(R Z7511 u88 88),Z3330,Z3330⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3707,(R Z7682 u88 88),(R u65 Z69 65)⟩,⟨(R u20 Z941 20),(R (R Z5428 u60 60) u124 124),(R u20 Z941 20),(R u20 Z941 20)⟩,⟨(R u63 (R u29 Z1568 29) 63),Z6408,(R u63 (R u29 Z1568 29) 63),(R u63 (R u29 Z1568 29) 63)⟩,⟨(R u113 Z2612 113),(R (R Z7201 u16 16) u80 80),(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨(R Z297 u102 102),Z4755,(R Z297 u102 102),(R Z297 u102 102)⟩,⟨(R Z1147 u88 88),Z5601,(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨(R u38 Z1936 38),(R Z6612 u104 104),(R u38 Z1936 38),(R u38 Z1936 38)⟩,⟨Z2850,Z7380,Z2850,Z2850⟩⟩,⟨⟨Z486,(R (R Z4958 u39 39) u103 103),Z486,Z486⟩,⟨Z1327,Z5858,Z1327,Z1327⟩,⟨Z2238,Z6808,Z2238,Z2238⟩,⟨(R u109 (R u93 Z3151 93) 109),(R (R Z7455 u16 16) u80 80),(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨(R Z586 u16 16),Z5144,(R Z586 u16 16),(R Z586 u16 16)⟩,⟨Z1425,Z6156,Z1425,Z1425⟩,⟨(R u45 Z2386 45),Z6996,(R u45 Z2386 45),(R u45 Z2386 45)⟩,⟨Z3413,Z7564,Z3413,Z3413⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3761,Z7716,(R u65 Z125 65)⟩,⟨(R u20 Z997 20),Z5460,(R u20 Z997 20),(R u20 Z997 20)⟩,⟨Z1639,Z6446,Z1639,Z1639⟩,⟨(R u113 Z2719 113),(R Z7271 u104 104),(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨Z343,Z4801,Z343,Z343⟩,⟨Z1191,(R (R Z5655 u39 39) u103 103),Z1191,Z1191⟩,⟨(R u109 Z2116 109),(R Z6719 u88 88),(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨Z2877,(R (R Z7407 u16 16) u80 80),Z2877,Z2877⟩⟩,⟨⟨Z507,(R (R Z5032 u39 39) u103 103),Z507,Z507⟩,⟨Z1348,Z5988,Z1348,Z1348⟩,⟨Z2275,(R Z6831 u104 104),Z2275,Z2275⟩,⟨(R u63 (R Z3234 u61 61) 63),(R (R Z7471 u16 16) u80 80),(R u63 (R Z3234 u61 61) 63),(R u63 (R Z3234 u61 61) 63)⟩⟩,⟨⟨(R Z614 u80 80),(R (R Z5187 u60 60) u124 124),(R Z614 u80 80),(R Z614 u80 80)⟩,⟨(R u29 Z1474 29),Z6238,(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R Z2460 u16 16),(R (R Z7069 u16 16) u80 80),(R Z2460 u16 16),(R Z2460 u16 16)⟩,⟨Z3463,Z7599,Z3463,Z3463⟩⟩⟩,⟨⟨⟨(R u100 Z185 100),Z3848,Z7794,(R u100 Z185 100)⟩,⟨(R Z1065 u17 17),(R (R Z5500 u60 60) u124 124),(R Z1065 u17 17),(R Z1065 u17 17)⟩,⟨Z1765,(R Z6486 u88 88),Z1765,Z1765⟩,⟨Z2773,(R (R Z7306 u16 16) u80 80),Z2773,Z2773⟩⟩,⟨⟨Z369,(R (R Z4835 u60 60) u124 124),Z369,Z369⟩,⟨(R u20 Z1208 20),(R (R Z5728 u39 39) u103 103),(R u20 Z1208 20),(R u20 Z1208 20)⟩,⟨Z2175,Z6763,Z2175,Z2175⟩,⟨Z2952,(R (R (R Z7423 u16 16) u80 80) u88 88),Z2952,Z2952⟩⟩,⟨⟨Z541,Z5071,Z541,Z541⟩,⟨Z1376,Z6038,Z1376,Z1376⟩,⟨(R u109 Z2316 109),Z6887,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z3306,(R Z7489 u88 88),Z3306,Z3306⟩⟩,⟨⟨Z715,Z5236,Z715,Z715⟩,⟨(R u93 Z1497 93),(R (R Z6300 u16 16) u80 80),(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u113 Z2511 113),(R Z7112 u88 88),(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3566,(R (R Z7635 u88 88) u104 104),Z3566,Z3566⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z3641,(R (R Z7665 u88 88) u104 104),(R u1 Z39 1)⟩,⟨Z900,(R (R Z5295 u60 60) u124 124),Z900,Z900⟩,⟨(R u93 Z1534 93),Z6350,(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨Z2575,(R (R Z7189 u16 16) u80 80),Z2575,Z2575⟩⟩,⟨⟨(R u38 Z266 38),Z3885,(R u38 Z266 38),(R u38 Z266 38)⟩,⟨Z1127,(R (R Z5564 u39 39) u103 103),Z1127,Z1127⟩,⟨(R (R u100 Z1866 100) u104 104),Z6548,(R (R u100 Z1866 100) u104 104),(R (R u100 Z1866 100) u104 104)⟩,⟨(R (R Z2837 u103 103) u127 127),(R Z7341 u88 88),(R (R Z2837 u103 103) u127 127),(R (R Z2837 u103 103) u127 127)⟩⟩,⟨⟨(R u65 Z447 65),(R (R Z4895 u60 60) u124 124),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u93 Z1292 93),(R (R (R (R Z5832 u39 39) u60 60) u103 103) u124 124),(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨Z2212,(R (R Z6792 u16 16) u80 80),Z2212,Z2212⟩,⟨(R u63 Z3011 63),(R (R Z7443 u16 16) u80 80),(R u63 Z3011 63),(R u63 Z3011 63)⟩⟩,⟨⟨Z564,Z5121,Z564,Z564⟩,⟨Z1409,Z6096,Z1409,Z1409⟩,⟨(R u45 (R u38 Z2337 38) 45),Z6954,(R u45 (R u38 Z2337 38) 45),(R u45 (R u38 Z2337 38) 45)⟩,⟨Z3335,Z7519,Z3335,Z3335⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3716,(R Z7687 u88 88),(R u1 Z90 1)⟩,⟨(R (R Z983 u81 81) u84 84),Z5438,(R (R Z983 u81 81) u84 84),(R (R Z983 u81 81) u84 84)⟩,⟨(R u93 Z1582 93),Z6416,(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u113 Z2616 113),(R (R Z7230 u88 88) u104 104),(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨Z302,Z4764,Z302,Z302⟩,⟨Z1154,(R (R Z5605 u60 60) u124 124),Z1154,Z1154⟩,⟨(R u38 Z1946 38),(R Z6624 u104 104),(R u38 Z1946 38),(R u38 Z1946 38)⟩,⟨Z2854,Z7386,Z2854,Z2854⟩⟩,⟨⟨Z492,Z4972,Z492,Z492⟩,⟨Z1332,(R (R Z5866 u60 60) u124 124),Z1332,Z1332⟩,⟨Z2242,Z6813,Z2242,Z2242⟩,⟨(R Z3181 u61 61),(R (R Z7459 u16 16) u80 80),(R Z3181 u61 61),(R Z3181 u61 61)⟩⟩,⟨⟨(R Z591 u16 16),(R (R Z5166 u39 39) u103 103),(R Z591 u16 16),(R Z591 u16 16)⟩,⟨Z1442,(R (R Z6176 u16 16) u80 80),Z1442,Z1442⟩,⟨(R u109 Z2409 109),(R Z7009 u104 104),(R u109 Z2409 109),(R u109 Z2409 109)⟩,⟨Z3427,(R Z7571 u88 88),Z3427,Z3427⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3767,Z7722,(R u65 Z129 65)⟩,⟨(R u20 Z1001 20),(R (R Z5482 u39 39) u103 103),(R u20 Z1001 20),(R u20 Z1001 20)⟩,⟨(R Z1655 u80 80),(R Z6456 u88 88),(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨Z2734,(R (R Z7293 u16 16) u80 80),Z2734,Z2734⟩⟩,⟨⟨(R Z350 u103 103),Z4808,(R Z350 u103 103),(R Z350 u103 103)⟩,⟨(R Z1195 u88 88),(R (R (R (R Z5684 u39 39) u60 60) u103 103) u124 124),(R Z1195 u88 88),(R Z1195 u88 88)⟩,⟨(R Z2133 u97 97),Z6735,(R Z2133 u97 97),(R Z2133 u97 97)⟩,⟨(R (R Z2891 u88 88) u104 104),(R (R (R Z7411 u16 16) u80 80) u88 88),(R (R Z2891 u88 88) u104 104),(R (R Z2891 u88 88) u104 104)⟩⟩,⟨⟨Z511,Z5043,Z511,Z511⟩,⟨Z1353,Z5996,Z1353,Z1353⟩,⟨(R u100 Z2283 100),Z6838,(R u100 Z2283 100),(R u100 Z2283 100)⟩,⟨(R u63 Z3266 63),(R (R Z7475 u16 16) u80 80),(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨(R u45 (R u29 Z628 29) 45),Z5209,(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨(R u93 Z1485 93),(R Z6248 u88 88),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R Z2482 u104 104),(R (R (R Z7074 u16 16) u80 80) u104 104),(R Z2482 u104 104),(R Z2482 u104 104)⟩,⟨Z3496,(R Z7607 u104 104),Z3496,Z3496⟩⟩⟩,⟨⟨⟨(R u1 Z207 1),Z3856,(R Z7803 u104 104),(R u1 Z207 1)⟩,⟨(R u93 Z1082 93),Z5515,(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨(R (R Z1789 u33 33) u36 36),Z6496,(R (R Z1789 u33 33) u36 36),(R (R Z1789 u33 33) u36 36)⟩,⟨Z2782,Z7317,Z2782,Z2782⟩⟩,⟨⟨(R Z378 u16 16),Z4845,(R Z378 u16 16),(R Z378 u16 16)⟩,⟨(R u20 Z1212 20),(R (R Z5735 u60 60) u124 124),(R u20 Z1212 20),(R u20 Z1212 20)⟩,⟨Z2180,Z6772,Z2180,Z2180⟩,⟨(R Z2969 u60 60),(R (R (R Z7427 u16 16) u80 80) u88 88),(R Z2969 u60 60),(R Z2969 u60 60)⟩⟩,⟨⟨Z545,(R (R Z5094 u39 39) u103 103),Z545,Z545⟩,⟨Z1383,Z6052,Z1383,Z1383⟩,⟨(R u109 Z2320 109),Z6919,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨(R (R Z3313 u124 124) u127 127),Z7495,(R (R Z3313 u124 124) u127 127),(R (R Z3313 u124 124) u127 127)⟩⟩,⟨⟨(R Z721 u80 80),Z5245,(R Z721 u80 80),(R Z721 u80 80)⟩,⟨(R u29 Z1502 29),(R (R Z6308 u16 16) u80 80),(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u49 Z2523 49),Z7123,(R u49 Z2523 49),(R u49 Z2523 49)⟩,⟨Z3589,(R Z7640 u88 88),Z3589,Z3589⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R u1 Z18 1) u17 17) u33 33),Z3614,(R Z7651 u88 88),(R (R (R u1 Z18 1) u17 17) u33 33)⟩,⟨(R Z748 u16 16),(R (R Z5255 u60 60) u124 124),(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R u29 Z1507 29),(R (R (R Z6320 u16 16) u80 80) u104 104),(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u49 Z2532 49),(R Z7145 u104 104),(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨(R u65 Z233 65),Z3874,(R Z7809 u104 104),(R u65 Z233 65)⟩,⟨Z1101,Z5528,Z1101,Z1101⟩,⟨(R u100 Z1846 100),Z6512,(R u100 Z1846 100),(R u100 Z1846 100)⟩,⟨Z2787,(R Z7324 u104 104),Z2787,Z2787⟩⟩,⟨⟨(R (R Z402 u88 88) u104 104),Z4855,(R (R Z402 u88 88) u104 104),(R (R Z402 u88 88) u104 104)⟩,⟨Z1217,(R (R Z5747 u60 60) u124 124),Z1217,Z1217⟩,⟨Z2186,(R (R (R Z6781 u16 16) u80 80) u88 88),Z2186,Z2186⟩,⟨Z2982,(R (R (R Z7432 u16 16) u80 80) u88 88),Z2982,Z2982⟩⟩,⟨⟨Z551,Z5100,Z551,Z551⟩,⟨Z1392,Z6062,Z1392,Z1392⟩,⟨(R u109 Z2325 109),(R (R Z6937 u16 16) u80 80),(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3319,(R Z7501 u88 88),Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3649,(R Z7673 u88 88),(R u65 Z62 65)⟩,⟨Z927,(R (R Z5307 u60 60) u124 124),Z927,Z927⟩,⟨(R u29 Z1555 29),Z6378,(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u49 Z2587 49),(R (R (R Z7194 u16 16) u80 80) u104 104),(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨Z284,(R (R Z4743 u39 39) u103 103),Z284,Z284⟩,⟨Z1140,(R (R Z5574 u60 60) u124 124),Z1140,Z1140⟩,⟨Z1871,Z6564,Z1871,Z1871⟩,⟨Z2843,Z7352,Z2843,Z2843⟩⟩,⟨⟨Z471,(R (R Z4913 u39 39) u103 103),Z471,Z471⟩,⟨Z1309,Z5841,Z1309,Z1309⟩,⟨Z2229,Z6800,Z2229,Z2229⟩,⟨(R (R Z3046 u124 124) u127 127),(R (R Z7448 u16 16) u80 80),(R (R Z3046 u124 124) u127 127),(R (R Z3046 u124 124) u127 127)⟩⟩,⟨⟨Z573,Z5131,Z573,Z573⟩,⟨Z1414,Z6120,Z1414,Z1414⟩,⟨(R u109 Z2359 109),(R Z6976 u88 88),(R u109 Z2359 109),(R u109 Z2359 109)⟩,⟨Z3359,Z7533,Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3733,Z7698,(R u1 Z101 1)⟩,⟨(R u20 Z990 20),(R (R Z5446 u39 39) u103 103),(R u20 Z990 20),(R u20 Z990 20)⟩,⟨Z1606,Z6426,Z1606,Z1606⟩,⟨(R u100 Z2666 100),Z7241,(R u100 Z2666 100),(R u100 Z2666 100)⟩⟩,⟨⟨(R Z325 u39 39),Z4772,(R Z325 u39 39),(R Z325 u39 39)⟩,⟨Z1169,Z5636,Z1169,Z1169⟩,⟨(R u38 Z2045 38),Z6664,(R u38 Z2045 38),(R u38 Z2045 38)⟩,⟨Z2859,(R (R Z7400 u16 16) u80 80),Z2859,Z2859⟩⟩,⟨⟨Z499,Z4991,Z499,Z499⟩,⟨Z1341,(R (R Z5970 u16 16) u80 80),Z1341,Z1341⟩,⟨(R (R Z2266 u36 36) u60 60),(R (R Z6821 u88 88) u104 104),(R (R Z2266 u36 36) u60 60),(R (R Z2266 u36 36) u60 60)⟩,⟨Z3198,(R (R (R Z7464 u16 16) u80 80) u104 104),Z3198,Z3198⟩⟩,⟨⟨Z600,Z5174,Z600,Z600⟩,⟨(R Z1462 u124 124),(R Z6188 u88 88),(R Z1462 u124 124),(R Z1462 u124 124)⟩,⟨Z2440,Z7028,Z2440,Z2440⟩,⟨Z3452,(R Z7576 u88 88),Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R Z163 u36 36),Z3820,(R Z7745 u104 104),(R Z163 u36 36)⟩,⟨(R u20 Z1006 20),Z5490,(R u20 Z1006 20),(R u20 Z1006 20)⟩,⟨(R u38 Z1729 38),(R Z6468 u88 88),(R u38 Z1729 38),(R u38 Z1729 38)⟩,⟨(R u38 Z2750 38),(R (R (R Z7299 u16 16) u80 80) u104 104),(R u38 Z2750 38),(R u38 Z2750 38)⟩⟩,⟨⟨Z356,Z4815,Z356,Z356⟩,⟨Z1200,(R (R Z5699 u60 60) u124 124),Z1200,Z1200⟩,⟨Z2156,(R (R Z6749 u16 16) u80 80),Z2156,Z2156⟩,⟨(R u113 Z2921 113),(R (R Z7416 u16 16) u80 80),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨Z519,Z5061,Z519,Z519⟩,⟨Z1358,Z6012,Z1358,Z1358⟩,⟨(R u45 Z2302 45),(R Z6860 u104 104),(R u45 Z2302 45),(R u45 Z2302 45)⟩,⟨(R u63 Z3274 63),(R (R Z7480 u16 16) u80 80),(R u63 Z3274 63),(R u63 Z3274 63)⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),Z5218,(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u93 Z1490 93),Z6270,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R (R Z2487 u80 80) u104 104),(R (R Z7080 u16 16) u80 80),(R (R Z2487 u80 80) u104 104),(R (R Z2487 u80 80) u104 104)⟩,⟨Z3528,Z7621,Z3528,Z3528⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3618,(R Z7656 u88 88),(R u65 Z24 65)⟩,⟨(R Z772 u80 80),Z5264,(R Z772 u80 80),(R Z772 u80 80)⟩,⟨(R u93 Z1527 93),(R (R Z6330 u16 16) u80 80),(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u113 Z2552 113),Z7158,(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨Z255,Z3878,Z7832,Z255⟩,⟨Z1114,Z5536,Z1114,Z1114⟩,⟨(R u100 Z1853 100),Z6532,(R u100 Z1853 100),(R u100 Z1853 100)⟩,⟨(R u63 Z2805 63),(R Z7334 u88 88),(R u63 Z2805 63),(R u63 Z2805 63)⟩⟩,⟨⟨Z406,(R (R Z4879 u39 39) u103 103),Z406,Z406⟩,⟨Z1221,(R (R (R (R Z5820 u39 39) u60 60) u103 103) u124 124),Z1221,Z1221⟩,⟨Z2193,(R (R (R Z6785 u16 16) u80 80) u104 104),Z2193,Z2193⟩,⟨(R Z2993 u124 124),(R (R (R Z7436 u16 16) u80 80) u104 104),(R Z2993 u124 124),(R Z2993 u124 124)⟩⟩,⟨⟨Z557,Z5109,Z557,Z557⟩,⟨Z1396,(R Z6070 u104 104),Z1396,Z1396⟩,⟨(R u45 Z2330 45),(R (R Z6943 u16 16) u80 80),(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨Z3325,(R Z7507 u88 88),Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3677,(R Z7678 u88 88),(R u65 Z66 65)⟩,⟨(R (R Z933 u81 81) u84 84),(R (R Z5423 u39 39) u103 103),(R (R Z933 u81 81) u84 84),(R (R Z933 u81 81) u84 84)⟩,⟨(R u29 Z1565 29),(R Z6402 u88 88),(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u113 Z2603 113),(R (R Z7198 u16 16) u80 80),(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨Z294,Z4751,Z294,Z294⟩,⟨(R Z1144 u88 88),(R (R Z5584 u60 60) u124 124),(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨(R u38 Z1928 38),Z6584,(R u38 Z1928 38),(R u38 Z1928 38)⟩,⟨Z2847,(R Z7370 u104 104),Z2847,Z2847⟩⟩,⟨⟨Z478,(R (R Z4934 u60 60) u124 124),Z478,Z478⟩,⟨Z1321,(R (R Z5850 u60 60) u124 124),Z1321,Z1321⟩,⟨Z2235,Z6805,Z2235,Z2235⟩,⟨(R (R Z3050 u124 124) u127 127),(R (R Z7452 u16 16) u80 80),(R (R Z3050 u124 124) u127 127),(R (R Z3050 u124 124) u127 127)⟩⟩,⟨⟨Z580,(R (R Z5140 u39 39) u103 103),Z580,Z580⟩,⟨Z1419,Z6146,Z1419,Z1419⟩,⟨Z2382,(R Z6984 u104 104),Z2382,Z2382⟩,⟨Z3395,Z7552,Z3395,Z3395⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3758,(R Z7707 u104 104),(R u65 Z116 65)⟩,⟨(R u20 Z994 20),(R (R Z5456 u39 39) u103 103),(R u20 Z994 20),(R u20 Z994 20)⟩,⟨(R Z1630 u16 16),Z6436,(R Z1630 u16 16),(R Z1630 u16 16)⟩,⟨(R u113 Z2708 113),(R Z7265 u104 104),(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨Z332,(R (R Z4781 u60 60) u124 124),Z332,Z332⟩,⟨Z1186,(R (R Z5647 u60 60) u124 124),Z1186,Z1186⟩,⟨(R u45 Z2084 45),Z6680,(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨Z2867,(R (R Z7404 u16 16) u80 80),Z2867,Z2867⟩⟩,⟨⟨Z503,(R (R Z5009 u60 60) u124 124),Z503,Z503⟩,⟨Z1345,(R Z5982 u88 88),Z1345,Z1345⟩,⟨(R u100 Z2270 100),(R Z6825 u88 88),(R u100 Z2270 100),(R u100 Z2270 100)⟩,⟨Z3208,(R (R Z7468 u16 16) u80 80),Z3208,Z3208⟩⟩,⟨⟨Z611,(R (R Z5180 u60 60) u124 124),Z611,Z611⟩,⟨(R u29 Z1468 29),Z6216,(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R Z2457 u16 16),Z7064,(R Z2457 u16 16),(R Z2457 u16 16)⟩,⟨Z3458,Z7583,Z3458,Z3458⟩⟩⟩,⟨⟨⟨Z178,Z3826,(R Z7774 u104 104),Z178⟩,⟨(R u20 Z1010 20),(R (R Z5496 u60 60) u124 124),(R u20 Z1010 20),(R u20 Z1010 20)⟩,⟨(R u100 Z1752 100),(R Z6478 u88 88),(R u100 Z1752 100),(R u100 Z1752 100)⟩,⟨Z2764,(R (R Z7303 u16 16) u80 80),Z2764,Z2764⟩⟩,⟨⟨Z363,Z4824,Z363,Z363⟩,⟨Z1205,(R (R Z5725 u39 39) u103 103),Z1205,Z1205⟩,⟨Z2164,(R Z6756 u104 104),Z2164,Z2164⟩,⟨(R u113 Z2939 113),(R (R Z7420 u16 16) u80 80),(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩,⟨⟨Z531,Z5067,Z531,Z531⟩,⟨Z1368,Z6026,Z1368,Z1368⟩,⟨(R u109 Z2313 109),Z6873,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z3284,(R (R Z7485 u16 16) u80 80),Z3284,Z3284⟩⟩,⟨⟨(R Z695 u16 16),Z5224,(R Z695 u16 16),(R Z695 u16 16)⟩,⟨(R u93 Z1494 93),(R (R Z6294 u16 16) u80 80),(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u113 Z2506 113),(R Z7095 u88 88),(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3540,Z7630,Z3540,Z3540⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z3633,(R (R Z7662 u88 88) u104 104),(R u1 Z36 1)⟩,⟨Z883,(R (R Z5288 u39 39) u103 103),Z883,Z883⟩,⟨(R u93 Z1531 93),(R (R Z6344 u16 16) u80 80),(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u113 Z2556 113),(R Z7180 u104 104),(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨(R u38 Z263 38),Z3882,(R u38 Z263 38),(R u38 Z263 38)⟩,⟨Z1119,(R (R Z5560 u39 39) u103 103),Z1119,Z1119⟩,⟨(R u100 Z1860 100),(R Z6540 u104 104),(R u100 Z1860 100),(R u100 Z1860 100)⟩,⟨(R (R Z2834 u103 103) u127 127),(R Z7338 u88 88),(R (R Z2834 u103 103) u127 127),(R (R Z2834 u103 103) u127 127)⟩⟩,⟨⟨(R u65 Z440 65),Z4887,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u93 Z1281 93),(R (R (R (R Z5825 u39 39) u60 60) u103 103) u124 124),(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z2205,(R (R Z6789 u16 16) u80 80),Z2205,Z2205⟩,⟨Z2997,(R (R Z7440 u16 16) u80 80),Z2997,Z2997⟩⟩,⟨⟨Z561,Z5116,Z561,Z561⟩,⟨Z1406,Z6086,Z1406,Z1406⟩,⟨(R u45 (R u38 Z2334 38) 45),(R Z6947 u88 88),(R u45 (R u38 Z2334 38) 45),(R u45 (R u38 Z2334 38) 45)⟩,⟨Z3331,Z7513,Z3331,Z3331⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3708,(R Z7683 u88 88),(R u65 Z70 65)⟩,⟨(R Z962 u17 17),Z5432,(R Z962 u17 17),(R Z962 u17 17)⟩,⟨(R u63 (R u29 Z1569 29) 63),Z6410,(R u63 (R u29 Z1569 29) 63),(R u63 (R u29 Z1569 29) 63)⟩,⟨(R u113 Z2613 113),Z7210,(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨(R Z298 u102 102),Z4756,(R Z298 u102 102),(R Z298 u102 102)⟩,⟨Z1148,Z5602,Z1148,Z1148⟩,⟨(R u38 Z1937 38),(R Z6614 u104 104),(R u38 Z1937 38),(R u38 Z1937 38)⟩,⟨Z2851,Z7381,Z2851,Z2851⟩⟩,⟨⟨Z488,Z4960,Z488,Z488⟩,⟨Z1328,(R (R Z5860 u60 60) u124 124),Z1328,Z1328⟩,⟨Z2239,(R Z6810 u104 104),Z2239,Z2239⟩,⟨Z3158,(R (R Z7456 u16 16) u80 80),Z3158,Z3158⟩⟩,⟨⟨(R Z588 u16 16),(R (R Z5145 u60 60) u124 124),(R Z588 u16 16),(R Z588 u16 16)⟩,⟨(R u20 Z1427 20),Z6164,(R u20 Z1427 20),(R u20 Z1427 20)⟩,⟨(R u63 (R u45 Z2394 45) 63),Z6998,(R u63 (R u45 Z2394 45) 63),(R u63 (R u45 Z2394 45) 63)⟩,⟨Z3417,(R Z7567 u88 88),Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3762,Z7717,(R u65 Z126 65)⟩,⟨(R u20 Z998 20),(R (R Z5461 u60 60) u124 124),(R u20 Z998 20),(R u20 Z998 20)⟩,⟨Z1645,(R Z6450 u88 88),Z1645,Z1645⟩,⟨(R u113 Z2720 113),Z7277,(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨Z347,Z4802,Z347,Z347⟩,⟨Z1192,(R (R Z5660 u60 60) u124 124),Z1192,Z1192⟩,⟨(R u109 Z2121 109),Z6720,(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨(R Z2888 u88 88),(R (R Z7408 u16 16) u80 80),(R Z2888 u88 88),(R Z2888 u88 88)⟩⟩,⟨⟨Z508,(R (R (R (R Z5033 u39 39) u60 60) u103 103) u124 124),Z508,Z508⟩,⟨Z1349,Z5990,Z1349,Z1349⟩,⟨(R u100 Z2277 100),Z6832,(R u100 Z2277 100),(R u100 Z2277 100)⟩,⟨(R u63 (R Z3235 u61 61) 63),(R (R Z7472 u16 16) u80 80),(R u63 (R Z3235 u61 61) 63),(R u63 (R Z3235 u61 61) 63)⟩⟩,⟨⟨Z615,Z5188,Z615,Z615⟩,⟨(R u29 Z1477 29),Z6242,(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R Z2461 u16 16),(R (R (R Z7070 u16 16) u80 80) u88 88),(R Z2461 u16 16),(R Z2461 u16 16)⟩,⟨Z3464,Z7603,Z3464,Z3464⟩⟩⟩,⟨⟨⟨(R Z188 u84 84),Z3852,(R Z7797 u104 104),(R Z188 u84 84)⟩,⟨(R u93 Z1070 93),Z5501,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨(R (R (R Z1786 u33 33) u36 36) u39 39),(R Z6488 u88 88),(R (R (R Z1786 u33 33) u36 36) u39 39),(R (R (R Z1786 u33 33) u36 36) u39 39)⟩,⟨Z2775,Z7311,Z2775,Z2775⟩⟩,⟨⟨Z372,Z4836,Z372,Z372⟩,⟨Z1209,(R (R (R (R Z5729 u39 39) u60 60) u103 103) u124 124),Z1209,Z1209⟩,⟨Z2176,(R (R Z6764 u16 16) u80 80),Z2176,Z2176⟩,⟨Z2963,(R (R (R Z7424 u16 16) u80 80) u88 88),Z2963,Z2963⟩⟩,⟨⟨Z542,Z5088,Z542,Z542⟩,⟨Z1380,(R (R Z6042 u16 16) u80 80),Z1380,Z1380⟩,⟨(R u109 Z2317 109),(R Z6889 u88 88),(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨Z3310,Z7490,Z3310,Z3310⟩⟩,⟨⟨(R Z718 u80 80),(R (R Z5239 u39 39) u103 103),(R Z718 u80 80),(R Z718 u80 80)⟩,⟨(R u93 Z1498 93),(R (R (R Z6302 u16 16) u80 80) u88 88),(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u113 Z2512 113),(R Z7113 u88 88),(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3568,(R Z7637 u88 88),Z3568,Z3568⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z40 1),Z3642,(R (R Z7666 u88 88) u104 104),(R u1 Z40 1)⟩,⟨Z901,Z5296,Z901,Z901⟩,⟨(R u93 Z1535 93),(R Z6354 u88 88),(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u49 Z2576 49),(R (R (R Z7190 u16 16) u80 80) u88 88),(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨(R u38 Z267 38),Z3886,(R u38 Z267 38),(R u38 Z267 38)⟩,⟨Z1128,Z5568,Z1128,Z1128⟩,⟨(R (R u100 Z1867 100) u104 104),Z6552,(R (R u100 Z1867 100) u104 104),(R (R u100 Z1867 100) u104 104)⟩,⟨(R (R Z2838 u103 103) u127 127),Z7344,(R (R Z2838 u103 103) u127 127),(R (R Z2838 u103 103) u127 127)⟩⟩,⟨⟨(R u65 Z452 65),(R (R Z4898 u60 60) u124 124),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨(R u93 Z1293 93),(R (R Z5833 u39 39) u103 103),(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨Z2219,Z6793,Z2219,Z2219⟩,⟨(R u63 Z3016 63),(R (R Z7444 u16 16) u80 80),(R u63 Z3016 63),(R u63 Z3016 63)⟩⟩,⟨⟨Z565,(R (R Z5124 u60 60) u124 124),Z565,Z565⟩,⟨Z1410,Z6106,Z1410,Z1410⟩,⟨(R u45 (R u38 Z2338 38) 45),(R Z6959 u88 88),(R u45 (R u38 Z2338 38) 45),(R u45 (R u38 Z2338 38) 45)⟩,⟨Z3337,Z7521,Z3337,Z3337⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3719,Z7688,(R u1 Z91 1)⟩,⟨(R (R Z984 u81 81) u84 84),Z5439,(R (R Z984 u81 81) u84 84),(R (R Z984 u81 81) u84 84)⟩,⟨(R u93 Z1590 93),(R Z6418 u104 104),(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u113 Z2617 113),(R Z7232 u88 88),(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨Z305,(R (R Z4765 u60 60) u124 124),Z305,Z305⟩,⟨Z1155,Z5606,Z1155,Z1155⟩,⟨(R u38 Z1947 38),Z6650,(R u38 Z1947 38),(R u38 Z1947 38)⟩,⟨Z2855,Z7388,Z2855,Z2855⟩⟩,⟨⟨Z495,(R (R Z4976 u60 60) u124 124),Z495,Z495⟩,⟨Z1333,(R (R Z5869 u60 60) u124 124),Z1333,Z1333⟩,⟨Z2243,Z6814,Z2243,Z2243⟩,⟨(R Z3182 u61 61),(R (R Z7460 u16 16) u80 80),(R Z3182 u61 61),(R Z3182 u61 61)⟩⟩,⟨⟨Z593,(R (R Z5168 u39 39) u103 103),Z593,Z593⟩,⟨Z1445,Z6178,Z1445,Z1445⟩,⟨(R u109 Z2412 109),(R Z7011 u104 104),(R u109 Z2412 109),(R u109 Z2412 109)⟩,⟨Z3433,(R Z7572 u88 88),Z3433,Z3433⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3773,Z7723,(R u65 Z130 65)⟩,⟨(R u20 Z1002 20),(R (R Z5484 u39 39) u103 103),(R u20 Z1002 20),(R u20 Z1002 20)⟩,⟨(R (R Z1656 u80 80) u88 88),(R Z6458 u88 88),(R (R Z1656 u80 80) u88 88),(R (R Z1656 u80 80) u88 88)⟩,⟨(R u38 Z2742 38),(R (R (R Z7295 u16 16) u80 80) u88 88),(R u38 Z2742 38),(R u38 Z2742 38)⟩⟩,⟨⟨(R Z351 u103 103),Z4809,(R Z351 u103 103),(R Z351 u103 103)⟩,⟨(R Z1196 u88 88),(R (R Z5685 u39 39) u103 103),(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨Z2136,(R Z6736 u88 88),Z2136,Z2136⟩,⟨(R (R Z2892 u88 88) u104 104),(R (R Z7412 u16 16) u80 80),(R (R Z2892 u88 88) u104 104),(R (R Z2892 u88 88) u104 104)⟩⟩,⟨⟨Z512,(R (R Z5044 u60 60) u124 124),Z512,Z512⟩,⟨Z1354,(R Z5998 u104 104),Z1354,Z1354⟩,⟨(R u100 Z2286 100),Z6845,(R u100 Z2286 100),(R u100 Z2286 100)⟩,⟨(R u63 Z3267 63),(R (R Z7476 u16 16) u80 80),(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩,⟨⟨(R u45 (R u29 Z634 29) 45),Z5210,(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨(R u93 Z1486 93),Z6254,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R (R Z2483 u80 80) u104 104),(R (R Z7076 u16 16) u80 80),(R (R Z2483 u80 80) u104 104),(R (R Z2483 u80 80) u104 104)⟩,⟨Z3505,Z7612,Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u65 Z221 65),Z3861,(R Z7804 u104 104),(R u65 Z221 65)⟩,⟨(R u93 Z1083 93),(R (R Z5518 u60 60) u124 124),(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨(R u100 Z1799 100),(R Z6502 u104 104),(R u100 Z1799 100),(R u100 Z1799 100)⟩,⟨(R Z2783 u102 102),Z7318,(R Z2783 u102 102),(R Z2783 u102 102)⟩⟩,⟨⟨(R Z379 u16 16),(R (R Z4846 u60 60) u124 124),(R Z379 u16 16),(R Z379 u16 16)⟩,⟨(R u20 Z1213 20),Z5736,(R u20 Z1213 20),(R u20 Z1213 20)⟩,⟨Z2182,Z6776,Z2182,Z2182⟩,⟨(R Z2970 u60 60),(R (R (R Z7428 u16 16) u80 80) u88 88),(R Z2970 u60 60),(R Z2970 u60 60)⟩⟩,⟨⟨Z546,Z5095,Z546,Z546⟩,⟨Z1388,(R Z6054 u88 88),Z1388,Z1388⟩,⟨(R u109 Z2321 109),(R (R Z6932 u16 16) u80 80),(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨(R Z3314 u127 127),Z7496,(R Z3314 u127 127),(R Z3314 u127 127)⟩⟩,⟨⟨Z722,Z5247,Z722,Z722⟩,⟨(R u29 Z1503 29),(R (R Z6310 u16 16) u80 80),(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R u49 Z2524 49),Z7124,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3591,(R Z7641 u88 88),Z3591,Z3591⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3615,(R Z7653 u88 88),(R u65 Z19 65)⟩,⟨Z750,Z5256,Z750,Z750⟩,⟨(R u29 Z1508 29),(R (R Z6324 u16 16) u80 80),(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u113 Z2549 113),(R Z7148 u104 104),(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨(R u65 Z239 65),Z3875,(R Z7811 u104 104),(R u65 Z239 65)⟩,⟨Z1107,(R (R Z5529 u60 60) u124 124),Z1107,Z1107⟩,⟨(R u100 Z1847 100),Z6516,(R u100 Z1847 100),(R u100 Z1847 100)⟩,⟨(R u63 Z2789 63),Z7326,(R u63 Z2789 63),(R u63 Z2789 63)⟩⟩,⟨⟨(R (R (R Z403 u80 80) u88 88) u104 104),(R (R Z4856 u60 60) u124 124),(R (R (R Z403 u80 80) u88 88) u104 104),(R (R (R Z403 u80 80) u88 88) u104 104)⟩,⟨(R u20 Z1218 20),(R (R Z5750 u60 60) u124 124),(R u20 Z1218 20),(R u20 Z1218 20)⟩,⟨Z2187,(R (R Z6782 u16 16) u80 80),Z2187,Z2187⟩,⟨Z2989,(R (R (R Z7433 u16 16) u80 80) u88 88),Z2989,Z2989⟩⟩,⟨⟨Z554,Z5103,Z554,Z554⟩,⟨Z1393,Z6064,Z1393,Z1393⟩,⟨(R u109 Z2326 109),(R (R (R Z6938 u16 16) u80 80) u104 104),(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3320,(R Z7503 u88 88),Z3320,Z3320⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3651,(R Z7674 u88 88),(R u65 Z63 65)⟩,⟨(R (R Z930 u81 81) u84 84),Z5308,(R (R Z930 u81 81) u84 84),(R (R Z930 u81 81) u84 84)⟩,⟨(R u29 Z1556 29),Z6386,(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u49 Z2589 49),(R (R Z7195 u16 16) u80 80),(R u49 Z2589 49),(R u49 Z2589 49)⟩⟩,⟨⟨Z285,Z4745,Z285,Z285⟩,⟨Z1141,(R (R Z5578 u60 60) u124 124),Z1141,Z1141⟩,⟨(R u109 Z1917 109),Z6568,(R u109 Z1917 109),(R u109 Z1917 109)⟩,⟨Z2844,Z7360,Z2844,Z2844⟩⟩,⟨⟨Z472,Z4915,Z472,Z472⟩,⟨Z1310,(R (R Z5844 u60 60) u124 124),Z1310,Z1310⟩,⟨Z2230,Z6801,Z2230,Z2230⟩,⟨(R (R Z3047 u124 124) u127 127),(R (R Z7449 u16 16) u80 80),(R (R Z3047 u124 124) u127 127),(R (R Z3047 u124 124) u127 127)⟩⟩,⟨⟨Z574,Z5132,Z574,Z574⟩,⟨(R u20 Z1415 20),(R Z6122 u88 88),(R u20 Z1415 20),(R u20 Z1415 20)⟩,⟨(R u109 Z2361 109),(R Z6977 u88 88),(R u109 Z2361 109),(R u109 Z2361 109)⟩,⟨Z3382,Z7537,Z3382,Z3382⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3735,Z7700,(R u1 Z103 1)⟩,⟨(R u20 Z991 20),Z5450,(R u20 Z991 20),(R u20 Z991 20)⟩,⟨(R Z1627 u16 16),Z6428,(R Z1627 u16 16),(R Z1627 u16 16)⟩,⟨(R (R Z2676 u84 84) u124 124),Z7247,(R (R Z2676 u84 84) u124 124),(R (R Z2676 u84 84) u124 124)⟩⟩,⟨⟨Z328,Z4773,Z328,Z328⟩,⟨Z1170,Z5639,Z1170,Z1170⟩,⟨(R u38 Z2046 38),Z6666,(R u38 Z2046 38),(R u38 Z2046 38)⟩,⟨Z2860,(R (R Z7401 u16 16) u80 80),Z2860,Z2860⟩⟩,⟨⟨Z500,(R (R Z4999 u60 60) u124 124),Z500,Z500⟩,⟨Z1342,Z5974,Z1342,Z1342⟩,⟨(R (R Z2267 u36 36) u60 60),(R Z6822 u88 88),(R (R Z2267 u36 36) u60 60),(R (R Z2267 u36 36) u60 60)⟩,⟨Z3199,(R (R (R Z7465 u16 16) u80 80) u104 104),Z3199,Z3199⟩⟩,⟨⟨Z601,(R (R Z5175 u60 60) u124 124),Z601,Z601⟩,⟨(R (R Z1463 u84 84) u124 124),Z6194,(R (R Z1463 u84 84) u124 124),(R (R Z1463 u84 84) u124 124)⟩,⟨Z2446,(R (R Z7053 u16 16) u80 80),Z2446,Z2446⟩,⟨Z3454,(R Z7577 u88 88),Z3454,Z3454⟩⟩⟩,⟨⟨⟨Z172,Z3821,Z7749,Z172⟩,⟨(R u20 Z1007 20),(R (R Z5491 u60 60) u124 124),(R u20 Z1007 20),(R u20 Z1007 20)⟩,⟨(R u38 Z1730 38),(R Z6470 u88 88),(R u38 Z1730 38),(R u38 Z1730 38)⟩,⟨(R u38 Z2751 38),(R (R Z7300 u16 16) u80 80),(R u38 Z2751 38),(R u38 Z2751 38)⟩⟩,⟨⟨Z357,(R (R Z4818 u39 39) u103 103),Z357,Z357⟩,⟨(R u20 Z1202 20),(R (R Z5702 u60 60) u124 124),(R u20 Z1202 20),(R u20 Z1202 20)⟩,⟨Z2157,(R Z6752 u88 88),Z2157,Z2157⟩,⟨(R u113 Z2927 113),(R (R Z7417 u16 16) u80 80),(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨Z522,Z5062,Z522,Z522⟩,⟨Z1359,Z6014,Z1359,Z1359⟩,⟨(R u45 Z2303 45),(R Z6862 u104 104),(R u45 Z2303 45),(R u45 Z2303 45)⟩,⟨Z3278,(R (R Z7481 u16 16) u80 80),Z3278,Z3278⟩⟩,⟨⟨Z671,(R (R Z5219 u60 60) u124 124),Z671,Z671⟩,⟨(R u93 Z1491 93),Z6276,(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u49 Z2492 49),(R (R Z7081 u16 16) u80 80),(R u49 Z2492 49),(R u49 Z2492 49)⟩,⟨Z3530,Z7622,Z3530,Z3530⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3619,(R Z7658 u88 88),(R u65 Z25 65)⟩,⟨(R Z773 u80 80),(R (R Z5265 u60 60) u124 124),(R Z773 u80 80),(R Z773 u80 80)⟩,⟨(R u93 Z1528 93),(R (R Z6332 u16 16) u80 80),(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u113 Z2553 113),Z7164,(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨(R u38 Z256 38),Z3879,Z7833,(R u38 Z256 38)⟩,⟨Z1116,Z5538,Z1116,Z1116⟩,⟨(R u100 Z1854 100),Z6534,(R u100 Z1854 100),(R u100 Z1854 100)⟩,⟨(R Z2810 u39 39),(R (R Z7335 u88 88) u104 104),(R Z2810 u39 39),(R Z2810 u39 39)⟩⟩,⟨⟨(R u1 Z408 1),(R (R (R (R Z4880 u39 39) u60 60) u103 103) u124 124),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1254,(R (R Z5821 u39 39) u103 103),Z1254,Z1254⟩,⟨Z2197,(R (R Z6786 u16 16) u80 80),Z2197,Z2197⟩,⟨(R Z2994 u124 124),(R (R Z7437 u16 16) u80 80),(R Z2994 u124 124),(R Z2994 u124 124)⟩⟩,⟨⟨Z558,(R (R Z5112 u60 60) u124 124),Z558,Z558⟩,⟨Z1400,Z6078,Z1400,Z1400⟩,⟨(R u45 (R u38 Z2331 38) 45),(R (R Z6944 u16 16) u80 80),(R u45 (R u38 Z2331 38) 45),(R u45 (R u38 Z2331 38) 45)⟩,⟨Z3326,(R Z7508 u88 88),Z3326,Z3326⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3689,(R Z7679 u88 88),(R u65 Z67 65)⟩,⟨(R Z934 u81 81),Z5426,(R Z934 u81 81),(R Z934 u81 81)⟩,⟨(R u63 (R u29 Z1566 29) 63),(R Z6404 u88 88),(R u63 (R u29 Z1566 29) 63),(R u63 (R u29 Z1566 29) 63)⟩,⟨(R u113 Z2604 113),(R (R Z7199 u16 16) u80 80),(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨(R Z295 u102 102),Z4753,(R Z295 u102 102),(R Z295 u102 102)⟩,⟨(R Z1145 u88 88),(R (R Z5595 u60 60) u124 124),(R Z1145 u88 88),(R Z1145 u88 88)⟩,⟨(R u38 Z1930 38),(R Z6606 u104 104),(R u38 Z1930 38),(R u38 Z1930 38)⟩,⟨Z2848,(R Z7375 u104 104),Z2848,Z2848⟩⟩,⟨⟨Z481,Z4935,Z481,Z481⟩,⟨Z1322,(R (R Z5854 u60 60) u124 124),Z1322,Z1322⟩,⟨Z2236,(R Z6806 u88 88),Z2236,Z2236⟩,⟨(R u109 (R u93 Z3141 93) 109),(R (R (R Z7453 u16 16) u80 80) u104 104),(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩,⟨⟨Z581,Z5141,Z581,Z581⟩,⟨(R u20 Z1421 20),Z6152,(R u20 Z1421 20),(R u20 Z1421 20)⟩,⟨(R u45 Z2383 45),Z6987,(R u45 Z2383 45),(R u45 Z2383 45)⟩,⟨Z3399,Z7554,Z3399,Z3399⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3759,(R Z7708 u104 104),(R u65 Z117 65)⟩,⟨(R u20 Z995 20),Z5457,(R u20 Z995 20),(R u20 Z995 20)⟩,⟨(R Z1631 u16 16),Z6442,(R Z1631 u16 16),(R Z1631 u16 16)⟩,⟨(R u113 Z2713 113),(R Z7267 u104 104),(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨Z334,Z4799,Z334,Z334⟩,⟨Z1187,Z5648,Z1187,Z1187⟩,⟨(R u109 Z2110 109),Z6705,(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨Z2868,(R (R Z7405 u16 16) u80 80),Z2868,Z2868⟩⟩,⟨⟨Z504,Z5010,Z504,Z504⟩,⟨Z1346,(R Z5984 u88 88),Z1346,Z1346⟩,⟨Z2272,(R Z6826 u88 88),Z2272,Z2272⟩,⟨Z3209,(R (R Z7469 u16 16) u80 80),Z3209,Z3209⟩⟩,⟨⟨(R Z612 u80 80),Z5181,(R Z612 u80 80),(R Z612 u80 80)⟩,⟨(R u29 Z1470 29),Z6224,(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R Z2458 u16 16),Z7066,(R Z2458 u16 16),(R Z2458 u16 16)⟩,⟨Z3460,Z7587,Z3460,Z3460⟩⟩⟩,⟨⟨⟨(R u100 Z180 100),Z3827,Z7782,(R u100 Z180 100)⟩,⟨Z1042,Z5497,Z1042,Z1042⟩,⟨(R u100 Z1753 100),(R Z6480 u88 88),(R u100 Z1753 100),(R u100 Z1753 100)⟩,⟨Z2769,(R (R Z7304 u16 16) u80 80),Z2769,Z2769⟩⟩,⟨⟨Z365,Z4827,Z365,Z365⟩,⟨(R u20 Z1206 20),(R (R Z5726 u39 39) u103 103),(R u20 Z1206 20),(R u20 Z1206 20)⟩,⟨Z2166,Z6757,Z2166,Z2166⟩,⟨Z2942,(R (R Z7421 u16 16) u80 80),Z2942,Z2942⟩⟩,⟨⟨Z536,Z5069,Z536,Z536⟩,⟨Z1369,Z6034,Z1369,Z1369⟩,⟨(R u109 Z2314 109),Z6878,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z3304,(R (R Z7486 u16 16) u80 80),Z3304,Z3304⟩⟩,⟨⟨Z696,(R (R Z5227 u39 39) u103 103),Z696,Z696⟩,⟨(R u93 Z1495 93),(R (R Z6296 u16 16) u80 80),(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u113 Z2507 113),Z7103,(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3559,(R Z7633 u88 88),Z3559,Z3559⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z3637,(R (R Z7663 u88 88) u104 104),(R u1 Z37 1)⟩,⟨(R u20 Z894 20),(R (R (R (R Z5289 u39 39) u60 60) u103 103) u124 124),(R u20 Z894 20),(R u20 Z894 20)⟩,⟨(R u93 Z1532 93),(R (R Z6346 u16 16) u80 80),(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u113 Z2557 113),Z7181,(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨Z264,Z3883,Z264,Z264⟩,⟨Z1120,(R (R Z5562 u39 39) u103 103),Z1120,Z1120⟩,⟨(R u100 Z1864 100),Z6544,(R u100 Z1864 100),(R u100 Z1864 100)⟩,⟨(R Z2835 u127 127),(R Z7339 u88 88),(R Z2835 u127 127),(R Z2835 u127 127)⟩⟩,⟨⟨(R u65 Z441 65),(R (R Z4891 u60 60) u124 124),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u93 Z1286 93),(R (R Z5826 u39 39) u103 103),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z2209,(R (R Z6790 u16 16) u80 80),Z2209,Z2209⟩,⟨(R Z2998 u124 124),(R (R Z7441 u16 16) u80 80),(R Z2998 u124 124),(R Z2998 u124 124)⟩⟩,⟨⟨Z562,(R (R Z5119 u39 39) u103 103),Z562,Z562⟩,⟨Z1407,Z6088,Z1407,Z1407⟩,⟨(R u45 Z2335 45),Z6949,(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨Z3332,Z7516,Z3332,Z3332⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3710,(R Z7684 u88 88),(R u65 Z71 65)⟩,⟨Z979,(R (R Z5435 u39 39) u103 103),Z979,Z979⟩,⟨(R u93 Z1580 93),Z6412,(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u113 Z2614 113),Z7216,(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨(R Z299 u102 102),Z4757,(R Z299 u102 102),(R Z299 u102 102)⟩,⟨Z1149,Z5603,Z1149,Z1149⟩,⟨(R u38 Z1940 38),(R Z6616 u104 104),(R u38 Z1940 38),(R u38 Z1940 38)⟩,⟨Z2852,Z7382,Z2852,Z2852⟩⟩,⟨⟨Z489,(R (R Z4963 u60 60) u124 124),Z489,Z489⟩,⟨Z1329,(R (R Z5863 u60 60) u124 124),Z1329,Z1329⟩,⟨Z2240,Z6811,Z2240,Z2240⟩,⟨Z3169,(R (R Z7457 u16 16) u80 80),Z3169,Z3169⟩⟩,⟨⟨Z589,Z5146,Z589,Z589⟩,⟨(R u20 Z1430 20),Z6170,(R u20 Z1430 20),(R u20 Z1430 20)⟩,⟨(R u45 Z2395 45),Z6999,(R u45 Z2395 45),(R u45 Z2395 45)⟩,⟨Z3418,(R Z7569 u88 88),Z3418,Z3418⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3763,Z7718,(R u65 Z127 65)⟩,⟨(R u20 Z999 20),Z5462,(R u20 Z999 20),(R u20 Z999 20)⟩,⟨(R (R Z1653 u80 80) u88 88),(R Z6452 u88 88),(R (R Z1653 u80 80) u88 88),(R (R Z1653 u80 80) u88 88)⟩,⟨(R u113 Z2726 113),Z7284,(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨(R Z348 u103 103),(R (R Z4805 u39 39) u103 103),(R Z348 u103 103),(R Z348 u103 103)⟩,⟨Z1193,Z5661,Z1193,Z1193⟩,⟨(R u109 Z2122 109),(R (R Z6733 u16 16) u80 80),(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨(R (R Z2889 u88 88) u104 104),(R (R Z7409 u16 16) u80 80),(R (R Z2889 u88 88) u104 104),(R (R Z2889 u88 88) u104 104)⟩⟩,⟨⟨Z509,Z5036,Z509,Z509⟩,⟨Z1350,Z5992,Z1350,Z1350⟩,⟨(R u100 Z2279 100),Z6833,(R u100 Z2279 100),(R u100 Z2279 100)⟩,⟨(R u63 (R Z3237 u61 61) 63),(R (R Z7473 u16 16) u80 80),(R u63 (R Z3237 u61 61) 63),(R u63 (R Z3237 u61 61) 63)⟩⟩,⟨⟨(R Z616 u80 80),(R (R Z5190 u60 60) u124 124),(R Z616 u80 80),(R Z616 u80 80)⟩,⟨(R (R u29 Z1483 29) u61 61),Z6244,(R (R u29 Z1483 29) u61 61),(R (R u29 Z1483 29) u61 61)⟩,⟨Z2467,(R (R Z7071 u16 16) u80 80),Z2467,Z2467⟩,⟨Z3465,(R Z7605 u104 104),Z3465,Z3465⟩⟩⟩,⟨⟨⟨Z194,Z3854,(R Z7798 u104 104),Z194⟩,⟨(R u93 Z1076 93),(R (R Z5503 u60 60) u124 124),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨(R (R (R Z1787 u33 33) u36 36) u39 39),(R Z6490 u88 88),(R (R (R Z1787 u33 33) u36 36) u39 39),(R (R (R Z1787 u33 33) u36 36) u39 39)⟩,⟨Z2778,Z7313,Z2778,Z2778⟩⟩,⟨⟨(R Z375 u16 16),Z4838,(R Z375 u16 16),(R Z375 u16 16)⟩,⟨Z1210,(R (R Z5730 u39 39) u103 103),Z1210,Z1210⟩,⟨Z2177,Z6768,Z2177,Z2177⟩,⟨Z2964,(R (R (R Z7425 u16 16) u80 80) u88 88),Z2964,Z2964⟩⟩,⟨⟨Z543,Z5090,Z543,Z543⟩,⟨Z1381,Z6046,Z1381,Z1381⟩,⟨(R u109 Z2318 109),Z6912,(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨(R (R Z3311 u124 124) u127 127),Z7492,(R (R Z3311 u124 124) u127 127),(R (R Z3311 u124 124) u127 127)⟩⟩,⟨⟨(R Z719 u80 80),Z5242,(R Z719 u80 80),(R Z719 u80 80)⟩,⟨(R u93 Z1499 93),(R (R (R Z6304 u16 16) u80 80) u88 88),(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u113 Z2515 113),(R Z7114 u88 88),(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3572,(R Z7638 u88 88),Z3572,Z3572⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z44 1),Z3644,(R Z7667 u88 88),(R u1 Z44 1)⟩,⟨Z903,Z5299,Z903,Z903⟩,⟨(R u93 Z1536 93),Z6358,(R u93 Z1536 93),(R u93 Z1536 93)⟩,⟨(R u49 Z2577 49),(R (R Z7191 u16 16) u80 80),(R u49 Z2577 49),(R u49 Z2577 49)⟩⟩,⟨⟨Z275,Z4734,Z275,Z275⟩,⟨Z1131,(R (R Z5569 u60 60) u124 124),Z1131,Z1131⟩,⟨(R u100 Z1868 100),Z6554,(R u100 Z1868 100),(R u100 Z1868 100)⟩,⟨(R (R Z2839 u103 103) u127 127),Z7346,(R (R Z2839 u103 103) u127 127),(R (R Z2839 u103 103) u127 127)⟩⟩,⟨⟨Z455,Z4899,Z455,Z455⟩,⟨(R u93 Z1299 93),(R (R (R (R Z5835 u39 39) u60 60) u103 103) u124 124),(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨Z2222,(R Z6794 u88 88),Z2222,Z2222⟩,⟨(R u63 Z3018 63),(R (R (R Z7445 u16 16) u80 80) u104 104),(R u63 Z3018 63),(R u63 Z3018 63)⟩⟩,⟨⟨Z567,Z5125,Z567,Z567⟩,⟨Z1411,Z6108,Z1411,Z1411⟩,⟨(R u45 Z2339 45),(R Z6971 u88 88),(R u45 Z2339 45),(R u45 Z2339 45)⟩,⟨Z3339,Z7522,Z3339,Z3339⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3722,(R Z7689 u104 104),(R u1 Z92 1)⟩,⟨(R (R Z985 u81 81) u84 84),(R (R Z5440 u60 60) u124 124),(R (R Z985 u81 81) u84 84),(R (R Z985 u81 81) u84 84)⟩,⟨(R u93 Z1591 93),(R Z6420 u104 104),(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨Z2628,(R Z7233 u88 88),Z2628,Z2628⟩⟩,⟨⟨Z308,Z4766,Z308,Z308⟩,⟨Z1158,(R (R Z5626 u39 39) u103 103),Z1158,Z1158⟩,⟨(R u38 Z1948 38),Z6656,(R u38 Z1948 38),(R u38 Z1948 38)⟩,⟨Z2856,Z7395,Z2856,Z2856⟩⟩,⟨⟨Z496,Z4977,Z496,Z496⟩,⟨Z1335,Z5954,Z1335,Z1335⟩,⟨Z2246,Z6815,Z2246,Z2246⟩,⟨(R Z3183 u61 61),(R (R (R Z7461 u16 16) u80 80) u104 104),(R Z3183 u61 61),(R Z3183 u61 61)⟩⟩,⟨⟨Z594,(R (R (R (R Z5169 u39 39) u60 60) u103 103) u124 124),Z594,Z594⟩,⟨Z1451,Z6182,Z1451,Z1451⟩,⟨(R u109 Z2421 109),(R Z7012 u104 104),(R u109 Z2421 109),(R u109 Z2421 109)⟩,⟨Z3434,(R Z7573 u88 88),Z3434,Z3434⟩⟩⟩,⟨⟨⟨Z139,Z3793,Z7730,Z139⟩,⟨(R u20 Z1003 20),(R (R (R (R Z5485 u39 39) u60 60) u103 103) u124 124),(R u20 Z1003 20),(R u20 Z1003 20)⟩,⟨(R (R Z1657 u80 80) u88 88),(R Z6460 u88 88),(R (R Z1657 u80 80) u88 88),(R (R Z1657 u80 80) u88 88)⟩,⟨Z2743,(R (R Z7296 u16 16) u80 80),Z2743,Z2743⟩⟩,⟨⟨(R Z352 u103 103),(R (R Z4810 u60 60) u124 124),(R Z352 u103 103),(R Z352 u103 103)⟩,⟨(R Z1197 u88 88),(R (R Z5690 u60 60) u124 124),(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨Z2150,Z6737,Z2150,Z2150⟩,⟨(R u49 Z2895 49),(R (R Z7413 u16 16) u80 80),(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨Z513,(R (R Z5051 u60 60) u124 124),Z513,Z513⟩,⟨Z1355,(R Z6000 u104 104),Z1355,Z1355⟩,⟨(R Z2291 u124 124),(R Z6856 u104 104),(R Z2291 u124 124),(R Z2291 u124 124)⟩,⟨(R u63 Z3268 63),(R (R Z7477 u16 16) u80 80),(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩,⟨⟨(R u109 (R u93 Z654 93) 109),Z5211,(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨(R u93 Z1487 93),Z6256,(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R Z2484 u80 80),(R (R Z7077 u16 16) u80 80),(R Z2484 u80 80),(R Z2484 u80 80)⟩,⟨Z3506,Z7617,Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R u65 Z226 65),Z3866,(R Z7805 u104 104),(R u65 Z226 65)⟩,⟨(R u93 Z1088 93),Z5521,(R u93 Z1088 93),(R u93 Z1088 93)⟩,⟨(R u100 Z1800 100),(R Z6504 u104 104),(R u100 Z1800 100),(R u100 Z1800 100)⟩,⟨(R Z2784 u102 102),(R Z7320 u88 88),(R Z2784 u102 102),(R Z2784 u102 102)⟩⟩,⟨⟨Z380,Z4847,Z380,Z380⟩,⟨(R u20 Z1214 20),Z5739,(R u20 Z1214 20),(R u20 Z1214 20)⟩,⟨Z2183,Z6778,Z2183,Z2183⟩,⟨(R Z2972 u60 60),(R (R (R Z7429 u16 16) u80 80) u88 88),(R Z2972 u60 60),(R Z2972 u60 60)⟩⟩,⟨⟨Z547,Z5096,Z547,Z547⟩,⟨Z1389,(R Z6056 u88 88),Z1389,Z1389⟩,⟨(R u109 Z2322 109),(R (R (R Z6934 u16 16) u80 80) u88 88),(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨(R (R Z3315 u124 124) u127 127),Z7497,(R (R Z3315 u124 124) u127 127),(R (R Z3315 u124 124) u127 127)⟩⟩,⟨⟨Z724,Z5251,Z724,Z724⟩,⟨(R u29 Z1504 29),(R (R Z6312 u16 16) u80 80),(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R u49 Z2525 49),Z7136,(R u49 Z2525 49),(R u49 Z2525 49)⟩,⟨Z3595,(R Z7642 u88 88),Z3595,Z3595⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z20 65),Z3616,(R Z7654 u88 88),(R u65 Z20 65)⟩,⟨Z767,(R (R Z5260 u39 39) u103 103),Z767,Z767⟩,⟨(R u29 Z1509 29),(R (R Z6326 u16 16) u80 80),(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u113 Z2550 113),(R Z7150 u104 104),(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨Z244,Z3876,(R Z7813 u104 104),Z244⟩,⟨Z1108,Z5530,Z1108,Z1108⟩,⟨(R u100 Z1848 100),Z6518,(R u100 Z1848 100),(R u100 Z1848 100)⟩,⟨(R u63 Z2796 63),Z7330,(R u63 Z2796 63),(R u63 Z2796 63)⟩⟩,⟨⟨(R (R (R Z404 u80 80) u88 88) u104 104),Z4857,(R (R (R Z404 u80 80) u88 88) u104 104),(R (R (R Z404 u80 80) u88 88) u104 104)⟩,⟨(R u20 Z1219 20),(R (R Z5817 u39 39) u103 103),(R u20 Z1219 20),(R u20 Z1219 20)⟩,⟨Z2188,(R (R Z6783 u16 16) u80 80),Z2188,Z2188⟩,⟨Z2990,(R (R Z7434 u16 16) u80 80),Z2990,Z2990⟩⟩,⟨⟨Z555,(R (R Z5107 u39 39) u103 103),Z555,Z555⟩,⟨Z1394,Z6066,Z1394,Z1394⟩,⟨(R u109 Z2328 109),(R (R Z6940 u16 16) u80 80),(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨Z3321,(R Z7505 u88 88),Z3321,Z3321⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3672,(R Z7675 u88 88),(R u65 Z64 65)⟩,⟨(R (R Z931 u81 81) u84 84),(R (R Z5310 u60 60) u124 124),(R (R Z931 u81 81) u84 84),(R (R Z931 u81 81) u84 84)⟩,⟨(R u63 (R u29 Z1557 29) 63),Z6394,(R u63 (R u29 Z1557 29) 63),(R u63 (R u29 Z1557 29) 63)⟩,⟨(R u49 Z2591 49),(R (R Z7196 u16 16) u80 80),(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨Z287,(R (R Z4748 u60 60) u124 124),Z287,Z287⟩,⟨(R Z1142 u88 88),(R (R Z5581 u60 60) u124 124),(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨(R (R (R Z1920 u97 97) u102 102) u103 103),Z6578,(R (R (R Z1920 u97 97) u102 102) u103 103),(R (R (R Z1920 u97 97) u102 102) u103 103)⟩,⟨Z2845,(R Z7362 u104 104),Z2845,Z2845⟩⟩,⟨⟨Z475,(R (R Z4918 u60 60) u124 124),Z475,Z475⟩,⟨Z1316,(R (R Z5847 u60 60) u124 124),Z1316,Z1316⟩,⟨Z2231,Z6802,Z2231,Z2231⟩,⟨(R (R Z3048 u124 124) u127 127),(R (R Z7450 u16 16) u80 80),(R (R Z3048 u124 124) u127 127),(R (R Z3048 u124 124) u127 127)⟩⟩,⟨⟨Z575,(R (R Z5135 u60 60) u124 124),Z575,Z575⟩,⟨Z1416,Z6130,Z1416,Z1416⟩,⟨(R u109 Z2362 109),(R Z6980 u88 88),(R u109 Z2362 109),(R u109 Z2362 109)⟩,⟨Z3385,Z7546,Z3385,Z3385⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3737,Z7703,(R u1 Z104 1)⟩,⟨(R u20 Z992 20),(R (R Z5451 u60 60) u124 124),(R u20 Z992 20),(R u20 Z992 20)⟩,⟨Z1628,Z6432,Z1628,Z1628⟩,⟨(R u49 Z2682 49),Z7252,(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨Z329,(R (R Z4776 u39 39) u103 103),Z329,Z329⟩,⟨Z1171,(R (R Z5640 u60 60) u124 124),Z1171,Z1171⟩,⟨Z2050,Z6668,Z2050,Z2050⟩,⟨Z2864,(R (R Z7402 u16 16) u80 80),Z2864,Z2864⟩⟩,⟨⟨Z501,Z5000,Z501,Z501⟩,⟨Z1343,Z5978,Z1343,Z1343⟩,⟨(R (R Z2268 u36 36) u60 60),(R Z6823 u88 88),(R (R Z2268 u36 36) u60 60),(R (R Z2268 u36 36) u60 60)⟩,⟨Z3206,(R (R (R Z7466 u16 16) u80 80) u104 104),Z3206,Z3206⟩⟩,⟨⟨Z605,Z5176,Z605,Z605⟩,⟨(R (R Z1464 u84 84) u124 124),(R Z6204 u104 104),(R (R Z1464 u84 84) u124 124),(R (R Z1464 u84 84) u124 124)⟩,⟨Z2452,Z7054,Z2452,Z2452⟩,⟨Z3455,(R Z7580 u104 104),Z3455,Z3455⟩⟩⟩,⟨⟨⟨(R u100 Z174 100),Z3823,Z7760,(R u100 Z174 100)⟩,⟨(R u20 Z1008 20),Z5492,(R u20 Z1008 20),(R u20 Z1008 20)⟩,⟨(R u38 Z1731 38),(R Z6472 u88 88),(R u38 Z1731 38),(R u38 Z1731 38)⟩,⟨(R u38 Z2754 38),(R (R Z7301 u16 16) u80 80),(R u38 Z2754 38),(R u38 Z2754 38)⟩⟩,⟨⟨Z359,Z4822,Z359,Z359⟩,⟨Z1203,Z5703,Z1203,Z1203⟩,⟨Z2158,Z6753,Z2158,Z2158⟩,⟨(R u113 Z2928 113),(R (R Z7418 u16 16) u80 80),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨Z524,(R (R Z5065 u39 39) u103 103),Z524,Z524⟩,⟨Z1360,Z6016,Z1360,Z1360⟩,⟨(R u45 Z2306 45),Z6868,(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨Z3279,(R (R Z7482 u16 16) u80 80),Z3279,Z3279⟩⟩,⟨⟨(R Z693 u16 16),Z5220,(R Z693 u16 16),(R Z693 u16 16)⟩,⟨(R u93 Z1492 93),Z6282,(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u49 Z2499 49),Z7082,(R u49 Z2499 49),(R u49 Z2499 49)⟩,⟨Z3531,Z7627,Z3531,Z3531⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3620,(R (R Z7660 u88 88) u104 104),(R u65 Z28 65)⟩,⟨(R Z774 u80 80),Z5266,(R Z774 u80 80),(R Z774 u80 80)⟩,⟨(R u93 Z1529 93),(R (R Z6338 u16 16) u80 80),(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨(R u113 Z2554 113),(R (R Z7173 u16 16) u80 80),(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨Z261,Z3880,Z7834,Z261⟩,⟨Z1117,(R (R Z5539 u60 60) u124 124),Z1117,Z1117⟩,⟨(R u100 Z1858 100),Z6536,(R u100 Z1858 100),(R u100 Z1858 100)⟩,⟨Z2817,(R Z7336 u88 88),Z2817,Z2817⟩⟩,⟨⟨(R u1 Z420 1),(R (R Z4881 u39 39) u103 103),(R u1 Z420 1),(R u1 Z420 1)⟩,⟨(R u29 Z1255 29),(R (R Z5823 u39 39) u103 103),(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z2198,(R (R Z6787 u16 16) u80 80),Z2198,Z2198⟩,⟨(R Z2995 u124 124),(R (R Z7438 u16 16) u80 80),(R Z2995 u124 124),(R Z2995 u124 124)⟩⟩,⟨⟨Z559,Z5113,Z559,Z559⟩,⟨Z1402,Z6080,Z1402,Z1402⟩,⟨(R u45 Z2332 45),(R (R Z6945 u16 16) u80 80),(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨Z3328,(R Z7509 u88 88),Z3328,Z3328⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3691,(R Z7681 u88 88),(R u65 Z68 65)⟩,⟨Z936,Z5427,Z936,Z936⟩,⟨(R u29 Z1567 29),Z6406,(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u113 Z2605 113),(R (R Z7200 u16 16) u80 80),(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨(R Z296 u102 102),Z4754,(R Z296 u102 102),(R Z296 u102 102)⟩,⟨Z1146,(R (R Z5600 u39 39) u103 103),Z1146,Z1146⟩,⟨(R u38 Z1931 38),(R Z6608 u104 104),(R u38 Z1931 38),(R u38 Z1931 38)⟩,⟨Z2849,(R Z7376 u104 104),Z2849,Z2849⟩⟩,⟨⟨Z483,Z4955,Z483,Z483⟩,⟨Z1323,(R (R Z5857 u60 60) u124 124),Z1323,Z1323⟩,⟨Z2237,Z6807,Z2237,Z2237⟩,⟨(R u109 (R u93 Z3150 93) 109),(R (R Z7454 u16 16) u80 80),(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨Z585,Z5142,Z585,Z585⟩,⟨(R u20 Z1424 20),Z6154,(R u20 Z1424 20),(R u20 Z1424 20)⟩,⟨(R u63 (R u45 Z2385 45) 63),Z6994,(R u63 (R u45 Z2385 45) 63),(R u63 (R u45 Z2385 45) 63)⟩,⟨Z3412,Z7562,Z3412,Z3412⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3760,(R Z7709 u104 104),(R u65 Z118 65)⟩,⟨(R u20 Z996 20),Z5458,(R u20 Z996 20),(R u20 Z996 20)⟩,⟨(R Z1632 u16 16),Z6444,(R Z1632 u16 16),(R Z1632 u16 16)⟩,⟨(R u113 Z2714 113),(R Z7269 u104 104),(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨Z340,Z4800,Z340,Z340⟩,⟨Z1190,(R (R Z5650 u60 60) u124 124),Z1190,Z1190⟩,⟨(R u109 Z2115 109),(R (R Z6716 u16 16) u80 80),(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨Z2871,(R (R Z7406 u16 16) u80 80),Z2871,Z2871⟩⟩,⟨⟨Z506,(R (R Z5030 u39 39) u103 103),Z506,Z506⟩,⟨Z1347,Z5986,Z1347,Z1347⟩,⟨(R u100 Z2273 100),(R Z6828 u88 88),(R u100 Z2273 100),(R u100 Z2273 100)⟩,⟨(R u63 Z3216 63),(R (R Z7470 u16 16) u80 80),(R u63 Z3216 63),(R u63 Z3216 63)⟩⟩,⟨⟨(R Z613 u80 80),(R (R Z5184 u60 60) u124 124),(R Z613 u80 80),(R Z613 u80 80)⟩,⟨(R u29 Z1473 29),(R (R Z6234 u16 16) u80 80),(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R Z2459 u16 16),(R (R Z7068 u16 16) u80 80),(R Z2459 u16 16),(R Z2459 u16 16)⟩,⟨Z3462,Z7588,Z3462,Z3462⟩⟩⟩,⟨⟨⟨(R u100 Z182 100),Z3830,Z7788,(R u100 Z182 100)⟩,⟨(R u29 Z1044 29),Z5499,(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨(R (R Z1763 u97 97) u102 102),(R Z6484 u88 88),(R (R Z1763 u97 97) u102 102),(R (R Z1763 u97 97) u102 102)⟩,⟨Z2771,(R (R Z7305 u16 16) u80 80),Z2771,Z2771⟩⟩,⟨⟨Z366,(R (R Z4830 u39 39) u103 103),Z366,Z366⟩,⟨(R u20 Z1207 20),(R (R Z5727 u39 39) u103 103),(R u20 Z1207 20),(R u20 Z1207 20)⟩,⟨Z2171,Z6759,Z2171,Z2171⟩,⟨Z2946,(R (R Z7422 u16 16) u80 80),Z2946,Z2946⟩⟩,⟨⟨Z539,(R (R Z5070 u60 60) u124 124),Z539,Z539⟩,⟨Z1370,Z6036,Z1370,Z1370⟩,⟨(R u109 Z2315 109),(R (R Z6886 u16 16) u80 80),(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z3305,(R (R Z7487 u16 16) u80 80),Z3305,Z3305⟩⟩,⟨⟨Z714,(R (R Z5232 u60 60) u124 124),Z714,Z714⟩,⟨(R u93 Z1496 93),(R (R Z6298 u16 16) u80 80),(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u113 Z2508 113),(R (R Z7110 u88 88) u104 104),(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3564,(R Z7634 u88 88),Z3564,Z3564⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z3639,(R (R Z7664 u88 88) u104 104),(R u1 Z38 1)⟩,⟨(R u20 Z898 20),(R (R Z5290 u39 39) u103 103),(R u20 Z898 20),(R u20 Z898 20)⟩,⟨(R u93 Z1533 93),(R (R Z6348 u16 16) u80 80),(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u113 Z2558 113),(R (R Z7188 u16 16) u80 80),(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨(R u38 Z265 38),Z3884,(R u38 Z265 38),(R u38 Z265 38)⟩,⟨Z1121,(R (R (R (R Z5563 u39 39) u60 60) u103 103) u124 124),Z1121,Z1121⟩,⟨(R (R u100 Z1865 100) u104 104),Z6546,(R (R u100 Z1865 100) u104 104),(R (R u100 Z1865 100) u104 104)⟩,⟨(R Z2836 u103 103),(R Z7340 u88 88),(R Z2836 u103 103),(R Z2836 u103 103)⟩⟩,⟨⟨(R u65 Z446 65),Z4894,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u93 Z1287 93),(R (R (R (R Z5829 u39 39) u60 60) u103 103) u124 124),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z2211,(R (R Z6791 u16 16) u80 80),Z2211,Z2211⟩,⟨Z2999,(R (R Z7442 u16 16) u80 80),Z2999,Z2999⟩⟩,⟨⟨Z563,Z5120,Z563,Z563⟩,⟨Z1408,Z6092,Z1408,Z1408⟩,⟨(R u45 Z2336 45),Z6953,(R u45 Z2336 45),(R u45 Z2336 45)⟩,⟨Z3333,Z7517,Z3333,Z3333⟩⟩⟩,⟨⟨⟨Z88,Z3715,(R Z7686 u88 88),Z88⟩,⟨Z980,Z5437,Z980,Z980⟩,⟨(R u93 Z1581 93),Z6414,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u113 Z2615 113),(R Z7228 u88 88),(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨Z300,(R (R Z4760 u39 39) u103 103),Z300,Z300⟩,⟨Z1151,Z5604,Z1151,Z1151⟩,⟨(R u38 Z1943 38),(R Z6620 u104 104),(R u38 Z1943 38),(R u38 Z1943 38)⟩,⟨Z2853,Z7385,Z2853,Z2853⟩⟩,⟨⟨Z491,Z4964,Z491,Z491⟩,⟨Z1330,Z5864,Z1330,Z1330⟩,⟨Z2241,Z6812,Z2241,Z2241⟩,⟨(R Z3180 u61 61),(R (R Z7458 u16 16) u80 80),(R Z3180 u61 61),(R Z3180 u61 61)⟩⟩,⟨⟨(R Z590 u16 16),(R (R Z5165 u39 39) u103 103),(R Z590 u16 16),(R Z590 u16 16)⟩,⟨Z1440,(R (R Z6174 u16 16) u80 80),Z1440,Z1440⟩,⟨(R u63 (R u45 Z2398 45) 63),Z7000,(R u63 (R u45 Z2398 45) 63),(R u63 (R u45 Z2398 45) 63)⟩,⟨Z3422,(R (R Z7570 u88 88) u104 104),Z3422,Z3422⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3764,Z7719,(R u65 Z128 65)⟩,⟨(R u20 Z1000 20),(R (R Z5481 u39 39) u103 103),(R u20 Z1000 20),(R u20 Z1000 20)⟩,⟨(R Z1654 u88 88),(R Z6454 u88 88),(R Z1654 u88 88),(R Z1654 u88 88)⟩,⟨Z2731,Z7290,Z2731,Z2731⟩⟩,⟨⟨(R Z349 u103 103),Z4806,(R Z349 u103 103),(R Z349 u103 103)⟩,⟨Z1194,(R (R Z5681 u39 39) u103 103),Z1194,Z1194⟩,⟨(R u109 Z2128 109),Z6734,(R u109 Z2128 109),(R u109 Z2128 109)⟩,⟨(R (R Z2890 u88 88) u104 104),(R (R Z7410 u16 16) u80 80),(R (R Z2890 u88 88) u104 104),(R (R Z2890 u88 88) u104 104)⟩⟩,⟨⟨Z510,(R (R Z5039 u60 60) u124 124),Z510,Z510⟩,⟨Z1352,Z5994,Z1352,Z1352⟩,⟨Z2281,Z6836,Z2281,Z2281⟩,⟨Z3264,(R (R Z7474 u16 16) u80 80),Z3264,Z3264⟩⟩,⟨⟨(R Z617 u80 80),Z5208,(R Z617 u80 80),(R Z617 u80 80)⟩,⟨(R u93 Z1484 93),(R Z6246 u88 88),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨Z2473,(R (R Z7072 u16 16) u80 80),Z2473,Z2473⟩,⟨Z3467,(R Z7606 u104 104),Z3467,Z3467⟩⟩⟩,⟨⟨⟨(R u1 Z195 1),Z3855,(R Z7801 u104 104),(R u1 Z195 1)⟩,⟨(R u93 Z1077 93),(R (R Z5506 u60 60) u124 124),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨(R (R (R Z1788 u33 33) u36 36) u39 39),Z6494,(R (R (R Z1788 u33 33) u36 36) u39 39),(R (R (R Z1788 u33 33) u36 36) u39 39)⟩,⟨(R Z2781 u102 102),Z7315,(R Z2781 u102 102),(R Z2781 u102 102)⟩⟩,⟨⟨(R Z377 u16 16),(R (R Z4841 u39 39) u103 103),(R Z377 u16 16),(R Z377 u16 16)⟩,⟨Z1211,Z5734,Z1211,Z1211⟩,⟨Z2178,(R Z6771 u104 104),Z2178,Z2178⟩,⟨Z2965,(R (R (R (R Z7426 u16 16) u80 80) u88 88) u104 104),Z2965,Z2965⟩⟩,⟨⟨Z544,Z5091,Z544,Z544⟩,⟨Z1382,Z6050,Z1382,Z1382⟩,⟨(R u109 Z2319 109),(R (R Z6917 u16 16) u80 80),(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨(R (R Z3312 u124 124) u127 127),Z7494,(R (R Z3312 u124 124) u127 127),(R (R Z3312 u124 124) u127 127)⟩⟩,⟨⟨(R Z720 u80 80),(R (R Z5244 u60 60) u124 124),(R Z720 u80 80),(R Z720 u80 80)⟩,⟨(R u29 Z1501 29),(R (R Z6306 u16 16) u80 80),(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u113 (R (R Z2521 u81 81) u97 97) 113),(R Z7120 u104 104),(R u113 (R (R Z2521 u81 81) u97 97) 113),(R u113 (R (R Z2521 u81 81) u97 97) 113)⟩,⟨Z3575,(R Z7639 u88 88),Z3575,Z3575⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z45 1),Z3645,(R Z7671 u88 88),(R u1 Z45 1)⟩,⟨(R Z908 u17 17),(R (R Z5300 u60 60) u124 124),(R Z908 u17 17),(R Z908 u17 17)⟩,⟨Z1553,Z6362,Z1553,Z1553⟩,⟨(R u49 Z2578 49),(R (R Z7192 u16 16) u80 80),(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨Z276,Z4739,Z276,Z276⟩,⟨Z1138,Z5570,Z1138,Z1138⟩,⟨(R (R u100 Z1869 100) u104 104),Z6556,(R (R u100 Z1869 100) u104 104),(R (R u100 Z1869 100) u104 104)⟩,⟨Z2840,Z7350,Z2840,Z2840⟩⟩,⟨⟨Z459,(R (R Z4901 u60 60) u124 124),Z459,Z459⟩,⟨(R Z1304 u81 81),Z5839,(R Z1304 u81 81),(R Z1304 u81 81)⟩,⟨Z2224,Z6795,Z2224,Z2224⟩,⟨(R Z3023 u60 60),(R (R Z7446 u16 16) u80 80),(R Z3023 u60 60),(R Z3023 u60 60)⟩⟩,⟨⟨Z568,Z5127,Z568,Z568⟩,⟨Z1412,(R (R Z6110 u16 16) u80 80),Z1412,Z1412⟩,⟨(R u109 Z2356 109),(R Z6972 u88 88),(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨Z3351,Z7526,Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3726,Z7692,(R u1 Z99 1)⟩,⟨(R (R Z986 u81 81) u84 84),Z5441,(R (R Z986 u81 81) u84 84),(R (R Z986 u81 81) u84 84)⟩,⟨(R u93 Z1593 93),Z6422,(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R (R Z2649 u36 36) u60 60),(R Z7234 u88 88),(R (R Z2649 u36 36) u60 60),(R (R Z2649 u36 36) u60 60)⟩⟩,⟨⟨Z314,Z4769,Z314,Z314⟩,⟨Z1164,(R (R (R (R Z5629 u39 39) u60 60) u103 103) u124 124),Z1164,Z1164⟩,⟨(R u38 Z1950 38),Z6658,(R u38 Z1950 38),(R u38 Z1950 38)⟩,⟨Z2857,(R (R Z7398 u16 16) u80 80),Z2857,Z2857⟩⟩,⟨⟨Z497,Z4980,Z497,Z497⟩,⟨Z1336,Z5956,Z1336,Z1336⟩,⟨Z2249,Z6817,Z2249,Z2249⟩,⟨Z3195,(R (R (R Z7462 u16 16) u80 80) u104 104),Z3195,Z3195⟩⟩,⟨⟨Z595,(R (R Z5170 u39 39) u103 103),Z595,Z595⟩,⟨(R Z1460 u84 84),Z6184,(R Z1460 u84 84),(R Z1460 u84 84)⟩,⟨(R (R Z2433 u103 103) u127 127),(R Z7013 u104 104),(R (R Z2433 u103 103) u127 127),(R (R Z2433 u103 103) u127 127)⟩,⟨Z3437,(R Z7574 u88 88),Z3437,Z3437⟩⟩⟩,⟨⟨⟨Z141,Z3794,Z7735,Z141⟩,⟨(R u20 Z1004 20),(R (R Z5486 u39 39) u103 103),(R u20 Z1004 20),(R u20 Z1004 20)⟩,⟨(R (R Z1658 u80 80) u88 88),(R (R Z6462 u88 88) u104 104),(R (R Z1658 u80 80) u88 88),(R (R Z1658 u80 80) u88 88)⟩,⟨(R u38 Z2748 38),(R (R Z7297 u16 16) u80 80),(R u38 Z2748 38),(R u38 Z2748 38)⟩⟩,⟨⟨Z353,Z4811,Z353,Z353⟩,⟨(R Z1198 u88 88),Z5694,(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨Z2151,Z6744,Z2151,Z2151⟩,⟨(R u49 Z2907 49),(R (R Z7414 u16 16) u80 80),(R u49 Z2907 49),(R u49 Z2907 49)⟩⟩,⟨⟨Z517,(R (R Z5054 u60 60) u124 124),Z517,Z517⟩,⟨Z1356,Z6006,Z1356,Z1356⟩,⟨(R u45 Z2297 45),(R Z6857 u104 104),(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨(R u63 Z3272 63),(R (R Z7478 u16 16) u80 80),(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),(R (R Z5214 u39 39) u103 103),(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u93 Z1488 93),(R Z6262 u104 104),(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R (R Z2485 u80 80) u104 104),(R (R Z7078 u16 16) u80 80),(R (R Z2485 u80 80) u104 104),(R (R Z2485 u80 80) u104 104)⟩,⟨Z3512,Z7618,Z3512,Z3512⟩⟩⟩,⟨⟨⟨(R u65 Z227 65),Z3868,(R Z7807 u104 104),(R u65 Z227 65)⟩,⟨(R Z1091 u81 81),(R (R Z5524 u39 39) u103 103),(R Z1091 u81 81),(R Z1091 u81 81)⟩,⟨(R u100 Z1801 100),Z6508,(R u100 Z1801 100),(R u100 Z1801 100)⟩,⟨(R Z2785 u102 102),Z7322,(R Z2785 u102 102),(R Z2785 u102 102)⟩⟩,⟨⟨(R (R Z400 u80 80) u88 88),(R (R Z4851 u39 39) u103 103),(R (R Z400 u80 80) u88 88),(R (R Z400 u80 80) u88 88)⟩,⟨Z1215,(R (R Z5740 u60 60) u124 124),Z1215,Z1215⟩,⟨Z2184,(R (R Z6779 u16 16) u80 80),Z2184,Z2184⟩,⟨Z2978,(R (R (R Z7430 u16 16) u80 80) u88 88),Z2978,Z2978⟩⟩,⟨⟨Z548,Z5098,Z548,Z548⟩,⟨Z1390,Z6058,Z1390,Z1390⟩,⟨(R u109 Z2323 109),(R (R Z6935 u16 16) u80 80),(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨(R Z3316 u124 124),Z7498,(R Z3316 u124 124),(R Z3316 u124 124)⟩⟩,⟨⟨(R Z746 u16 16),Z5252,(R Z746 u16 16),(R Z746 u16 16)⟩,⟨(R u29 Z1505 29),(R (R Z6316 u16 16) u80 80),(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u49 Z2527 49),(R Z7137 u104 104),(R u49 Z2527 49),(R u49 Z2527 49)⟩,⟨Z3596,(R (R Z7644 u88 88) u104 104),Z3596,Z3596⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p38107 ok38107)
