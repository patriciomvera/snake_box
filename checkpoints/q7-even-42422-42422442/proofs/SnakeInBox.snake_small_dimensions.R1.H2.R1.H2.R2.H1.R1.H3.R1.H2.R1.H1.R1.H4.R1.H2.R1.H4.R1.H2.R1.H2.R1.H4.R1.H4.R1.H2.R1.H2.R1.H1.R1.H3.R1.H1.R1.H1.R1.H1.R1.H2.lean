import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1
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
private def s26594 : Store4 := (node (node (node (node (node (node (lf 1161938600137375748) (lf 7526956208386795044880) (lf 1161938600137375748) (lf 1161938600137375748)) (node (lf 8191210140077751713934) (lf 105565330604086) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 4362592311) (lf 7674476113383164837896) (lf 4362592311) (lf 4362592311)) (node (lf 16577781959) (lf 135256305746036) (lf 16577781959) (lf 16577781959))) (node (node (lf 1155085) (lf 85772107743256) (lf 1155085) (lf 1155085)) (node (lf 90673421184014633310388236) (lf 698136016694919176) (lf 90673421184014633310388236) (lf 90673421184014633310388236)) (node (lf 7047012361) (lf 8781442887394336833544) (lf 7047012361) (lf 7047012361)) (node (lf 70926084186161) (lf 828759097049808944) (lf 70926084186161) (lf 70926084186161))) (node (node (lf 10035389090457605750792) (lf 9371765730346996776988) (lf 10035389090457605750792) (lf 10035389090457605750792)) (node (lf 132503030849709) (lf 747682760227078164) (lf 132503030849709) (lf 132503030849709)) (node (lf 134704470319301) (lf 8560226075896518934540) (lf 134704470319301) (lf 134704470319301)) (node (lf 16510779624) (lf 1044949471350030416) (lf 16510779624) (lf 16510779624))) (node (node (lf 100615582834835) (lf 9371864818334892130348) (lf 100615582834835) (lf 100615582834835)) (node (lf 7010591510958326464662) (lf 936839992360697894) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 14832738461) (lf 91270471270436) (lf 14832738461) (lf 14832738461)) (lf 3359023))) (node (node (node (lf 11074084997) (lf 86871082516496) (lf 11074084997) (lf 11074084997)) (node (lf 1368103) (lf 139650191573046) (lf 1368103) (lf 1368103)) (node (lf 17114325175) (lf 6051207670890045292552) (lf 17114325175) (lf 17114325175)) (node (lf 1941613) (lf 7231952429390097743908) (lf 1941613) (lf 1941613))) (node (node (lf 95117487743109) (lf 95667712540696) (lf 95117487743109) (lf 95117487743109)) (node (lf 8707709974640019669132) (lf 1130511267736879112) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 59928820162629) (lf 9002893888271801679880) (lf 59928820162629) (lf 59928820162629)) (node (lf 1085498367919587536) (lf 8707800048277673082928) (lf 1085498367919587536) (lf 1085498367919587536))) (node (node (lf 936845489248256136) (lf 139648446742556) (lf 936845489248256136) (lf 936845489248256136)) (node (lf 12282405043) (lf 1044920335768289302) (lf 12282405043) (lf 12282405043)) (node (lf 135804116164807) (lf 129751902421006) (lf 135804116164807) (lf 135804116164807)) (lf 1148555360443547838)) (node (node (lf 7896026202252887867526) (lf 7896026214343152943150) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 4362543129) (lf 1130531061630828592) (lf 4362543129) (lf 4362543129)) (node (lf 1843297) (lf 127554489745446) (lf 1843297) (lf 1843297)) (lf 3440961))) (node (node (node (lf 4765048839) (lf 7084360451406527102992) (lf 4765048839) (lf 4765048839)) (node (lf 7046832167) (lf 117661435084876) (lf 7046832167) (lf 7046832167)) (node (lf 869299194305118384) (lf 129751499767816) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 1080994217999302828) (lf 1098968477622763556) (lf 1080994217999302828) (lf 1080994217999302828))) (node (node (lf 17043571204107) (lf 112160387203096) (lf 17043571204107) (lf 17043571204107)) (node (lf 131403519221927) (lf 738675560435449868) (lf 131403519221927) (lf 131403519221927)) (node (lf 8707854109071898083468) (lf 8781695088973470040072) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 2007157) (lf 882806690624864312) (lf 2007157) (lf 2007157))) (node (node (lf 29139004465157) (lf 105563719991326) (lf 29139004465157) (lf 29139004465157)) (node (lf 134702322573461) (lf 16845946950) (lf 134702322573461) (lf 134702322573461)) (node (lf 794709) (lf 8560117990604973473806) (lf 794709) (lf 794709)) (lf 3514795)) (node (node (lf 828746454143238280) (lf 117659421818926) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 94905178124558540946620442) (lf 936856485035114564) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 1925351) (lf 114361557975096) (lf 1925351) (lf 1925351)) (lf 3195235))) (node (node (node (lf 139273) (lf 112159850332176) (lf 139273) (lf 139273)) (node (lf 3154485291) (lf 1835104) (lf 3154485291) (lf 3154485291)) (node (lf 1468229559387742214) (lf 6789149491433807593480) (lf 1468229559387742214) (lf 1468229559387742214)) (node (lf 1144046262788341934) (lf 8560181054193896308774) (lf 1144046262788341934) (lf 1144046262788341934))) (node (node (lf 783713206245908614) (lf 86871887822876) (lf 783713206245908614) (lf 783713206245908614)) (node (lf 3288719377) (lf 1130500273023090702) (lf 3288719377) (lf 3288719377)) (node (lf 123159329734800) (lf 129751768203276) (lf 123159329734800) (lf 123159329734800)) (node (lf 16577880279) (lf 8781713136357328388164) (lf 16577880279) (lf 16577880279))) (node (node (lf 117110136348821) (lf 8855220876281263800364) (lf 117110136348821) (lf 117110136348821)) (node (lf 31339772698647) (lf 828752501791981604) (lf 31339772698647) (lf 31339772698647)) (node (lf 1728667) (lf 108861718052886) (lf 1728667) (lf 1728667)) (lf 3490077)) (node (node (lf 85837127663780156267462668) (lf 9371810779537410097204) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 9224227824150015983770) (lf 1130534362313244752) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 16443547845) (lf 135253218738246) (lf 16443547845) (lf 16443547845)) (lf 3449251)))) (node (node (node (node (lf 1138823) (lf 83572547584016) (lf 1138823) (lf 1138823)) (node (lf 6778429477) (lf 112162400469046) (lf 6778429477) (lf 6778429477)) (node (lf 4228309039) (lf 6051171642093026263048) (lf 4228309039) (lf 4228309039)) (node (lf 860261) (lf 7305658340891777351716) (lf 860261) (lf 860261))) (node (node (lf 42333143965709) (lf 86871619387416) (lf 42333143965709) (lf 42333143965709)) (node (lf 97318390292621) (lf 10402988040) (lf 97318390292621) (lf 97318390292621)) (node (lf 860229) (lf 7305739390291907379208) (lf 860229) (lf 860229)) (node (lf 62129454063665) (lf 8707746005082144538672) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 114908697059469) (lf 112160655638556) (lf 114908697059469) (lf 114908697059469)) (node (lf 106114751766673) (lf 10403102742) (lf 106114751766673) (lf 106114751766673)) (node (lf 134704470204565) (lf 8707908114877520871436) (lf 134704470204565) (lf 134704470204565)) (node (lf 16510681272) (lf 1098992666878574672) (lf 16510681272) (lf 16510681272))) (node (node (lf 118208171548823) (lf 1409068) (lf 118208171548823) (lf 118208171548823)) (node (lf 9076653869361651826838) (lf 1130533259983028262) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 8523620447) (lf 108862657576996) (lf 8523620447) (lf 8523620447)) (lf 3391797))) (node (node (node (lf 13221601413) (lf 6641602564839673528336) (lf 13221601413) (lf 13221601413)) (node (lf 127005875364007) (lf 116561118134336) (lf 127005875364007) (lf 127005875364007)) (node (lf 9371810785588483047582) (lf 7674521149379438624776) (lf 9371810785588483047582) (lf 9371810785588483047582)) (node (lf 13429734148748914294828) (lf 828752499980042276) (lf 13429734148748914294828) (lf 13429734148748914294828))) (node (node (lf 112711552868493) (lf 98966247473176) (lf 112711552868493) (lf 112711552868493)) (node (lf 61026184060967) (lf 1044920334828765192) (lf 61026184060967) (lf 61026184060967)) (node (lf 114912724082885) (lf 8560181037701221892104) (lf 114912724082885) (lf 114912724082885)) (node (lf 1085498367650955440) (lf 8707908134668730171440) (lf 1085498367650955440) (lf 1085498367650955440))) (node (node (lf 10134659219) (lf 9371720695450234617886) (lf 10134659219) (lf 10134659219)) (node (lf 16308953267) (lf 1098963531296833558) (lf 16308953267) (lf 16308953267)) (node (lf 135804116066455) (lf 6125057700878335901710) (lf 135804116066455) (lf 135804116066455)) (lf 70927023743041)) (node (node (lf 13745439023113) (lf 105564793733166) (lf 13745439023113) (lf 13745439023113)) (node (lf 106115288719513) (lf 1107982275759226928) (lf 106115288719513) (lf 106115288719513)) (node (lf 123709958095056) (lf 101166881374256) (lf 123709958095056) (lf 123709958095056)) (lf 3260741))) (node (node (node (lf 13355786375) (lf 7084369458605781860368) (lf 13355786375) (lf 13355786375)) (node (lf 3825606693) (lf 116561923440716) (lf 3825606693) (lf 3825606693)) (node (lf 106115490054320) (lf 6125057697579801018376) (lf 106115490054320) (lf 106115490054320)) (node (lf 69826438291503) (lf 8560081975002093977638) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 9961448974183116652550) (lf 1245208) (lf 9961448974183116652550) (lf 9961448974183116652550)) (node (lf 7010555477762724118670) (lf 891797947766325260) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 5436448785) (lf 1062924287440945160) (lf 5436448785) (lf 5436448785)) (node (lf 16443662549) (lf 936849886153408568) (lf 16443662549) (lf 16443662549))) (node (node (lf 99516071190675) (lf 116558836432926) (lf 99516071190675) (lf 99516071190675)) (node (lf 134702591025317) (lf 15838961772) (lf 134702591025317) (lf 134702591025317)) (node (lf 1549291054145634328) (lf 8707908115977032499214) (lf 1549291054145634328) (lf 1549291054145634328)) (lf 3244303)) (node (node (lf 101165338640520) (lf 7896161322331974303790) (lf 101165338640520) (lf 101165338640520)) (node (lf 1548443) (lf 1130533261996294212) (lf 1548443) (lf 1548443)) (node (lf 1876069) (lf 12349079608) (lf 1876069) (lf 1876069)) (lf 3244397))) (node (node (node (lf 684626317392527492) (lf 131951059927056) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 15772000427) (lf 117661971955796) (lf 15772000427) (lf 15772000427)) (node (lf 15436669062) (lf 8560036922513145774088) (lf 15436669062) (lf 15436669062)) (node (lf 70926084202605) (lf 8707908129171172032550) (lf 70926084202605) (lf 70926084202605))) (node (node (lf 26939175854093) (lf 8855211860285916020764) (lf 26939175854093) (lf 26939175854093)) (node (lf 4362477613) (lf 1130512367651176462) (lf 4362477613) (lf 4362477613)) (node (lf 1080987069898653840) (lf 6494001588452941152268) (lf 1080987069898653840) (lf 1080987069898653840)) (node (lf 17114783927) (lf 936857582734803014) (lf 17114783927) (lf 17114783927))) (node (node (lf 7822230220957885309074) (lf 100067101294636) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 65424633159703) (lf 1044925283906158628) (lf 65424633159703) (lf 65424633159703)) (node (lf 1810525) (lf 6125057705276382412822) (lf 1810525) (lf 1810525)) (lf 3473695)) (node (node (lf 990895282651873428) (lf 9371864822732938641460) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 4362575901) (lf 1130533264412213352) (lf 4362575901) (lf 4362575901)) (node (lf 1892455) (lf 130855843250256) (lf 1892455) (lf 1892455)) (lf 3359103)))) (node (node (node (node (lf 1089541) (lf 6715317483540607893520) (lf 1089541) (lf 1089541)) (node (lf 99517413499013) (lf 1490998) (lf 99517413499013) (lf 99517413499013)) (node (lf 8523341871) (lf 7305550239107557474312) (lf 8523341871) (lf 8523341871)) (node (lf 131957033582820) (lf 747687706687225892) (lf 131957033582820) (lf 131957033582820))) (node (node (lf 42334217805837) (lf 6420241640352802766872) (lf 42334217805837) (lf 42334217805837)) (node (lf 130304007577765) (lf 747672307484549128) (lf 130304007577765) (lf 130304007577765)) (node (lf 663561) (lf 8781478916191355863048) (lf 663561) (lf 663561)) (node (lf 132507192107185) (lf 7674737344151785357360) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 97316510998665) (lf 9371864809538799108124) (lf 97316510998665) (lf 97316510998665)) (node (lf 864788446912544912) (lf 792718756635082774) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 1098995421161226388) (lf 6789077437138304417806) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 2056435) (lf 1071986462277091436) (lf 2056435) (lf 2056435))) (node (node (lf 100615985488019) (lf 123156845821996) (lf 100615985488019) (lf 100615985488019)) (node (lf 3825655861) (lf 1130537658029604902) (lf 3825655861) (lf 3825655861)) (node (lf 8523603999) (lf 130852890460196) (lf 8523603999) (lf 8523603999)) (lf 3473719))) (node (node (node (lf 7231862348606289805445) (lf 8855211853688846254096) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 126456052375686) (lf 1572928) (lf 126456052375686) (lf 126456052375686)) (node (lf 11806208975238779568176) (lf 90169080578056) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 132507057823949) (lf 8560181053094384680996) (lf 132507057823949) (lf 132507057823949))) (node (node (lf 112711552966797) (lf 7822239225953552613400) (lf 112711552966797) (lf 112711552966797)) (node (lf 91276186993368266130636814) (lf 1130534357481406472) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 114912724033677) (lf 9076689871766028861448) (lf 114912724033677) (lf 114912724033677)) (node (lf 7986896947) (lf 8781713125362212110384) (lf 7986896947) (lf 7986896947))) (node (node (lf 14161207443) (lf 95668115193886) (lf 14161207443) (lf 14161207443)) (node (lf 64325255864357) (lf 16845684774) (lf 64325255864357) (lf 64325255864357)) (node (lf 1108003719927611542) (lf 6494001589552452780046) (lf 1108003719927611542) (lf 1108003719927611542)) (lf 3187075)) (node (node (lf 1677893641) (lf 105564793733166) (lf 1677893641) (lf 1677893641)) (node (lf 12953526453) (lf 1130512370469748792) (lf 12953526453) (lf 12953526453)) (node (lf 15101313232) (lf 127555160834096) (lf 15101313232) (lf 15101313232)) (lf 3277145))) (node (node (node (lf 11208417415) (lf 100065222246416) (lf 11208417415) (lf 11208417415)) (node (lf 7046897701) (lf 139651667968076) (lf 7046897701) (lf 7046897701)) (node (lf 125908377247941) (lf 7305649318299359805448) (lf 125908377247941) (lf 125908377247941)) (node (lf 140203907735783) (lf 7305739406784581795878) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 96216999387271) (lf 117657945423896) (lf 96216999387271) (lf 96216999387271)) (node (lf 8781505959783715618958) (lf 1062934733606715404) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 6510223377) (lf 9076473701182937939980) (lf 6510223377) (lf 6510223377)) (node (lf 16443416757) (lf 8560181070686570725444) (lf 16443416757) (lf 16443416757))) (node (node (lf 86321931657349) (lf 139648580960286) (lf 86321931657349) (lf 86321931657349)) (node (lf 9002857885867424759972) (lf 1048603) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 2056413) (lf 114359142055956) (lf 2056413) (lf 2056413)) (lf 3178773)) (node (node (lf 1286299) (lf 123156980039726) (lf 1286299) (lf 1286299)) (node (lf 1564827) (lf 1130531063107223622) (lf 1564827) (lf 1564827)) (node (lf 7852564517) (lf 129755526299716) (lf 7852564517) (lf 7852564517)) (lf 3375473))) (node (node (node (lf 83572548509830) (lf 117657408552976) (lf 83572548509830) (lf 83572548509830)) (node (lf 1053937981860438154) (lf 9371954913417183887446) (lf 1053937981860438154) (lf 1053937981860438154)) (node (lf 581701) (lf 9076545756577952743432) (lf 581701) (lf 581701)) (node (lf 62129856913489) (lf 8781713119864653971494) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 44533509398543) (lf 95667980976156) (lf 44533509398543) (lf 44533509398543)) (node (lf 62126769446957) (lf 1130531059349127182) (lf 62126769446957) (lf 62126769446957)) (node (lf 16309215443) (lf 8560081960708442816524) (lf 16309215443) (lf 16309215443)) (node (lf 140204310421719) (lf 1044943973791891526) (lf 140204310421719) (lf 140204310421719))) (node (node (lf 1237015) (lf 7822284272944942678060) (lf 1237015) (lf 1237015)) (node (lf 93696104730988573316399126) (lf 792724804284579878) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 6241820749) (lf 8560036930209727168534) (lf 6241820749) (lf 6241820749)) (lf 3260709)) (node (node (lf 10551816850382935736334) (lf 1474612) (lf 10551816850382935736334) (lf 10551816850382935736334)) (node (lf 12953559221) (lf 1108013062084804712) (lf 12953559221) (lf 12953559221)) (node (lf 6912794663) (lf 130857453863016) (lf 6912794663) (lf 6912794663)) (lf 3473791)))) (node (node (node (node (lf 4630683653) (lf 9371648630159615164432) (lf 4630683653) (lf 4630683653)) (node (lf 125356406571173) (lf 117659958689846) (lf 125356406571173) (lf 125356406571173)) (node (lf 12953575583) (lf 7305577260705321746440) (lf 12953575583) (lf 12953575583)) (node (lf 15906726059) (lf 8560081973902582349860) (lf 15906726059) (lf 15906726059))) (node (node (lf 112709673787531) (lf 7895981166252251250712) (lf 112709673787531) (lf 112709673787531)) (node (lf 6936768500368374268044) (lf 1130500272620437512) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 13758980235) (lf 7674728314962298044424) (lf 13758980235) (lf 13758980235)) (node (lf 132507057856721) (lf 9002902917461288992816) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 792713258540826760) (lf 139648446742556) (lf 792713258540826760) (lf 792713258540826760)) (node (lf 1080969475564880016) (lf 1130511268676403222) (lf 1080969475564880016) (lf 1080969475564880016)) (node (lf 7986667591) (lf 107761669537806) (lf 7986667591) (lf 7986667591)) (lf 115457138711704186097745982)) (node (node (lf 118209782210711) (lf 9371756733043346669614) (lf 118209782210711) (lf 118209782210711)) (node (lf 3825655833) (lf 891809493645049904) (lf 3825655833) (lf 3825655833)) (node (lf 17114587351) (lf 101166210285606) (lf 17114587351) (lf 17114587351)) (lf 3506491))) (node (node (node (lf 4764803079) (lf 95667175669776) (lf 4764803079) (lf 4764803079)) (node (lf 2617548809) (lf 123158187999296) (lf 2617548809) (lf 2617548809)) (node (lf 11806492703664705568816) (lf 107761266884616) (lf 11806492703664705568816) (lf 11806492703664705568816)) (node (lf 1080994218402152652) (lf 9003056033251550101540) (lf 1080994218402152652) (lf 1080994218402152652))) (node (node (lf 7527046286980976582794) (lf 105563317338136) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 91277957943850287122137102) (lf 1130538755527983112) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 8117504253868195217548) (lf 8781587002582412951560) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 16577880275) (lf 7305793459875714990136) (lf 16577880275) (lf 16577880275))) (node (node (lf 46731190509587) (lf 8855256897381701435422) (lf 46731190509587) (lf 46731190509587)) (node (lf 93091568025198314593337364) (lf 12349300792) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 712789) (lf 7231916388498450808846) (lf 712789) (lf 712789)) (lf 3260675)) (node (node (lf 84122774184073) (lf 8855355985369596788782) (lf 84122774184073) (lf 84122774184073)) (node (lf 516157) (lf 1071957876786708536) (lf 516157) (lf 516157)) (node (lf 1594336947366314084) (lf 135251742343216) (lf 1594336947366314084) (lf 1594336947366314084)) (lf 3490145))) (node (node (node (lf 1122313) (lf 105562780467216) (lf 1122313) (lf 1122313)) (node (lf 7046832137) (lf 131955757547606) (lf 7046832137) (lf 7046832137)) (node (lf 125358017388676) (lf 9002749773083725561864) (lf 125358017388676) (lf 125358017388676)) (node (lf 140203773452463) (lf 828753599491670054) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 6420178585566483398790) (lf 6346391615862070296604) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 35737416622125) (lf 16845488142) (lf 35737416622125) (lf 35737416622125)) (node (lf 123709085556881) (lf 101164465455116) (lf 123709085556881) (lf 123709085556881)) (node (lf 69826975260727) (lf 8560226106682844512324) (lf 69826975260727) (lf 69826975260727))) (node (node (lf 117108257235077) (lf 139648580960286) (lf 117108257235077) (lf 117108257235077)) (node (lf 9002857885867424645268) (lf 747687708499165220) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 2056415) (lf 7674674278363839266836) (lf 2056415) (lf 2056415)) (lf 3375389)) (node (node (lf 1286173) (lf 7527091336166825705524) (lf 1286173) (lf 1286173)) (node (lf 2056371) (lf 1130538759688732742) (lf 2056371) (lf 2056371)) (node (lf 15638241445) (lf 114362497499206) (lf 15638241445) (lf 15638241445)) (lf 3277173))) (node (node (node (lf 13624254603) (lf 5829873772398985314328) (lf 13624254603) (lf 13624254603)) (node (lf 59926672416805) (lf 139653010145376) (lf 59926672416805) (lf 59926672416805)) (node (lf 7047094343) (lf 7305703361494888349704) (lf 7047094343) (lf 7047094343)) (node (lf 70926084186217) (lf 7674674293757002055728) (lf 70926084186217) (lf 70926084186217))) (node (node (lf 44533509398537) (lf 98966515908636) (lf 44533509398537) (lf 44533509398537)) (node (lf 7583703057) (lf 1130538755930636302) (lf 7583703057) (lf 7583703057)) (node (lf 7852433477) (lf 828739305840508940) (lf 7852433477) (lf 7852433477)) (node (lf 16577896681) (lf 1098987169320435782) (lf 16577896681) (lf 16577896681))) (node (node (lf 30238650327059) (lf 7822338316140471222316) (lf 30238650327059) (lf 30238650327059)) (node (lf 135802102669479) (lf 882796796832153638) (lf 135802102669479) (lf 135802102669479)) (node (lf 15101305037) (lf 8560226081394077073430) (lf 15101305037) (lf 15101305037)) (lf 3326247)) (node (node (lf 855771350710796430) (lf 123157382692916) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 12685058205) (lf 6124949611188743929864) (lf 12685058205) (lf 12685058205)) (node (lf 15638257831) (lf 135255768875116) (lf 15638257831) (lf 15638257831)) (lf 6346364587667236257808))))) (node (node (node (node (node (lf 1106053) (lf 83572547584016) (lf 1106053) (lf 1106053)) (node (lf 1351717) (lf 9371810780636921724982) (lf 1351717) (lf 1351717)) (node (lf 4362592303) (lf 8559919828922833928200) (lf 4362592303) (lf 4362592303)) (node (lf 16577781927) (lf 16509829238) (lf 16577781927) (lf 16577781927))) (node (node (lf 24740957888523) (lf 85772107743256) (lf 24740957888523) (lf 24740957888523)) (node (lf 90673421238059478307651596) (lf 1130481580922486792) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 663621) (lf 9002803816279254106120) (lf 663621) (lf 663621)) (node (lf 62129722499121) (lf 7305793455477668479024) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 10035389090457605734408) (lf 105563585773596) (lf 10035389090457605734408) (lf 10035389090457605734408)) (node (lf 106114751783057) (lf 891797948303196180) (lf 106114751783057) (lf 106114751783057)) (node (lf 117112149942421) (lf 8707800028486463782924) (lf 117112149942421) (lf 117112149942421)) (node (lf 135256306679992) (lf 8781713142954398154832) (lf 135256306679992) (lf 135256306679992))) (node (node (lf 118207768879251) (lf 116559775957036) (lf 118207768879251) (lf 118207768879251)) (node (lf 9076653869361651925158) (lf 1130517866820010022) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1008927826794610844) (lf 96768029491236) (lf 1008927826794610844) (lf 1008927826794610844)) (lf 3408175))) (node (node (node (lf 13221568645) (lf 86871082516496) (lf 13221568645) (lf 13221568645)) (node (lf 3691372583) (lf 112163071557696) (lf 3691372583) (lf 3691372583)) (node (lf 12819226783) (lf 6124994647185017716744) (lf 12819226783) (lf 12819226783)) (node (lf 62129722466349) (lf 7305739405685070168100) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 112709673787525) (lf 7822203197156533583896) (lf 112709673787525) (lf 112709673787525)) (node (lf 8707709976289488437388) (lf 891797947497889800) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 44535388872717) (lf 9076680864566774104072) (lf 44535388872717) (lf 44535388872717)) (node (lf 1085498367919587504) (lf 8781587024572645507120) (lf 1085498367919587504) (lf 1085498367919587504))) (node (node (lf 936845489248239752) (lf 7527046288075924013086) (lf 936845489248239752) (lf 936845489248239752)) (node (lf 12148170899) (lf 1130531059885998102) (lf 12148170899) (lf 12148170899)) (node (lf 118211661586583) (lf 130851414065166) (lf 118211661586583) (lf 118211661586583)) (lf 1148555359906676926)) (node (node (lf 7896026205551489900678) (lf 8855256906177794457646) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 106115288719541) (lf 1071953478740197424) (lf 106115288719541) (lf 106115288719541)) (node (lf 8657838173) (lf 130853024677926) (lf 8657838173) (lf 8657838173)) (lf 3473729))) (node (node (node (lf 9597689991) (lf 7822230214356251344912) (lf 9597689991) (lf 9597689991)) (node (lf 3825524745) (lf 131955086458956) (lf 3825524745) (lf 3825524745)) (node (lf 106115624304824) (lf 130851011411976) (lf 106115624304824) (lf 106115624304824)) (node (lf 1957999) (lf 6789194543922755797030) (lf 1957999) (lf 1957999))) (node (node (lf 17043571204103) (lf 9371864807339775852568) (lf 17043571204103) (lf 17043571204103)) (node (lf 131403519221903) (lf 747682759690207244) (lf 131403519221903) (lf 131403519221903)) (node (lf 1712209) (lf 9003056017858387312648) (lf 1712209) (lf 1712209)) (node (lf 1675403390463148084) (lf 9002902921859335503928) (lf 1675403390463148084) (lf 1675403390463148084))) (node (node (lf 46732801187861) (lf 112160789856286) (lf 46732801187861) (lf 46732801187861)) (node (lf 103916265447589) (lf 13959913552) (lf 103916265447589) (lf 103916265447589)) (node (lf 6510256153) (lf 8560226076996030562318) (lf 6510256153) (lf 6510256153)) (lf 3547567)) (node (node (lf 84122707067016) (lf 131953073193006) (lf 84122707067016) (lf 84122707067016)) (node (lf 1564861) (lf 1130517868833275972) (lf 1564861) (lf 1564861)) (node (lf 1990887) (lf 127555697705016) (lf 1990887) (lf 1990887)) (lf 3228003))) (node (node (node (lf 204809) (lf 9371864802941729341456) (lf 204809) (lf 204809)) (node (lf 7181017131) (lf 1966192) (lf 7181017131) (lf 7181017131)) (node (lf 127008023044231) (lf 7231871349203642138632) (lf 127008023044231) (lf 127008023044231)) (node (lf 1144045712696983726) (lf 891803994274971686) (lf 1144045712696983726) (lf 1144045712696983726))) (node (node (lf 783713206178758790) (lf 9371657643955939688476) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 7583703087) (lf 1130504671069667342) (lf 7583703087) (lf 7583703087)) (node (lf 131955422757008) (lf 135249326424076) (lf 131955422757008) (lf 131955422757008)) (node (lf 16577880247) (lf 1062957272789778500) (lf 16577880247) (lf 16577880247))) (node (node (lf 117110136283269) (lf 95669054717996) (lf 117110136283269) (lf 117110136283269)) (node (lf 65424767508519) (lf 882795697320525860) (lf 65424767508519) (lf 65424767508519)) (node (lf 2056395) (lf 127553416003606) (lf 2056395) (lf 2056395)) (lf 3359007)) (node (node (lf 103914386137229) (lf 112162266251316) (lf 103914386137229) (lf 103914386137229)) (node (lf 1548349) (lf 1130538760359821392) (lf 1548349) (lf 1548349)) (node (lf 16443547813) (lf 13288603718) (lf 16443547813) (lf 16443547813)) (lf 3187075)))) (node (node (node (node (lf 1204359) (lf 9371630615761105649680) (lf 1204359) (lf 1204359)) (node (lf 29140078338053) (lf 9371864823832450269238) (lf 29140078338053) (lf 29140078338053)) (node (lf 4228309023) (lf 6124958618387998687240) (lf 4228309023) (lf 4228309023)) (node (lf 925801) (lf 8560036937906308562980) (lf 925801) (lf 925801))) (node (node (lf 42334217707533) (lf 7822131139562495524888) (lf 42334217707533) (lf 42334217707533)) (node (lf 130303739125925) (lf 16845438984) (lf 130303739125925) (lf 130303739125925)) (node (lf 565257) (lf 7674674271766769500168) (lf 565257) (lf 565257)) (node (lf 111225898279995991998988336) (lf 8781532981377116962864) (lf 111225898279995991998988336) (lf 111225898279995991998988336))) (node (node (lf 97316511015049) (lf 7822338307344378200092) (lf 97316511015049) (lf 97316511015049)) (node (lf 132504104607917) (lf 738675561106538518) (lf 132504104607917) (lf 132504104607917)) (node (lf 1098999269653364932) (lf 8781713105571002810380) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 16376463544) (lf 8781713156148537688168) (lf 16376463544) (lf 16376463544))) (node (node (lf 100615582834823) (lf 139649520484396) (lf 100615582834823) (lf 100615582834823)) (node (lf 9076653868811560468630) (lf 1071947981182058534) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 6510338079) (lf 114360215797796) (lf 6510338079) (lf 6510338079)) (lf 3424565))) (node (node (node (lf 11074183301) (lf 7084324422609508073488) (lf 11074183301) (lf 11074183301)) (node (lf 100067236438150) (lf 117660629778496) (lf 100067236438150) (lf 100067236438150)) (node (lf 1581121) (lf 8559964864919107715080) (lf 1581121) (lf 1581121)) (node (lf 132507057873101) (lf 7305793448880598712356) (lf 132507057873101) (lf 132507057873101))) (node (node (lf 95118293049477) (lf 9371756720948718764056) (lf 95118293049477) (lf 95118293049477)) (node (lf 61026184060943) (lf 1130531058946473992) (lf 61026184060943) (lf 61026184060943)) (node (lf 130305886871749) (lf 8707754990291166740488) (lf 130305886871749) (lf 130305886871749)) (node (lf 1085497268139327664) (lf 8781695110963702595632) (lf 1085497268139327664) (lf 1085497268139327664))) (node (node (lf 12013707411) (lf 7084333437505344225310) (lf 12013707411) (lf 12013707411)) (node (lf 1089971177462849682) (lf 1107970730551590934) (lf 1089971177462849682) (lf 1089971177462849682)) (node (lf 1108007568553951430) (lf 6493992582353198022670) (lf 1108007568553951430) (lf 1108007568553951430)) (lf 70927023611969)) (node (node (lf 1677910037) (lf 7822284274044454305838) (lf 1677910037) (lf 1677910037)) (node (lf 12953526455) (lf 96767426166832) (lf 12953526455) (lf 12953526455)) (node (lf 123709958095056) (lf 107763951239216) (lf 123709958095056) (lf 123709958095056)) (lf 3293509))) (node (node (node (lf 10134610055) (lf 7527091316375616405520) (lf 10134610055) (lf 10134610055)) (node (lf 3288637449) (lf 117661435084876) (lf 3288637449) (lf 3288637449)) (node (lf 1613893) (lf 6493992579054663139336) (lf 1613893) (lf 1613893)) (node (lf 13503521126143666995246) (lf 8707655927592038826022) (lf 13503521126143666995246) (lf 13503521126143666995246))) (node (node (lf 87420906365067) (lf 139648178307096) (lf 87420906365067) (lf 87420906365067)) (node (lf 8781505959783715651750) (lf 1130512367516958732) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 62128917192781) (lf 1071931486695702536) (lf 62128917192781) (lf 62128917192781)) (node (lf 16443662517) (lf 8707908139066776682552) (lf 16443662517) (lf 16443662517))) (node (node (lf 117108257235091) (lf 117658348077086) (lf 117108257235091) (lf 117108257235091)) (node (lf 134702859460757) (lf 15973179502) (lf 134702859460757) (lf 134702859460757)) (node (lf 1827037) (lf 82473304375316) (lf 1827037) (lf 1827037)) (lf 3375377)) (node (node (lf 101165338624136) (lf 116559910174766) (lf 101165338624136) (lf 101165338624136)) (node (lf 2056381) (lf 936857584546742342) (lf 2056381) (lf 2056381)) (node (lf 7852597349) (lf 108864805060676) (lf 7852597349) (lf 7852597349)) (lf 3260781))) (node (node (node (lf 684626317392527492) (lf 1179664) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 11745452171) (lf 123159530176596) (lf 11745452171) (lf 11745452171)) (node (lf 126458200121478) (lf 8707610875103090622472) (lf 126458200121478) (lf 126458200121478)) (node (lf 62129856946257) (lf 8781695105466144456742) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 44531361898509) (lf 94568469331996) (lf 44531361898509) (lf 44531361898509)) (node (lf 3288702993) (lf 936833944174329870) (lf 3288702993) (lf 3288702993)) (node (lf 14430150867) (lf 6789149493632830849036) (lf 14430150867) (lf 14430150867)) (node (lf 16577781975) (lf 8707908146763358076998) (lf 16577781975) (lf 16577781975))) (node (node (lf 7822230218758660702340) (lf 100067101294636) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 93694038668630720082395158) (lf 1062939682415673380) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 6510321749) (lf 7305649325995941199894) (lf 6510321749) (lf 6510321749)) (lf 3490079)) (node (node (lf 990895282651873420) (lf 116560312827956) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 4094074925) (lf 1071984265065775208) (lf 4094074925) (lf 4094074925)) (node (lf 7986864231) (lf 134154378182736) (lf 7986864231) (lf 7986864231)) (lf 3383707)))) (node (node (node (node (lf 872488965) (lf 85771570872336) (lf 872488965) (lf 872488965)) (node (lf 125906229502117) (lf 139650191573046) (lf 125906229502117) (lf 125906229502117)) (node (lf 8523341855) (lf 7674485120582419595272) (lf 8523341855) (lf 8523341855)) (node (lf 1925227) (lf 6789194542823244169252) (lf 1925227) (lf 1925227))) (node (node (lf 81000834017446539126980612) (lf 6715389545532692463640) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 103915728511117) (lf 747682759421771784) (lf 103915728511117) (lf 103915728511117)) (node (lf 7047094281) (lf 9002839845076273135624) (lf 7047094281) (lf 7047094281)) (node (lf 132507192074449) (lf 8560181059691454447664) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 114908697043081) (lf 116558702215196) (lf 114908697043081) (lf 114908697043081)) (node (lf 1080969475564880044) (lf 1130500273559961622) (lf 1080969475564880044) (lf 1080969475564880044)) (node (lf 9003002017000365523092) (lf 7305586271203111387150) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 2056427) (lf 1099008060041363564) (lf 2056427) (lf 2056427))) (node (node (lf 118208171532435) (lf 131952938975276) (lf 118208171532435) (lf 118208171532435)) (node (lf 31339772813337) (lf 1130538757541249062) (lf 31339772813337) (lf 31339772813337)) (node (lf 15101321431) (lf 135250937036836) (lf 15101321431) (lf 15101321431)) (lf 3359035))) (node (node (node (lf 1105927) (lf 94567664025616) (lf 1105927) (lf 1105927)) (node (lf 1035927981531652230) (lf 139650862661696) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 96718788228421268288241712) (lf 91268592222216) (lf 96718788228421268288241712) (lf 96718788228421268288241712)) (node (lf 132507057823917) (lf 9076689887159191650340) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 6346382602072256233604) (lf 7896026202248525037592) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 91277957943850287122169894) (lf 1098963530357309448) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 130306960629957) (lf 891787501600555016) (lf 130306960629957) (lf 130306960629957)) (node (lf 16577896691) (lf 1062946277673500720) (lf 16577896691) (lf 16577896691))) (node (node (lf 7748434236364146507923) (lf 98966650126366) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 64324987297813) (lf 11811553307) (lf 64324987297813) (lf 64324987297813)) (node (lf 1108007568553853078) (lf 6789149494732342476814) (lf 1108007568553853078) (lf 1108007568553853078)) (lf 3195139)) (node (node (lf 3825410069) (lf 9371810776238875213870) (lf 3825410069) (lf 3825410069)) (node (lf 12416622745) (lf 1130517868027969592) (lf 12416622745) (lf 12416622745)) (node (lf 15101296848) (lf 129754184122416) (lf 15101296848) (lf 15101296848)) (lf 3318163))) (node (node (node (lf 13355901063) (lf 105562780467216) (lf 13355901063) (lf 13355901063)) (node (lf 7046733833) (lf 131955623329876) (lf 7046733833) (lf 7046733833)) (node (lf 117111747289221) (lf 8560027915313891016712) (lf 117111747289221) (lf 117111747289221)) (node (lf 132507192058031) (lf 8560118003799113007142) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 96217938927759) (lf 123155503644696) (lf 96217938927759) (lf 96217938927759)) (node (lf 8781505959233624260750) (lf 698140415144149006) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 7583965201) (lf 90169349013516) (lf 7583965201) (lf 7583965201)) (node (lf 134705544077493) (lf 8707755023276515573828) (lf 134705544077493) (lf 134705544077493))) (node (node (lf 99516339658901) (lf 116558836432926) (lf 99516339658901) (lf 99516339658901)) (node (lf 9002857885867424759956) (lf 1269888) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 1810587) (lf 135249863294996) (lf 1810587) (lf 1810587)) (lf 3277077)) (node (node (lf 1302683) (lf 131953073193006) (lf 1302683) (lf 1302683)) (node (lf 2056383) (lf 1071965573368102982) (lf 2056383) (lf 2056383)) (node (lf 15906709733) (lf 130855037943876) (lf 15906709733) (lf 15906709733)) (lf 3482023))) (node (node (node (lf 83572548509828) (lf 123154966773776) (lf 83572548509828) (lf 83572548509828)) (node (lf 1417261) (lf 131955757547606) (lf 1417261) (lf 1417261)) (node (lf 7047012421) (lf 747672313524437000) (lf 7047012421) (lf 7047012421)) (node (lf 62129856913457) (lf 1071947979370119206) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 26939175837705) (lf 95667980976156) (lf 26939175837705) (lf 26939175837705)) (node (lf 62125695672337) (lf 1071941932995690510) (lf 62125695672337) (lf 62125695672337)) (node (lf 14430134419) (lf 9002803818478277361676) (lf 14430134419) (lf 14430134419)) (node (lf 140204310323415) (lf 8781713137456840015942) (lf 140204310323415) (lf 140204310323415))) (node (node (lf 30238650343447) (lf 8855301941074556616748) (lf 30238650343447) (lf 30238650343447)) (node (lf 101717107957927) (lf 1130500274633703462) (lf 101717107957927) (lf 101717107957927)) (node (lf 6241820701) (lf 7305703369191469744150) (lf 6241820701) (lf 6241820701)) (lf 3309861)) (node (node (lf 10551960982613777399830) (lf 139650057355316) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 12953559213) (lf 1130538761970434152) (lf 12953559213) (lf 12953559213)) (node (lf 16040927463) (lf 135255500439656) (lf 16040927463) (lf 16040927463)) (lf 3506559)))) (node (node (node (node (lf 4630814725) (lf 6420178585559972954128) (lf 4630814725) (lf 4630814725)) (node (lf 125355869642884) (lf 123157516910646) (lf 125355869642884) (lf 125355869642884)) (node (lf 17114341567) (lf 7674512142180183867400) (lf 17114341567) (lf 17114341567)) (node (lf 16040943819) (lf 8707655926492527198244) (lf 16040943819) (lf 16040943819))) (node (node (lf 95118293049483) (lf 94568200896536) (lf 95118293049483) (lf 95118293049483)) (node (lf 8707709976289488486564) (lf 828747552714588168) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 15772246155) (lf 8560172030501967134728) (lf 15772246155) (lf 15772246155)) (node (lf 132507057856689) (lf 9076689893756261417008) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 936828446616682632) (lf 116558702215196) (lf 936828446616682632) (lf 936828446616682632)) (node (lf 1080969475564863632) (lf 891797948437413910) (lf 1080969475564863632) (lf 1080969475564863632)) (node (lf 5839052823) (lf 108861181181966) (lf 5839052823) (lf 5839052823)) (lf 115457101795695841518534718)) (node (node (lf 6715326495144419672198) (lf 7084369475098456277038) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 4362543157) (lf 1130512369932877872) (lf 4362543157) (lf 4362543157)) (node (lf 14967038111) (lf 107763280150566) (lf 14967038111) (lf 14967038111)) (lf 3350935))) (node (node (node (lf 1543626759) (lf 8855220860888101011472) (lf 1543626759) (lf 1543626759)) (node (lf 7046750245) (lf 131954281152576) (lf 7046750245) (lf 7046750245)) (node (lf 11806492703664571351088) (lf 108860778528776) (lf 11806492703664571351088) (lf 11806492703664571351088)) (node (lf 1080994218402152620) (lf 9076843009546522525732) (lf 1080994218402152620) (lf 1080994218402152620))) (node (node (lf 7527046286980775231620) (lf 105563317338136) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 97318524510375) (lf 85221279006728) (lf 97318524510375) (lf 97318524510375)) (node (lf 8707800064226900869260) (lf 9076734907762302648328) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 16577880243) (lf 7674728341350577111096) (lf 16577880243) (lf 16577880243))) (node (node (lf 29139004497941) (lf 100066161770526) (lf 29139004497941) (lf 29139004497941)) (node (lf 101716973740197) (lf 13154607172) (lf 101716973740197) (lf 101716973740197)) (node (lf 794711) (lf 7305703364793423233038) (lf 794711) (lf 794711)) (lf 3293443)) (node (node (lf 101715094462613) (lf 112161863598126) (lf 101715094462613) (lf 101715094462613)) (node (lf 499755) (lf 1130534360702631992) (lf 499755) (lf 499755)) (node (lf 1892581) (lf 11812208688) (lf 1892581) (lf 1892581)) (lf 3514795))) (node (node (node (lf 73733) (lf 112159850332176) (lf 73733) (lf 73733)) (node (lf 7046897673) (lf 1753174) (lf 7046897673) (lf 7046897673)) (node (lf 125358554259588) (lf 9076536749378697986056) (lf 125358554259588) (lf 125358554259588)) (node (lf 1144046262788374758) (lf 8707745999584586399782) (lf 1144046262788374758) (lf 1144046262788374758))) (node (node (lf 711647915559436422) (lf 6641539521041959993372) (lf 711647915559436422) (lf 711647915559436422)) (node (lf 26941189365777) (lf 747682759824424974) (lf 26941189365777) (lf 26941189365777)) (node (lf 132505178579089) (lf 108861046964236) (lf 132505178579089) (lf 132505178579089)) (node (lf 69826975031351) (lf 936856483223175236) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 117110136316053) (lf 7084333445201925619756) (lf 117110136316053) (lf 117110136316053)) (node (lf 1499191) (lf 1130494776941264932) (lf 1499191) (lf 1499191)) (node (lf 1826971) (lf 8707908119275567382548) (lf 1826971) (lf 1826971)) (lf 3391773)) (node (node (lf 10478020865789331144716) (lf 100067638165556) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 1400987) (lf 1044949473161969744) (lf 1400987) (lf 1400987)) (node (lf 16443613413) (lf 127556637229126) (lf 16443613413) (lf 16443613413)) (lf 3309941))) (node (node (node (lf 11476787339) (lf 6346382606463792283672) (lf 11476787339) (lf 11476787339)) (node (lf 59926672416781) (lf 139654083887216) (lf 59926672416781) (lf 59926672416781)) (node (lf 5436399625) (lf 7674638242969750470664) (lf 5436399625) (lf 5436399625)) (node (lf 62129722695761) (lf 8560118009296671146032) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 10035244958226898321416) (lf 9371756723147742019612) (lf 10035244958226898321416) (lf 10035244958226898321416)) (node (lf 62126769446929) (lf 698140415546802196) (lf 62126769446929) (lf 62126769446929)) (node (lf 5704818709) (lf 7674728317161321299980) (lf 5704818709) (lf 5704818709)) (node (lf 16577896633) (lf 8707908152260916215888) (lf 16577896633) (lf 16577896633))) (node (node (lf 47832447049751) (lf 7896125292435443646508) (lf 47832447049751) (lf 47832447049751)) (node (lf 135802102669463) (lf 1130511269750145062) (lf 135802102669463) (lf 135802102669463)) (node (lf 15101304989) (lf 936831194455736342) (lf 15101304989) (lf 15101304989)) (lf 3408169)) (node (node (lf 999886538786652302) (lf 131953475846196) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 12684992669) (lf 6789032397843495747592) (lf 12684992669) (lf 12684992669)) (node (lf 16577847527) (lf 15838740588) (lf 16577847527) (lf 16577847527)) (lf 6641512492847125954576))))) (node (node (node (node (node (lf 1138821) (lf 7822104113566684741648) (lf 1138821) (lf 1138821)) (node (lf 3557138469) (lf 112162400469046) (lf 3557138469) (lf 3557138469)) (node (lf 4362592287) (lf 630578723212591112) (lf 4362592287) (lf 4362592287)) (node (lf 15503777959) (lf 6494001601647080685604) (lf 15503777959) (lf 15503777959))) (node (node (lf 42333143932939) (lf 9371648634557661675544) (lf 42333143932939) (lf 42333143932939)) (node (lf 90673421238059478307602444) (lf 698139315229851656) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 7047094341) (lf 792708309798223880) (lf 7047094341) (lf 7047094341)) (node (lf 70926084153425) (lf 7674728336952530599984) (lf 70926084153425) (lf 70926084153425))) (node (node (lf 79724190736521) (lf 105563585773596) (lf 79724190736521) (lf 79724190736521)) (node (lf 132504104607919) (lf 1130512368053829652) (lf 132504104607919) (lf 132504104607919)) (node (lf 134705007206597) (lf 9076734909961325903884) (lf 134705007206597) (lf 134705007206597)) (node (lf 16510779576) (lf 1062963869859545168) (lf 16510779576) (lf 16510779576))) (node (node (lf 87421443301511) (lf 117659287601196) (lf 87421443301511) (lf 87421443301511)) (node (lf 9076653869361651925142) (lf 1044926383417786406) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1826911) (lf 101166076067876) (lf 1826911) (lf 1826911)) (lf 3457327))) (node (node (node (lf 10000375941) (lf 9371657637358869921808) (lf 10000375941) (lf 10000375941)) (node (lf 10847144912193109417990) (lf 112163071557696) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 17114325167) (lf 7231799291609604079624) (lf 17114325167) (lf 17114325167)) (node (lf 110016382146554406048989228) (lf 8560118002699601379364) (lf 110016382146554406048989228) (lf 110016382146554406048989228))) (node (node (lf 95118293082253) (lf 95667712540696) (lf 95118293082253) (lf 95118293082253)) (node (lf 1433647) (lf 936833943771676680) (lf 1433647) (lf 1433647)) (node (lf 59928820162573) (lf 882780302345797640) (lf 59928820162573) (lf 59928820162573)) (node (lf 8892402629997261095088) (lf 9002947953457562779696) (lf 8892402629997261095088) (lf 8892402629997261095088))) (node (node (lf 1204243) (lf 94568603549726) (lf 1204243) (lf 1204243)) (node (lf 16308936883) (lf 1071941933532561430) (lf 16308936883) (lf 16308936883)) (node (lf 135804653068487) (lf 135249460641806) (lf 135804653068487) (lf 135804653068487)) (lf 9408965512754617893054)) (node (node (lf 7896026205551422750854) (lf 100067235512366) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 101717107974297) (lf 1130534360165761072) (lf 101717107974297) (lf 101717107974297)) (node (lf 8657838161) (lf 135251071254566) (lf 8657838161) (lf 8657838161)) (lf 3506497))) (node (node (node (lf 10134560903) (lf 98965710602256) (lf 10134560903) (lf 10134560903)) (node (lf 7046897703) (lf 1671244) (lf 7046897703) (lf 7046897703)) (node (lf 106115624304816) (lf 135249057988616) (lf 106115624304816) (lf 106115624304816)) (node (lf 69826572574767) (lf 7231916401692590342182) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 25840603766799) (lf 116558433779736) (lf 25840603766799) (lf 25840603766799)) (node (lf 131403384971407) (lf 828747552983023628) (lf 131403384971407) (lf 131403384971407)) (node (lf 6510223437) (lf 9076842994153359736840) (lf 6510223437) (lf 6510223437)) (node (lf 13724904574675183108148) (lf 891813889879621688) (lf 13724904574675183108148) (lf 13724904574675183108148))) (node (node (lf 83418980840614172431630340) (lf 112160789856286) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 103916265447573) (lf 15570526312) (lf 103916265447573) (lf 103916265447573)) (node (lf 696345) (lf 9076734911060837531662) (lf 696345) (lf 696345)) (lf 3178765)) (node (node (lf 101165338640532) (lf 1425454) (lf 101165338640532) (lf 101165338640532)) (node (lf 1548467) (lf 1044942876092203076) (lf 1548467) (lf 1548467)) (node (lf 1990891) (lf 129754720993336) (lf 1990891) (lf 1990891)) (lf 3309923))) (node (node (node (lf 84122371432583) (lf 116557896908816) (lf 84122371432583) (lf 84122371432583)) (node (lf 11745468587) (lf 139654083887216) (lf 11745468587) (lf 11745468587)) (node (lf 15436792007) (lf 7305658325498614562824) (lf 15436792007) (lf 15436792007)) (node (lf 1974385) (lf 8560226090190170095654) (lf 1974385) (lf 1974385))) (node (node (lf 1187857) (lf 6420241642551826022428) (lf 1187857) (lf 1187857)) (node (lf 35737416622097) (lf 882790748645785614) (lf 35737416622097) (lf 35737416622097)) (node (lf 1080987069898653840) (lf 6789140486433576091660) (lf 1080987069898653840) (lf 1080987069898653840)) (node (lf 17114783975) (lf 1071964472044535876) (lf 17114783975) (lf 17114783975))) (node (node (lf 6641530511650192507012) (lf 98967589650476) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 65424767508503) (lf 891802896575283236) (lf 65424767508503) (lf 65424767508503)) (node (lf 1663131) (lf 135249997512726) (lf 1663131) (lf 1663131)) (lf 3408159)) (node (node (lf 846763051944411276) (lf 8855355988668131672116) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 4362575925) (lf 114359612211280) (lf 4362575925) (lf 4362575925)) (node (lf 15369543845) (lf 127557308317776) (lf 15369543845) (lf 15369543845)) (lf 3219847)))) (node (node (node (node (lf 1204363) (lf 6420169578360718196752) (lf 1204363) (lf 1204363)) (node (lf 55528894341157) (lf 117659958689846) (lf 55528894341157) (lf 55528894341157)) (node (lf 8523341879) (lf 6493893499862860808200) (lf 8523341879) (lf 8523341879)) (node (lf 16175145191) (lf 8707610890496253411364) (lf 16175145191) (lf 16175145191))) (node (node (lf 24740957888517) (lf 7895918115857467949080) (lf 24740957888517) (lf 24740957888517)) (node (lf 103915728511141) (lf 738675560167014408) (lf 103915728511141) (lf 103915728511141)) (node (lf 7046995977) (lf 8560117987306438590472) (lf 7046995977) (lf 7046995977)) (node (lf 132507192107241) (lf 9076680886557006659632) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 114908697059465) (lf 8855355975473992138780) (lf 114908697059465) (lf 114908697059465)) (node (lf 132503030833297) (lf 747682760361295894) (lf 132503030833297) (lf 132503030833297)) (node (lf 990909030104334484) (lf 1062926486464200716) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 1040507) (lf 1062977063999078504) (lf 1040507) (lf 1040507))) (node (node (lf 118207768879239) (lf 116559775957036) (lf 118207768879239) (lf 118207768879239)) (node (lf 1515577) (lf 1130534359494672422) (lf 1515577) (lf 1515577)) (node (lf 8523604055) (lf 127554355527716) (lf 8523604055) (lf 8523604055)) (lf 3359031))) (node (node (node (lf 13221666949) (lf 94567664025616) (lf 13221666949) (lf 13221666949)) (node (lf 126456052433063) (lf 123158187999296) (lf 126456052433063) (lf 126456052433063)) (node (lf 70922862567481) (lf 8707538817509052563464) (lf 70922862567481) (lf 70922862567481)) (node (lf 132507057873069) (lf 8707745998485074772004) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 112710479093893) (lf 7084369463003828371480) (lf 112710479093893) (lf 112710479093893)) (node (lf 61026049810447) (lf 1130533257969762312) (lf 61026049810447) (lf 61026049810447)) (node (lf 112713566560397) (lf 8781541966586139164680) (lf 112713566560397) (lf 112713566560397)) (node (lf 1990771) (lf 9076843016143592292400) (lf 1990771) (lf 1990771))) (node (node (lf 14161191059) (lf 95668115193886) (lf 14161191059) (lf 14161191059)) (node (lf 1482805) (lf 11007123492) (lf 1482805) (lf 1482805)) (node (lf 999917328870719638) (lf 6789140487533087719438) (lf 999917328870719638) (lf 999917328870719638)) (lf 70926084087873)) (node (node (lf 1677910025) (lf 8265006131814288850990) (lf 1677910025) (lf 1677910025)) (node (lf 12416639129) (lf 882806692436803640) (lf 12416639129) (lf 12416639129)) (node (lf 15101313244) (lf 108863462883376) (lf 15101313244) (lf 15101313244)) (lf 3342663))) (node (node (node (lf 11208351879) (lf 100065222246416) (lf 11208351879) (lf 11208351879)) (node (lf 7046832165) (lf 123158993305676) (lf 7046832165) (lf 7046832165)) (node (lf 5704884293) (lf 6789140484234552836104) (lf 5704884293) (lf 5704884293)) (node (lf 140203907735787) (lf 792724802472640550) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 96216999387275) (lf 7896161310237346398232) (lf 96216999387275) (lf 96216999387275)) (node (lf 8781442908838841073806) (lf 936833944040112140) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 53331750395921) (lf 1098953084459974664) (lf 53331750395921) (lf 53331750395921)) (node (lf 16443547861) (lf 1098979472739041336) (lf 16443547861) (lf 16443547861))) (node (node (lf 117108525670547) (lf 131951999451166) (lf 117108525670547) (lf 117108525670547)) (node (lf 134702322458773) (lf 16846274670) (lf 134702322458773) (lf 134702322458773)) (node (lf 1810643) (lf 7674521155976508391444) (lf 1810643) (lf 1810643)) (lf 3408145)) (node (node (lf 237595) (lf 8855401021365870575662) (lf 237595) (lf 237595)) (node (lf 1564851) (lf 1130517868967493702) (lf 1564851) (lf 1564851)) (node (lf 7852630117) (lf 114362363281476) (lf 7852630117) (lf 7852630117)) (lf 3162479))) (node (node (node (lf 79174032212100) (lf 139647641436176) (lf 79174032212100) (lf 79174032212100)) (node (lf 15772016811) (lf 131955623329876) (lf 15772016811) (lf 15772016811)) (node (lf 126458200121478) (lf 8781397851398063046664) (lf 126458200121478) (lf 126458200121478)) (node (lf 62129856946225) (lf 9003056034351061729318) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 26939175854089) (lf 9371720694350722990108) (lf 26939175854089) (lf 26939175854089)) (node (lf 7583703085) (lf 1130517865209397262) (lf 7583703085) (lf 7583703085)) (node (lf 16309199059) (lf 8560036924712169029644) (lf 16309199059) (lf 16309199059)) (node (lf 16577781943) (lf 8781695123058330501190) (lf 16577781943) (lf 16577781943))) (node (node (lf 7822230220957683957892) (lf 7527136367765052981292) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 93696104730989123407855654) (lf 1071946881670430756) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 6510321741) (lf 8560027923010472411158) (lf 6510321741) (lf 6510321741)) (lf 3522847)) (node (node (lf 8117414155484147122316) (lf 117659824472116) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 4094074909) (lf 1130534363923857512) (lf 4094074909) (lf 4094074909)) (node (lf 7449927751) (lf 135253889826896) (lf 7449927751) (lf 7449927751)) (lf 3408255)))) (node (node (node (node (lf 1409392645) (lf 7822122127965194256400) (lf 1409392645) (lf 1409392645)) (node (lf 125905692565637) (lf 8855392018564662329398) (lf 125905692565637) (lf 125905692565637)) (node (lf 12953575607) (lf 8559928836122088685576) (lf 12953575607) (lf 12953575607)) (node (lf 7449976939) (lf 7231916400593078714404) (lf 7449976939) (lf 7449976939))) (node (node (lf 86321394720907) (lf 7084324427007554584600) (lf 86321394720907) (lf 86321394720907)) (node (lf 130304812884133) (lf 1130494775062216712) (lf 130304812884133) (lf 130304812884133)) (node (lf 860169) (lf 828737106817253384) (lf 860169) (lf 860169)) (node (lf 132507192074417) (lf 8707755012281399296048) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 114910844559501) (lf 131951865233436) (lf 114910844559501) (lf 114910844559501)) (node (lf 1080961229026328720) (lf 1130504671606538262) (lf 1080961229026328720) (lf 1080961229026328720)) (node (lf 1098999269653250196) (lf 91268994875406) (lf 1098999269653250196) (lf 1098999269653250196)) (lf 70927023792239)) (node (node (lf 100615985488007) (lf 139649520484396) (lf 100615985488007) (lf 100615985488007)) (node (lf 4362543159) (lf 828759098861748272) (lf 4362543159) (lf 4362543159)) (node (lf 17114603743) (lf 11006902308) (lf 17114603743) (lf 17114603743)) (lf 3391803))) (node (node (node (lf 1006706695) (lf 9371720687753653223440) (lf 1006706695) (lf 1006706695)) (node (lf 3288653861) (lf 116561118134336) (lf 3288653861) (lf 3288653861)) (node (lf 11806492703664705601592) (lf 96766150443016) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 132507057627309) (lf 891802894763343908) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 7526974222789667537028) (lf 100065759117336) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 91277957880799342247591950) (lf 1130537656016338952) (lf 91277957880799342247591950) (lf 91277957880799342247591950)) (node (lf 130305886822541) (lf 8560226073697495678984) (lf 130305886822541) (lf 130305886822541)) (node (lf 16443662547) (lf 1071953476928258096) (lf 16443662547) (lf 16443662547))) (node (node (lf 1220629) (lf 98966650126366) (lf 1220629) (lf 1220629)) (node (lf 93089501971846011145191444) (lf 11812429872) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 9076798001593970114710) (lf 8560036925811680657422) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 3219847)) (node (node (lf 3825410057) (lf 112161863598126) (lf 3825410057) (lf 3825410057)) (node (lf 12953526425) (lf 1044936279022436408) (lf 12953526425) (lf 12953526425)) (node (lf 876645) (lf 130853695766576) (lf 876645) (lf 876645)) (lf 3375457))) (node (node (node (lf 13356032135) (lf 7822284257551779889168) (lf 13356032135) (lf 13356032135)) (node (lf 3825606665) (lf 1736788) (lf 3825606665) (lf 3825606665)) (node (lf 125358554316997) (lf 8707601867903835865096) (lf 125358554316997) (lf 125358554316997)) (node (lf 140203907735727) (lf 8707691956389057855526) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 96217938911371) (lf 131951596797976) (lf 96217938911371) (lf 96217938911371)) (node (lf 1450033) (lf 1130485979371716622) (lf 1450033) (lf 1450033)) (node (lf 62128917192721) (lf 91268860657676) (lf 62128917192721) (lf 62128917192721)) (node (lf 1103514964915290292) (lf 8781541999571487998020) (lf 1103514964915290292) (lf 1103514964915290292))) (node (node (lf 117108525703317) (lf 131951999451166) (lf 117108525703317) (lf 117108525703317)) (node (lf 9002839869819446395028) (lf 2056320) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 1827027) (lf 7231952420594004721684) (lf 1827027) (lf 1827027)) (lf 3277079)) (node (node (lf 1269907) (lf 9372026949020989390894) (lf 1269907) (lf 1269907)) (node (lf 1466539) (lf 1130534361642156102) (lf 1466539) (lf 1466539)) (node (lf 16443580645) (lf 135253084520516) (lf 16443580645) (lf 16443580645)) (lf 3178869))) (node (node (node (lf 1006739467) (lf 131951059927056) (lf 1006739467) (lf 1006739467)) (node (lf 26941055131661) (lf 139652339056726) (lf 26941055131661) (lf 26941055131661)) (node (lf 4765294601) (lf 6789194527430081380360) (lf 4765294601) (lf 4765294601)) (node (lf 70926084202545) (lf 7231952435987167510576) (lf 70926084202545) (lf 70926084202545))) (node (node (lf 44531361882121) (lf 9371729701549977747484) (lf 44531361882121) (lf 44531361882121)) (node (lf 4362477585) (lf 1130534357884059662) (lf 4362477585) (lf 4362477585)) (node (lf 1089988771796639890) (lf 7231952416195958210572) (lf 1089988771796639890) (lf 1089988771796639890)) (node (lf 140204310192311) (lf 1062958372301406278) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 47830836387863) (lf 105564659515436) (lf 47830836387863) (lf 47830836387863)) (node (lf 105015777091751) (lf 828753601303609382) (lf 105015777091751) (lf 105015777091751)) (node (lf 6241755165) (lf 9076590800270807924758) (lf 6241755165) (lf 6241755165)) (lf 3211559)) (node (node (lf 10551960982613777399822) (lf 116560312827956) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 12953559197) (lf 5460866824533992112136) (lf 12953559197) (lf 12953559197)) (node (lf 16577798375) (lf 15570305128) (lf 16577798375) (lf 16577798375)) (lf 3539327)))) (node (node (node (node (lf 9463472261) (lf 6641539514444890226704) (lf 9463472261) (lf 9463472261)) (node (lf 125356406513796) (lf 131953610063926) (lf 125356406513796) (lf 125356406513796)) (node (lf 12819292335) (lf 8559955857719852957704) (lf 12819292335) (lf 12819292335)) (node (lf 16040943787) (lf 9002803831672416895012) (lf 16040943787) (lf 16040943787))) (node (node (lf 112710479093899) (lf 6715398552731947221016) (lf 112710479093899) (lf 112710479093899)) (node (lf 8707655931444491223180) (lf 1130504670667014152) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 128656552321162) (lf 8707745983091911983112) (lf 128656552321162) (lf 128656552321162)) (node (lf 132507057660081) (lf 891809491833110576) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 7674638247921714299016) (lf 117658213859356) (lf 7674638247921714299016) (lf 7674638247921714299016)) (node (lf 3691421747) (lf 1130512368188047382) (lf 3691421747) (lf 3691421747)) (node (lf 7986667543) (lf 114358739402766) (lf 7986667543) (lf 7986667543)) (lf 1148555360443678942)) (node (node (lf 7895918115861830975622) (lf 7527091332868290822190) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 35737953542169) (lf 1130517867491098672) (lf 35737953542169) (lf 35737953542169)) (node (lf 17114587295) (lf 108862791794726) (lf 17114587295) (lf 17114587295)) (lf 3375425))) (node (node (node (lf 2617368583) (lf 95667175669776) (lf 2617368583) (lf 2617368583)) (node (lf 3825606695) (lf 139650862661696) (lf 3825606695) (lf 3825606695)) (node (lf 106115557171377) (lf 114358336749576) (lf 106115557171377) (lf 106115557171377)) (node (lf 8855504637150434525356) (lf 9003074047650059616292) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 7527046286980976582788) (lf 9371810764144247308312) (lf 7527046286980976582788) (lf 7527046286980976582788)) (node (lf 105015240155303) (lf 698136016963354636) (lf 105015240155303) (lf 105015240155303)) (node (lf 8707854109071898132620) (lf 936823497874341896) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 16309182643) (lf 8707746009480191049784) (lf 16309182643) (lf 16309182643))) (node (node (lf 46731190542357) (lf 9371765731446508404766) (lf 46731190542357) (lf 46731190542357)) (node (lf 101716973740181) (lf 16845930564) (lf 101716973740181) (lf 101716973740181)) (node (lf 6510272537) (lf 8560081961807954444302) (lf 6510272537) (lf 6510272537)) (lf 3318163)) (node (node (lf 101715094462601) (lf 9371864819434403758126) (lf 101715094462601) (lf 101715094462601)) (node (lf 516139) (lf 891820488761327684) (lf 516139) (lf 516139)) (node (lf 1925349) (lf 107764488110136) (lf 1925349) (lf 1925349)) (lf 3539297))) (node (node (node (lf 1677860873) (lf 7822338300747308433424) (lf 1677860873) (lf 1677860873)) (node (lf 10920724719606016802824) (lf 139652339056726) (lf 10920724719606016802824) (lf 10920724719606016802824)) (node (lf 1026937276964839556) (lf 738665114269679624) (lf 1026937276964839556) (lf 1026937276964839556)) (node (lf 1080995317913796782) (lf 8781532975879558823974) (lf 1080995317913796782) (lf 1080995317913796782))) (node (node (lf 783705509597364358) (lf 7526983236581629083676) (lf 783705509597364358) (lf 783705509597364358)) (node (lf 62125695688749) (lf 1130494775464869902) (lf 62125695688749) (lf 62125695688749)) (node (lf 132506252353681) (lf 114358605185036) (lf 132506252353681) (lf 132506252353681)) (node (lf 13798732086116386390102) (lf 8707908145663846449220) (lf 13798732086116386390102) (lf 13798732086116386390102))) (node (node (lf 99516339626117) (lf 7527055302971760164908) (lf 99516339626117) (lf 99516339626117)) (node (lf 31339772796967) (lf 792723704772952100) (lf 31339772796967) (lf 31339772796967)) (node (lf 1728715) (lf 101165136543766) (lf 1728715) (lf 1728715)) (lf 3440925)) (node (node (lf 10478164998020038606868) (lf 9371765743541136310324) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 2056363) (lf 1130531063778312272) (lf 2056363) (lf 2056363)) (node (lf 15906676933) (lf 129755660517446) (lf 15906676933) (lf 15906676933)) (lf 3211639))) (node (node (node (lf 13624270987) (lf 6420169582758764707864) (lf 13624270987) (lf 13624270987)) (node (lf 59926403915789) (lf 698134917183275016) (lf 59926403915789) (lf 59926403915789)) (node (lf 860231) (lf 8560081958509419560968) (lf 860231) (lf 860231)) (node (lf 62129722695729) (lf 8707691961886615994416) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 10035389073414974177288) (lf 100066027552796) (lf 10035389073414974177288) (lf 10035389073414974177288)) (node (lf 106114751783085) (lf 10403086356) (lf 106114751783085) (lf 106114751783085)) (node (lf 7852433429) (lf 8560172032700990390284) (lf 7852433429) (lf 7852433429)) (node (lf 16577798329) (lf 8781695128555888640080) (lf 16577798329) (lf 16577798329))) (node (node (lf 84023517546404981246148614) (lf 8855355984270085161004) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 135801968418967) (lf 891803996086911014) (lf 135801968418967) (lf 135801968418967)) (node (lf 14832804045) (lf 8707908120375079010326) (lf 14832804045) (lf 14832804045)) (lf 3457321)) (node (node (lf 999903581552459926) (lf 139650057355316) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 864795044384964764) (lf 7231754255613330292744) (lf 864795044384964764) (lf 864795044384964764)) (node (lf 16040911047) (lf 135255903092846) (lf 16040911047) (lf 16040911047)) (lf 6715299469142098378768))))) (node (node (node (node (node (lf 1204357) (lf 7895891089861657165840) (lf 1204357) (lf 1204357)) (node (lf 3020201989) (lf 7822338321638029361206) (lf 3020201989) (lf 3020201989)) (node (lf 8523358271) (lf 78074452492296) (lf 8523358271) (lf 8523358271)) (node (lf 1908841) (lf 6789149506826970382372) (lf 1908841) (lf 1908841))) (node (node (lf 24740957921293) (lf 7084261376612771282968) (lf 24740957921293) (lf 24740957921293)) (node (lf 97318390292645) (lf 698140414741495816) (lf 97318390292645) (lf 97318390292645)) (node (lf 5436383241) (lf 7231952413996934955016) (lf 5436383241) (lf 5436383241)) (node (lf 70926084153393) (lf 8560172052492199690288) (lf 70926084153393) (lf 70926084153393))) (node (node (lf 97316511015053) (lf 9371810766343270563868) (lf 97316511015053) (lf 97316511015053)) (node (lf 132503030849681) (lf 1044920335634071572) (lf 132503030849681) (lf 132503030849681)) (node (lf 121510330671253) (lf 936825696897597452) (lf 121510330671253) (lf 121510330671253)) (node (lf 135256306679992) (lf 1071971069114302544) (lf 135256306679992) (lf 135256306679992))) (node (node (lf 100615985504407) (lf 131952938975276) (lf 100615985504407) (lf 100615985504407)) (node (lf 9076626847213796245654) (lf 1130531060959739942) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 6510338135) (lf 107763145932836) (lf 6510338135) (lf 6510338135)) (lf 3277107))) (node (node (node (lf 11074117765) (lf 6420241635954756255760) (lf 11074117765) (lf 11074117765)) (node (lf 100617059360903) (lf 9371864829330008408128) (lf 100617059360903) (lf 100617059360903)) (node (lf 17114325151) (lf 7305586267904576503816) (lf 17114325151) (lf 17114325151)) (node (lf 13429734148749316948012) (lf 8707691955289546227748) (lf 13429734148749316948012) (lf 13429734148749316948012))) (node (node (lf 112710479126669) (lf 9371729699350954491928) (lf 112710479126669) (lf 112710479126669)) (node (lf 26941189316623) (lf 1130517864806744072) (lf 26941189316623) (lf 26941189316623)) (node (lf 59928551661581) (lf 7674737322161552801800) (lf 59928551661581) (lf 59928551661581)) (node (lf 1085498367919390896) (lf 936845488106897456) (lf 1085498367919390896) (lf 1085498367919390896))) (node (node (lf 1543675923) (lf 94568603549726) (lf 1543675923) (lf 1543675923)) (node (lf 12282388627) (lf 1130534358420930582) (lf 12282388627) (lf 12282388627)) (node (lf 122609976533143) (lf 9530507278) (lf 122609976533143) (lf 122609976533143)) (lf 70927023743073)) (node (node (lf 1253401) (lf 9371765740242601426990) (lf 1253401) (lf 1253401)) (node (lf 12416639157) (lf 1098975076504469552) (lf 12416639157) (lf 12416639157)) (node (lf 12987084341976450695248) (lf 11141120038) (lf 12987084341976450695248) (lf 12987084341976450695248)) (lf 3522881))) (node (node (node (lf 11208302727) (lf 9371756716550672252944) (lf 11208302727) (lf 11208302727)) (node (lf 7046750217) (lf 139651667968076) (lf 7046750217) (lf 7046750217)) (node (lf 106115624272048) (lf 9127854088) (lf 106115624272048) (lf 106115624272048)) (node (lf 69826438324271) (lf 7305703377987562766374) (lf 69826438324271) (lf 69826438324271))) (node (node (lf 25840603750407) (lf 131951596797976) (lf 25840603750407) (lf 25840603750407)) (node (lf 131403384938639) (lf 882790748511567884) (lf 131403384938639) (lf 131403384938639)) (node (lf 7583965261) (lf 1044909888931430408) (lf 7583965261) (lf 7583965261)) (node (lf 1675403389523623988) (lf 9002947957855609290808) (lf 1675403389523623988) (lf 1675403389523623988))) (node (node (lf 86321931657363) (lf 9371864810638310735902) (lf 86321931657363) (lf 86321931657363)) (node (lf 101716973625493) (lf 16846225512) (lf 101716973625493) (lf 101716973625493)) (node (lf 794649) (lf 936826796409225230) (lf 794649) (lf 794649)) (lf 3162383)) (node (node (lf 828746454143238280) (lf 139649654702126) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 1548459) (lf 1130531062973005892) (lf 1548459) (lf 1548459)) (node (lf 133056612319460) (lf 135252279214136) (lf 133056612319460) (lf 133056612319460)) (lf 3178861))) (node (node (node (lf 84122371432581) (lf 117657408552976) (lf 84122371432581) (lf 84122371432581)) (node (lf 11611234443) (lf 2080894) (lf 11611234443) (lf 11611234443)) (node (lf 14362927238) (lf 7674593206973476683784) (lf 14362927238) (lf 14362927238)) (node (lf 62129856946281) (lf 936839990548758566) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 9346855575561) (lf 94568469331996) (lf 9346855575561) (lf 9346855575561)) (node (lf 62126769446959) (lf 891797947900542990) (lf 62126769446959) (lf 62126769446959)) (node (lf 131956429430928) (lf 8560027917512914272268) (lf 131956429430928) (lf 131956429430928)) (node (lf 17114783959) (lf 8560226107782356140102) (lf 17114783959) (lf 17114783959))) (node (node (lf 7822122132367603810436) (lf 98967589650476) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 65424633258007) (lf 1130512369127571492) (lf 65424633258007) (lf 65424633258007)) (node (lf 9224371956932425629850) (lf 10067378198) (lf 9224371956932425629850) (lf 9224371956932425629850)) (lf 3440927)) (node (node (lf 990878240020267148) (lf 112162266251316) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 4362575917) (lf 138002668978256) (lf 4362575917) (lf 4362575917)) (node (lf 9003074085041038983332) (lf 129756331606096) (lf 9003074085041038983332) (lf 9003074085041038983332)) (lf 3416479)))) (node (node (node (node (lf 80273610948740) (lf 6641530507245635469328) (lf 80273610948740) (lf 80273610948740)) (node (lf 10773348927599370608644) (lf 131953610063926) (lf 10773348927599370608644) (lf 10773348927599370608644)) (node (lf 4228243487) (lf 7231763262812585050120) (lf 4228243487) (lf 4228243487)) (node (lf 16175145189) (lf 9002758795676143108132) (lf 16175145189) (lf 16175145189))) (node (node (lf 42333143932933) (lf 86871619387416) (lf 42333143932933) (lf 42333143932933)) (node (lf 97318390243469) (lf 1130493675550572552) (lf 97318390243469) (lf 97318390243469)) (node (lf 860241) (lf 8707691939896383438856) (lf 860241) (lf 860241)) (node (lf 132507192107217) (lf 882802292578353200) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 114910844559503) (lf 112160655638556) (lf 114910844559503) (lf 114910844559503)) (node (lf 132504104607889) (lf 1130494776001740822) (lf 132504104607889) (lf 132504104607889)) (node (lf 1098999269653364884) (lf 82472901722126) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 2089211) (lf 1071984263253835880) (lf 2089211) (lf 2089211))) (node (node (lf 118209782161559) (lf 117659287601196) (lf 118209782161559) (lf 118209782161559)) (node (lf 35737953558581) (lf 1098969578946330662) (lf 35737953558581) (lf 35737953558581)) (node (lf 6376054815) (lf 129753378816036) (lf 6376054815) (lf 6376054815)) (lf 3424567))) (node (node (node (lf 13221798021) (lf 7822194185559232315408) (lf 13221798021) (lf 13221798021)) (node (lf 126455515504774) (lf 131954281152576) (lf 126455515504774) (lf 126455515504774)) (node (lf 70922862534705) (lf 675614719486377992) (lf 70922862534705) (lf 70922862534705)) (node (lf 130307900154029) (lf 882795695508586532) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 112711552835717) (lf 100065759117336) (lf 112711552835717) (lf 112711552835717)) (node (lf 61026049777679) (lf 1071941932593037320) (lf 61026049777679) (lf 61026049777679)) (node (lf 130306155323589) (lf 9002902895471056437256) (lf 130306155323589) (lf 130306155323589)) (node (lf 7986913395) (lf 1044931879163985968) (lf 7986913395) (lf 7986913395))) (node (node (lf 12013723795) (lf 8855220868584682405918) (lf 12013723795) (lf 12013723795)) (node (lf 31339638579221) (lf 11141341222) (lf 31339638579221) (lf 31339638579221)) (node (lf 1108007568553951382) (lf 8560027918612425900046) (lf 1108007568553951382) (lf 1108007568553951382)) (lf 3162371)) (node (node (lf 3825410071) (lf 8855301942174068244526) (lf 3825410071) (lf 3825410071)) (node (lf 106115288703129) (lf 1130511270958104632) (lf 106115288703129) (lf 106115288703129)) (node (lf 123709958095056) (lf 114361021104176) (lf 123709958095056) (lf 123709958095056)) (lf 3211609))) (node (node (node (lf 13355835527) (lf 7822239221555506102288) (lf 13355835527) (lf 13355835527)) (node (lf 3825508361) (lf 131955086458956) (lf 3825508361) (lf 3825508361)) (node (lf 11953940565911115702276) (lf 7231862342004387381256) (lf 11953940565911115702276) (lf 11953940565911115702276)) (node (lf 132507192090799) (lf 7231952430489609371686) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 87420906365063) (lf 116558433779736) (lf 87420906365063) (lf 87420906365063)) (node (lf 8781505959783715651726) (lf 1044920335097200652) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 7584096337) (lf 78074720927756) (lf 7584096337) (lf 7584096337)) (node (lf 16443547829) (lf 7674737355146901635140) (lf 16443547829) (lf 16443547829))) (node (node (lf 117110136283283) (lf 1294366) (lf 117110136283283) (lf 117110136283283)) (node (lf 6936804533563976614036) (lf 16510050422) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 1810635) (lf 101165002326036) (lf 1810635) (lf 1810635)) (lf 3457297)) (node (node (lf 253979) (lf 117659421818926) (lf 253979) (lf 253979)) (node (lf 1564843) (lf 1044943975603830854) (lf 1564843) (lf 1564843)) (node (lf 7315693637) (lf 127556503011396) (lf 7315693637) (lf 7315693637)) (lf 3285391))) (node (node (node (lf 83572078723204) (lf 116557896908816) (lf 83572078723204) (lf 83572078723204)) (node (lf 15771984011) (lf 139652204838996) (lf 15771984011) (lf 15771984011)) (node (lf 5436399685) (lf 9002758780282980319240) (lf 5436399685) (lf 5436399685)) (node (lf 70926084202601) (lf 9076843010646034153510) (lf 70926084202601) (lf 70926084202601))) (node (node (lf 44531361898505) (lf 7527055294175667142684) (lf 44531361898505) (lf 44531361898505)) (node (lf 35737416605713) (lf 1044920335231418382) (lf 35737416605713) (lf 35737416605713)) (node (lf 14295916691) (lf 7231916387398939181068) (lf 14295916691) (lf 14295916691)) (node (lf 16577650871) (lf 9076843028238220197958) (lf 16577650871) (lf 16577650871))) (node (node (lf 7822230220957885309060) (lf 105564659515436) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 93696104730989123407855638) (lf 1107975678689460260) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 6510321693) (lf 9076536757075279380502) (lf 6510321693) (lf 6510321693)) (lf 3195173)) (node (node (lf 1302559) (lf 131953475846196) (lf 1302559) (lf 1302559)) (node (lf 4094009373) (lf 1130537662458789992) (lf 4094009373) (lf 4094009373)) (node (lf 7449927719) (lf 13959692368) (lf 7449927719) (lf 7449927719)) (lf 3441023)))) (node (node (node (node (lf 2483200005) (lf 85771570872336) (lf 2483200005) (lf 2483200005)) (node (lf 98967590576260) (lf 116560447045686) (lf 98967590576260) (lf 98967590576260)) (node (lf 12953575599) (lf 81372987424776) (lf 12953575599) (lf 12953575599)) (node (lf 16040960235) (lf 7305703376888051138596) (lf 16040960235) (lf 16040960235))) (node (node (lf 95117487743115) (lf 94568200896536) (lf 95117487743115) (lf 95117487743115)) (node (lf 130303739076749) (lf 792718755695558664) (lf 130303739076749) (lf 130303739076749)) (node (lf 15772262603) (lf 7305793433487435923464) (lf 15772262603) (lf 15772262603)) (node (lf 132507191877809) (lf 8781541988576371720240) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 114910844559497) (lf 1277980) (lf 114910844559497) (lf 114910844559497)) (node (lf 8855301943827497320592) (lf 882790749182656534) (lf 8855301943827497320592) (lf 8855301943827497320592)) (node (lf 1761367) (lf 96766553096206) (lf 1761367) (lf 1761367)) (lf 115457138711704186634616894)) (node (node (lf 118208171532423) (lf 98967723868206) (lf 118208171532423) (lf 118208171532423)) (node (lf 35737953558553) (lf 1130511270421233712) (lf 35737953558553) (lf 35737953558553)) (node (lf 15101321375) (lf 96768163708966) (lf 15101321375) (lf 15101321375)) (lf 3473723))) (node (node (node (lf 2617319431) (lf 7084333429808762830864) (lf 2617319431) (lf 2617319431)) (node (lf 3825524773) (lf 117660629778496) (lf 3825524773) (lf 3825524773)) (node (lf 11806492703664705601584) (lf 101164197019656) (lf 11806492703664705601584) (lf 11806492703664705601584)) (node (lf 130307497500845) (lf 8707908128071660404772) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 7527046280383705464964) (lf 9371765728147973521432) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 91277957943850287122169870) (lf 1107970729612066824) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 8707854109071898132676) (lf 8707800026287440527368) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 16443662515) (lf 1098975074692530224) (lf 16443662515) (lf 16443662515))) (node (node (lf 29139004465171) (lf 100066161770526) (lf 29139004465171) (lf 29139004465171)) (node (lf 93091568025198314593337380) (lf 11812167728) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 6510272597) (lf 747675612059320334) (lf 6510272597) (lf 6510272597)) (lf 3227907)) (node (node (lf 10330428896601853558792) (lf 7896125293534955274286) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 864792845495992472) (lf 1130531062167699512) (lf 864792845495992472) (lf 864792845495992472)) (node (lf 942181) (lf 134152230699056) (lf 942181) (lf 942181)) (lf 3408225))) (node (node (node (lf 7305658333200028598407) (lf 8855301925681393827856) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 7046897713) (lf 139652204838996) (lf 7046897713) (lf 7046897713)) (node (lf 116561924366468) (lf 8781388844198808289288) (lf 116561924366468) (lf 116561924366468)) (node (lf 140203773485231) (lf 9002839861568947552294) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 96217938911367) (lf 139648178307096) (lf 96217938911367) (lf 96217938911367)) (node (lf 3288719405) (lf 10403037198) (lf 3288719405) (lf 3288719405)) (node (lf 132506252353741) (lf 96766418878476) (lf 132506252353741) (lf 132506252353741)) (node (lf 2023543) (lf 891820486949388356) (lf 2023543) (lf 2023543))) (node (node (lf 99516071190661) (lf 9372026940224896368670) (lf 99516071190661) (lf 99516071190661)) (node (lf 9002857884217955877012) (lf 747687700647411739) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 1827019) (lf 7305739396888977145876) (lf 1827019) (lf 1827019)) (lf 3424537)) (node (node (lf 1269899) (lf 139649654702126) (lf 1269899) (lf 1269899)) (node (lf 1466523) (lf 1107994370387132486) (lf 1466523) (lf 1466523)) (node (lf 15638241477) (lf 13154385988) (lf 15638241477) (lf 15638241477)) (lf 3228021))) (node (node (node (lf 9597722763) (lf 139647641436176) (lf 9597722763) (lf 9597722763)) (node (lf 26941055082509) (lf 131956428636256) (lf 26941055082509) (lf 26941055082509)) (node (lf 663623) (lf 7231916385199915925512) (lf 663623) (lf 663623)) (node (lf 62129856716849) (lf 7305739412282139934768) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 44533509398541) (lf 98966515908636) (lf 44533509398541) (lf 44533509398541)) (node (lf 7583834161) (lf 1107970730014720014) (lf 7583834161) (lf 7583834161)) (node (lf 1744981) (lf 7674674273965792755724) (lf 1744981) (lf 1744981)) (node (lf 9372058511608756486326) (lf 1071965571556163654) (lf 9372058511608756486326) (lf 9372058511608756486326))) (node (node (lf 47832447000599) (lf 112161729380396) (lf 47832447000599) (lf 47832447000599)) (node (lf 101717107859607) (lf 1130504672680280102) (lf 101717107859607) (lf 101717107859607)) (node (lf 15101305045) (lf 8560181045397803286550) (lf 15101305045) (lf 15101305045)) (lf 3227943)) (node (node (lf 86441664369572064459407374) (lf 117659824472116) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 12685058221) (lf 76974940848136) (lf 12685058221) (lf 12685058221)) (node (lf 15638257863) (lf 130857722298476) (lf 15638257863) (lf 15638257863)) (lf 5756068777307456864272)))) (node (node (node (node (lf 10000343173) (lf 7084261372214724771856) (lf 10000343173) (lf 10000343173)) (node (lf 1026919682631049348) (lf 9372026953419035902006) (lf 1026919682631049348) (lf 1026919682631049348)) (node (lf 12819292319) (lf 82472499068936) (lf 12819292319) (lf 12819292319)) (node (lf 9224444023324234301610) (lf 792723702961012772) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 86321394720901) (lf 7084333434206809341976) (lf 86321394720901) (lf 86321394720901)) (node (lf 8707709976289488486540) (lf 882790748243132424) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 1679437) (lf 8781532959386884407304) (lf 1679437) (lf 1679437)) (node (lf 132506789224625) (lf 8560226095687728234544) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 936845489248256140) (lf 131951865233436) (lf 936845489248256140) (lf 936845489248256140)) (node (lf 11289920813158069854226) (lf 1130517865746268182) (lf 11289920813158069854226) (lf 11289920813158069854226)) (node (lf 65426780905495) (lf 127552879132686) (lf 65426780905495) (lf 65426780905495)) (lf 1148555360443678910)) (node (node (lf 7896026205551489900690) (lf 100067235512366) (lf 7896026205551489900690) (lf 7896026205551489900690)) (node (lf 3825639449) (lf 1044931880975925296) (lf 3825639449) (lf 3825639449)) (node (lf 1144037465621446814) (lf 114360350015526) (lf 1144037465621446814) (lf 1144037465621446814)) (lf 3408193))) (node (node (node (lf 4764852231) (lf 6715425569931664982032) (lf 4764852231) (lf 4764852231)) (node (lf 3288653833) (lf 116561923440716) (lf 3288653833) (lf 3288653833)) (node (lf 869299194305118384) (lf 127552476479496) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 1080994218401956012) (lf 1062939680603734052) (lf 1080994218401956012) (lf 1080994218401956012))) (node (node (lf 1171471) (lf 112160387203096) (lf 1171471) (lf 1171471)) (node (lf 97318524477583) (lf 10403020812) (lf 97318524477583) (lf 97318524477583)) (node (lf 8707854107422429315212) (lf 8707908112678497615880) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 9224480056519836713138) (lf 9002893914660080746552) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 46732801155093) (lf 105563719991326) (lf 46732801155093) (lf 46732801155093)) (node (lf 99517816152213) (lf 13288824902) (lf 99517816152213) (lf 99517816152213)) (node (lf 712729) (lf 792711608333107214) (lf 712729) (lf 712729)) (lf 3326211)) (node (node (lf 101715094446217) (lf 116559910174766) (lf 101715094446217) (lf 101715094446217)) (node (lf 417835) (lf 1130512371275055172) (lf 417835) (lf 417835)) (node (lf 1990885) (lf 108863999754296) (lf 1990885) (lf 1990885)) (lf 3162467))) (node (node (node (lf 1677860873) (lf 8855355968876922372112) (lf 1677860873) (lf 1677860873)) (node (lf 10920940896786848202788) (lf 131956428636256) (lf 10920940896786848202788) (lf 10920940896786848202788)) (node (lf 1630279) (lf 6494001586253917896712) (lf 1630279) (lf 1630279)) (node (lf 1144046262788374702) (lf 882796795020214310) (lf 1144046262788374702) (lf 1144046262788374702))) (node (node (lf 783713206245908618) (lf 86871887822876) (lf 783713206245908618) (lf 783713206245908618)) (node (lf 4362477615) (lf 792718756098211854) (lf 4362477615) (lf 4362477615)) (node (lf 131956429430988) (lf 127552744914956) (lf 131956429430988) (lf 131956429430988)) (node (lf 17114783987) (lf 1044942874280263748) (lf 17114783987) (lf 17114783987))) (node (node (lf 117108525670533) (lf 95669054717996) (lf 117108525670533) (lf 117108525670533)) (node (lf 65424767508531) (lf 1130500274499485732) (lf 65424767508531) (lf 65424767508531)) (node (lf 2056403) (lf 107762206408726) (lf 2056403) (lf 2056403)) (lf 3473693)) (node (node (lf 10478164998020038606860) (lf 105565196386356) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 2056347) (lf 1071971070926241872) (lf 2056347) (lf 2056347)) (node (lf 15906676901) (lf 130855172161606) (lf 15906676901) (lf 15906676901)) (lf 3252619))) (node (node (node (lf 7453250302387237781643) (lf 6715317487938654404632) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 90671650296583557193433100) (lf 1130480481410842632) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 581641) (lf 8707655911099364409352) (lf 581641) (lf 581641)) (node (lf 70926084186193) (lf 9002839867066505691184) (lf 70926084186193) (lf 70926084186193))) (node (node (lf 10035389090457605750796) (lf 100066027552796) (lf 10035389090457605750796) (lf 10035389090457605750796)) (node (lf 97318524526737) (lf 738675560972320788) (lf 97318524526737) (lf 97318524526737)) (node (lf 64327135043605) (lf 8560181039900245147660) (lf 64327135043605) (lf 64327135043605)) (node (lf 16443580601) (lf 9076843033735778336848) (lf 16443580601) (lf 16443580601))) (node (node (lf 87421443301523) (lf 112161729380396) (lf 87421443301523) (lf 87421443301523)) (node (lf 135801968320663) (lf 1130512369261789222) (lf 135801968320663) (lf 135801968320663)) (node (lf 14832803997) (lf 9076843001849941131286) (lf 14832803997) (lf 14832803997)) (lf 3457325)) (node (node (lf 999903581552459918) (lf 105565330604086) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 1564735) (lf 7305541231908302716936) (lf 1564735) (lf 1564735)) (node (lf 16040911015) (lf 15972958318) (lf 16040911015) (lf 16040911015)) (lf 7084234350616960499728))))))
set_option maxRecDepth 524288 in
private def p26594 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x4032810c04d20413efe2108fbe817b1c3c05e4f6f80aa3dba833c4b108b141961ea83cf0705418e0bf800ea0c3032c007505f8d661bda151c34107c10a7614e83c70545417609a81c4a0b7003405950598092415e2fe8468a0ab185c31c501f8bba407a79ec41d1e791d863b083c10f761e623bcc79b0ef1414e1b983e0a0a316647d3504f8bf6185c2e3504d808e01ba7c1c37f1f050de61bc904b8c0608b2824cf470861411e02a8f708a0f04b42b345038a0e140a7f5c05106fe3faa822c3770fc9410e03c8566a083013c23650178c06405a81fc127035605f2815c1bf20554076292901ca07b15f4287503b8bee40e602484689f5716247d550378d2a18423a3c7e30e8d40d613d85cf094e408a3c9c7eb0f260f02819c41b088940c609381ab09f600640a2502f8b8a19723bbc777019140b637783868a2b06e403745118a22153428a502b803e01ba814c57f03cd409e2de865ca04b0f54164501f8052407a19ec345067a0f82811c6150c49408615f8f96a03f12d422c501d8a42159a80dc18f0391406632d87ab8dbe171a39ec73d0f55405e1bc8230a02b185c32e4f8f83763e3a809c75b0ec9404613683e0a01f078c0b6500d8bf23e7a805c4270b3a07f2144c29305120f82299c557096d14c629885550a653e1602a8f84a01313ac2975007808a01ba3efc601071301242354387870e0f341c447778eee1d263ef8748a00b001c001819aa007000c0ce47558f9e1d52800c04f08d10d6637386e9033d0d561ac83c506a93ffe2bb8f6b8b2616aa3f2c0551ed51f760c4859b0a5d1f060aa857f0a1d1b762dc86dd0f821f943ee4ffd87ca0f9c4b34d4f803a01a400480b6834706d40d88d4e833f068c005819e9f371ba47cd4ffb9ff63ff46c6824f1b853ff6129825b1b093fee61f8c3704a230c27fcc027042d3fde09481648c8315dc2d5463f8c8216f431f477f8fa61dfa7fac261056d3fce2f2821e8a07140c2b341ff87920f0c2cb81fe9fe310741c04fef80ee03727f6c077016d3a8e1f086bb8d760caa750cea11d46199c74f4fe5829a3f927f5c60304653ece20b8fb28b6703741338077054116c62d9854b0b613fa61b78fe78fde1e3e3f0878e9fcb15fc21c41eb83a207aa7f1c5970b553f8603b80b49fbf13b435f4fdd80ee036a7edc267001d3f6620b843e9faf1dc43ecc7cf0fb13f5619083e09fa70f241ed82989fa317fc2e34fcf808e08ba7e6c02308b53f2e2e387110d72159a3b9c773041d3f2620184329f8f0fa421a4fc59f8a3f1c6d082351b193f1e12682411b013f166c18db10476365a7e1c04500d51ad638886b50acd3f060c4859b040102f62ce84270e4502e605c8005017903fe26680fe9e3f107c78f4fbf8e1e166437a87209f7b073c205817303e53eee20d870f0dbe1c827dcc5a7086e3ede3dc87bb0f4907f60e981fc9f6b165453c4fb384ca0bf41674a798e1e106c3914a39947229dc3948a7882df0c14351416982d2001c0b744498042111e2f18349043901ce22483c3088d01c6039800300e13ec601684569f5f13cc005852f0a5a1cd630084688e67000439a87329f5b186c24e4f7380a63dca7d5c5a70e323ea679287b49eaf0bf47ab47578fc21d5a7b9c5291ee53e9e21287249f4b175c22a4fa38bb218427d0c605045d3e7e1bb82309f3b0eb43844f9b88421c7a7ccc69701c1141628085050acd3e5e2fc822e9f2b0ca41f04f938afa12f27c8c6d10e0d3e3e09481a08e4b1c3c3924f8d805e003a3edc4eb0acd1f363f187cc8e7b1cf43ed4af395ea2bcc2b347af8bca00bc22c476f8f5e1f943b74f8b8bee11a203fc1d700fd1ec63e787b09efb17f430282ca8edb1c9c4c947438eda169c3a187bc8ec73df43b14f898c2e196a7c3c70f046617fc30187249f0b18142344f838c0608c27c0c12903353dfe1fd81e89efb1fac3da4f7b82be05340074f79829605640074f7784ca0b3a0f4c57f03d13dd62be850c9ee718042364f718c0a11b27b3c1d11ecd3dbe30282329edb0fd42224f6583a23d923a9c7cf0ea51f263ef87c89ed718141184f698eb61eda7b3c5811ecb0fd40f547738f561ecc3b940b18b0202c27b1c78b0fc21d727b0c18903911c7e387871e8fa3074c0eb80da8d171f443454f5f84ca0b2a7aec2051b093d6e2e185c50cb51fa62dd85bd0cb51f463f487eb0fa13d660b184530a293d5e1f9843e9eab0ebc7914f5387163d461ea82d29e9f02b40f54f4d84ca0a7a7a5c3c705a53d26021806d000a036a7a3c79f0eb71f9c3ad4f458f3e1e263f387889e870bec21b4f418bfa3cfe02984689e7b0c8479dc26507ee0f8279cc3f902a610e279bc15b03953c7e0e9818703f919862f0845a8cbf3c7c1dc40e18cbe170433040df81be002407047bf8fea10cc3d3c7430f4d1cc639887bf0b711e163e987848f031fac3c04f358252003a799c1d303fd3cc6275850e9e5f010c06d4f2d839e0bec202843703ea3cae3ce8f298fd61d8a793c7f30ed71eec3b54f258fd61fa2791c3f1087d3c8621b8f1f8fd21fac3ce40b183a202c41fd81ea8e83100c1f481cd05b210dc04387a503be1d043b04f1d839a021c0ef80ff08771d6c3f3874c83d307440aa81e8887307440f443b988760ee421c4f1b839a15bc1f481dc9e33073c2c5840503e53c5e1cb840108713c5630f83db0acd) (q (ReplayFast.packedGroup 6 0x13cc09951c3882e0c528e0c57909c546fe00f806ca37b105c8cac3b5232946ee16a9146a373153429751a38b22104c36d91a2a36f0fc41d78442a36b013411551b385ba09843118091050546c632291af8826164438c51ad89b216c28d5c41b088546a60a981e48d17132c34551a78bbe086a8d2cfe70e35468e0bd871b1e4e07da8d0c3b10885467e2ef8218a33b1ba4390519b87ea44da8ccc30f00e5465e2bb8570a32b0fd42215193882e0c14222519184c20b74141518f8caa3e6a7f8c2271fe1463639d85b8a31718cc31685c6a313019c0915187880e1c5a7e4c39b1f91427e20a909ea30b0c2c819518387f602940f2814702a2442c2a78065001e3f6c8ad810b00fd41760b8905c8fd713643f540978142025a8c0c26505fe1094167517f87360bdc219517d8c8a1c6204bc097001d45ee2ab84bca2f3126425e9177897245d62ee845aa2e7056c28751718b2a16b28b7c78f0ecd45b62f08458a2d717fc1165169809a0b3a8b0c3fb22c1459e2778132a2cb08e4724516389ba16c28b0c57b2215457e1da843ea2b702940f2915b053d45761da8442a2b70a640a891598bbe087288fc3f305fa447a8abc4eb0a594556111836ca2a702940f251518616451a8a7c5b1229b1374531514ba0ee12f28a4c15b06a5451e1da8072a28b138c2d851438086038a3c8c7850f2145061a3802b0439444608f81230532010c888513f8c6a02a414f468b8d161c62848c5fb212144f620a83ab087d44ee2cb8f1e8f0f0c74111878722731e141595137882a0eac22151198846446289ac4130e2e44ce79381f4a2631804232512f82760772896c3d5053544ae275850aa25310fc1e7829aa24f165488b512582c210e2891c3b100e54486181911f882e111288ec57b2105446e36d87168ae3164c2d641e187d615c4048814303c144660698f4ea22f15dc2d651158fd243a2889c5f904594446010806ea21f180481c510d893a159a885c0a503d54426287850b005a40da791c41507463c8a883c02b042d44162ec82189ecb15ec7b251038432085c2dd8003045d44062bd81eaa1ff014c23350fd882a0ea422140ff8116031416d81f501fe43ee3a78768a1f3176487bc02104353cd60258f34856f0adc3c28786a1eb165439050f3809e415a878c34702d10b1e02682c6a05f170c81750ef8d261842876c027043543ae2f18218a1d317cc30850e78bae184286fc5e521bd436e01590daa1cb166c79946b78d6e0caa807c025201d3cf62f2802f1e79438e0148456a1c31794017845c84e3187413850df805e116a86ec5d720cd19860168660a0cf00a483350db8bb20d1c10e50d980aa3e2a86bc0531f1543562fb9000a1a7125c30f50d18bee1842867c3210709433608a869f0635432e02890b0a1930a341a18216a18f178c10e50c58a9614ba861c3f71e99430605484baa17f060c09950bd8042011c85850bb8bb2086a85cc5550b5542de3688510a16b06e403450b3808a01b2858c5f90bb23cf6118822f043a3cf410d50af8bca0872856c3cf053d42ae34f8610a153179410d50a7851e086a3bbc021042d006600c81270ea640c239fc73f0f5a11822f7c5ef0eed4296024806ca147008c03644c182a60fe42c08438897712ec2a784c0a14318d435247d38bfe08ca163c2c70fa535be28d8d6ea13f0ea421f509d86420d3a84dc603045d426613685c68a13142422e5097855620e2719c5c10c7135ae7198d6aa12b106422250938da2142a848cf5b0ded423e1e381eaa11b15dc286508b884e42262ce8f32829f053c09947378e6e0322843c023210b175c22c508387ea10e2840c41903f135be28c8d6ea0ff27040bd899ea0fb011c03647e3864e04ca3a4c7e31c4a381c1208e128e6f1d2439b507b8afa41e6286855d097141de2ab85aaa0eb011c3f04e338a36147471950738b2e07ea330c5090cc141c60248466a06b01243e247cf8f9e012481a47cf8f9e1f1481ad0351b151f3e6c5907100921f3a838cd8b08ce1f3a837c49900fd2d9e5b28b670acd3d4e20e8f529f5b1a34308407980f212b47d6506d84ea0cbc39c46b38e161acc38450378bba116281ac4771b113d6604a800e9e9f165c7994f1d8af6079a78ac5950fd715e42d747e78aaa143a3f1c7e31c3208f470547e3848a095c70247e185821f4e2ff822e8eef0abc3bb82248ea71d4c00047cf891e11dc71847c58bee11aa3e1c3ef1e391eee3898f148f7317cc81b47b38cda40d23cdc57d1eb107760e681dc83e3073c0f841f5839e07d23ccc5811e9d077e0e681de83c307340f041db839a076a0fbc1cf03ed07ce0e781f28e371c3438d47178e1a1c5a38cc70d0e311e5e3dd87b88e7f1e6c39f473b8f661cea3bec7d30ef91d3e3e9874e8f171f843c547398fce1ce23c6c7eb0f190c7e3e7831e8e5f1f8c39745b98f8a16e23cac7c30b710f063cc83c08f0f1e5c1e047398f2a0f0218fc787063d000639c80008e6f1cdc000472f8e5e000239dc73b00011cfe39f8000a0530744814506b8bfa1192834c57b1fc53f7e3888fde9f83074c7e04f57882e3d5a7cfc0511f3d3e8e2fc8fa28267075409946bf8e221afa38ec70f0e391c8638787208e471c3c39141e583a207920f3c1d103cd07b60e881ec8c3f1c4c30f41fb83a607ea100c1d3040107e60e981f89f0701447c1500d80a2) (ReplayFast.packedGroup 6 0x2b02568c3d107b62b4416483c917be0a645a1898515ca2cd27fbc1d503ae3fda572c1d503ae11bc5728ff78046003a572cb6315ca2de413b82a712bd2b465ef8b351fee2b44905504584ee2cb2568c4a50ba62b447d64ff787b60f449074f8d84ee2d8a5efc1d703aa26145c0c021001d27260109206930b2cd41ed83d103ae074c4e48985154a41147c68bdf1fee0b2c5c080e30552047441c4ff79392480490e921f0bf23e341ed83d1045e3fdc1674f8d9392261455284a5166a480490e921f0d1a08fc1258b811f46362a4c2d21d03aa075c9108985151a3e3454f846f1545261659a922114fa487455192011392487c1ed83c90ab615841018277053209249068a9b201a405c5438535156e147c4c25221966a48742b281d50ab6154c2b081d708f6121c5de8f8d04962d9a90fcaa917b611ec5e7521da4023e2c5a2521b8ba60f5c2b086170b8e1bfc37e86be958b480459a8ac51551272690089c91689406612a8bb49393406459a84a507b60f242e9869924360a6490e8611155e075c0ea8f8d07b60f442fc85f70bea481c54982cb00560aa45428ab715462a7c2ad85530ac214ac28684fb0a32272290ec1d703aa0f241ed921b05323e3425286990ba6434490c520f8596483a41dc83b106220ac16e885690630b6417388309077209c41d82f1106d486e25292158ba61a6431d85c10c21406625286170d1e406490a9212a43311fc2458bbca42f467432d52158ba618ea909d20116890d36015834ca03348045a29019094a1a3c30b855b07a21c842f9865aa033129430b868f07920f6c14c85df0be64062902c091104d480659a82591511411607c80f315993fde09187d0979700b47fb4bb986ee0694822852a975b17745b74b8f84220a625b7c4af08b12db61578b7095a30f6c1e881d703a617cc2fc82cb01c51f1e34c86108b9f178c90044a5966a2d2490383c907b60a7c25285cf15a215842a98023003e14342b284bf0f8e09ec5b684a712f213ec238905716052db60118b3a96d701d4074809295a3173c544497b967e11cc5a247c794fa008c0108ac1049a2b3c5638f8b08e22b222e7cabf094a481c2e7897b0f8d2b1611f8b8492f7096423a8bc5005e22661258b688f8f415c12c8bce8b9f092c2e747b388fe12445e545cf8b9e0164906827b240e0f241ed829f0aca07542a9856103ae3e3401585d9097e09543d992010a2608fc5bc8b01171e129c27f89788f6708fc5ba45cf84aa12942f9827b240e0f241ed829f045e1ecc2e7864f1f451ece2f9823107920f6c14f855b0ac22d84806901716162dbc297851d035a0eb444c45cf87920f5c01585d9220a3f442e786cb06a5173e1eb8561202e4812252c3c907b60a7c2b2855b07a2154c1eb85610f762dac16584a50496096412a87c70b9e2db45f587b317711f1e1eb856115822b3c56287b38bb217e480b92128b9f154c2b292070ab615843dd83db07a22dac16584a50496096412a8ad1097e0b3c1e4829f0b9e2d143d984a721aa2ef23d9c27b12ed173e2e784751789173e2f6827b0c2a17e44bd8b61175a17642e787b30b8e1f1c356873092f717e41eb8561201a405c4bd85d92427171c902d2010d7d25ee2ad845f0ac214d45b18b0b16de129c28f897a95a30f5c2b0802f16d248145b044a587b60f445b582cb0aa6156c2b285610f76481c1eb84a515a2112c908824d04922aa454d92058bf2175c80b85c70dfe1afa568c4a514fa09ec1e483db053e15942a984bf240a2a7a252c3c907b60a7c90383d116d60b3c2b285530046008425f8ad1242604342528976a427075c0e983db07a22dac06d82cea423484401780231519484654f802116c52dae5b5921124262a349068259045e17e45b45213a4222dac906824b049a08bc2fc8aa8a423484455f520983ae074c90452118aa615949038023097e0f241ed829f16d62b440119211240a2d8a908c023049a08d44bb84a7178a3e5c5bc4b6b8aa615940eb81d51f1a12fc903802107920f6c14f8b6b14fa08fc561822f0bf209645674b6b84f62dac902c4a712ed2dae54f823f16f208bc2fc825917892b465b5920515a12dae13b827b16d52bce57982ab054e2e2a579c5650ab6154c2b08adb05522bca907c1d703a6038a5e0c405086912965e084a509422b1a5e0cacd094e2f02906d20d046a092c549520d96b208fc546520ba41609341208b58a4172da411a8b84a413043406c520783aa075c007520584f22b02901c60500aa3cf2900c349043147fe04881de8c5718ac31885c6a3fb17742ed850aa3f7166c37781990a5d1e863c787a0a3f31c4c30d8566a16f15bc897416382c642da8ecc193032e003a1a6c34d23b147de175805d020547d620f859b033207f28f9c56f23cd47c620f818703f147be2cd818903f547b62cd818903f947ae20f819503f147a62b791e71ed33da42d343bb815a07b2142c55d0aae14ba140c28507760a028f3c3ef010e077a8f2c4e70975478e76c8cb508ea3b9a8f0ce75091631d28efc081017e047a8eec15306a9476e62a8e37048e38322e2c5db0c76171436a51d98bc6087a8ebc42505a31b9c2cc8720859b0b441e782cca053055481451a987f246a28eac5e10e01474632a91d0a3a716548e8c4250e45473e2bd8f38a39b029c0f351cb883646da8e4c4170595471e20d843ea38b))) (q (q (ReplayFast.packedGroup 6 0xddc58b8ae715a62c32573ca9b15ce2aa258bc37716f200bc544849509162f1257bcaf715522a4c1228a9a96172c5c5468a93046e2a6a57dcb0b15f62aa2581c37715112bde57b8b02962f2c5c127824316b12c5e5ba823916c12c365da825316c12b4e12d8ad296172c2c5c2823916d12c2e123825316b12c0e5da824716e92bee549823b15192bde12d824317092b9e128825b15192b4e554824f16d113fe0c781c4894b1a6c25242978bbe0a5c10d44a58bf227221bbc4ff094a2cbc2fc83770fbf1a6c4e44377894a2cbc023837716ce2cd2252c377167208f411b84a489ff0ddc59c8b4504a2095c252cb2d119a2cd21bbc55b0ac20ddc0de84ff0fbe405c7fb852f15a63dc42524ad38bf20eb411847df89fe1f7c3e88abf820a042c25147df89fe0ddc3ef8abf00ce481a55fc5d307b60f44036801d09461a6c3dc82d3076a0c6227fc377037a010c023804909fe1f7e5c08b7d119a2cb227fc55b0ac214b41ed83d107ae2b1c37e82d3071613fc59787df15ce2f5c5e982af06d214744d047df9696074c3488af70a360da45064691855e144e83f892c89ff156c1ed83d105a615842968ad3161a2c6c5928b2b0a320abc4e0437787b60f442a985610d220ddc3ef80030086011c02282c9161a2c445698241046a0a9c5908b0b21b611245818afb1652144c58b84ff137d1f7e1bb84a3003a481a1bbc8cd0d2207540e98b09008a06740cd837b06ee2cb43ef8b7c919b00845bc47df8ab6158457f852a8d2323340018023003a128c3ef85bd0b821a443168b3b16022d0c242861116891a464668003003a128c3ef85c10042008c58086910aca154c59f469189460f2434d869123262ef23efc8cd0006007425180230aca0f242a981d703a61f7c58084b91fa61a4418791931686036455f4fd38aca008c2a9801d0006128c59f8b01822e01c257fc69b0ba643423efc071119a000c00e84a3004615942a9811706120bfc18684b90fbe16ec31c47df919a007c0108023000605c41e483d107ae08bc4e486390bb60d5c1db838b0dde1f7c57f8b00919b23349034bbd845e2ef259fc4b90c7d233602488cd167d2ef65968b7d965e08ec5a24b3f968611dc59f4b658a3e27025b1c5fb0cb92c0e2a985610a1e45d2466c0710226045c25180471606177c10e834711992c0e7e9921517012b262e0863a919b01c4089811709460124086897b0aa615842ef8449043a144c251803302e2156c2b0852d065a23345738bbd16062b2403a8018919b2bf44668b3a95ff15842a9850d0ab605c42968aff16c623345e7823b16c92d8e5b1823b17892bfe583823b15fd2de614891a6960315842a9850d0ab605c42968b7d16f22c04466c51b09f606ac46652138d3e045c271520f87b60f240e881d7016a02e4013829aa417044c904c01d00d92af615f8abc88db40342fc855b0ac2015480b852f08d948061a3850ea22316440fa4bdb8006038a55ec1d703a64442348c1d703a62af43488bdb057e444602680e297b71a4455e869b17b6042c8884bdb957a1a4434d8bdb22232a24822cb45048e2cba5edc0430fa11a4655e869117b52e2e5d1823f17153eb6795843497b70f6c1e884a3009a0b2c02181d317b6048c06f4bdb894601340218a890d322dba566cb9f09022e6255ecabd0d3a1a642518acd151212545a24acd92f601242524abd96862af45ed86910aca0f6c1e885531f5a0c0418382d3008e3fdc25c8abf83a22b5c55f80eb15993eb655e869117b61a6c7d68ad716962cbc15789c49f5b011c7d08ff709492af608d8abc9f4301547d04bdf8f3e10c255ecabd10d52b36409882d0122216a55ecabd159a039c0758aa4959b29f40778acc95d703144a74abd95022af407a8aea97b71a441ed83d1094626141678bdb008e014402a8379023a2f7c41c82df10a52f7e2ad85610a6a2c445cc8ba90a3e219a5edc3db0d220f44167898517b604745ef4f8d855e20e25edc3db0d220f44167898509462f6c0328bdf966a2bcc41c4bdb823e01c2348c68d0d22128c909804717032cd45a28241165d2dbe5b78b7104b22e125b7c23f048e2e7a568c25516e92b1e2f9921a9587174c2f98fac95831d4c0a249c98ba618424c2c4a3166a2afc07480f315ae010c544497b8bba008c5b744a3930a481c01084a3158e2cd2252c97b1675128e5a284a3130a2cd425283db07920f442e986990c2217cc2fc920705960084904829915e60f6c1e882cb12be0f241e882ed05d211144d744a3894a2b0c25185ff15822b445ed89c904612b464c281d503ae2e045608b35049a362a560cb35158226140ea81d7001e0084563c24d16592b062528ac3130a3fdc25185ff046227242418bc4939317fc30b855b07a21a3490b44a3968626140ea81d717022cd44c28ad113923fdc1ed83c9053215942a984b912ee2b1c2518ac0958f2f141268b62939327247c68ff7158e1214567827716d12b06560824d159d2b464c28b3517be09cc87c8ad09f1b2b3413b8d8a958f3e345634bdf83ae074c1ed83d1158617e44c2822f059e08c406d85531fee2cd41e481d10ac22d9c37f902b075a142c88888eb1136260c09e8afc96cf07540eb800f00422cb41248b3895cb007c0e24ad1a08a2afa561cb3515862f7c90585650ab6154c2b08f8b16fa08d45b34ac397be2cd45688ac3046a) (ReplayFast.packedGroup 6 0x3cac21b4ff79e5607d27f9c8b30dca19547cd842504ca2fc27e9d1d903f93e1e7c3804d21113f462dd90269f6f01441174fab81b60b4a7d4c3d5078e0d427bdc0d5001d3dc60a4800e9e7b0c9435f4d3d872a36a2698c6e720a134ae191800e894312846f74c0d8d9e1c0a5f8c2cb17ae0b3a5f5c02721752f5e026823097a73d1c1dc40f581ea335a5e7c32507c12da606281f486af2da41ab4bc587c22ef613485c69773084c14e4bb583fa3ccc02580dc97573cac21846b98d72171a5d4c4e51bdd2e9e023822a97470c5c6dd4b9f95362d8c05e433b86760f825ccc59d084e1c925cac6590b8d2b6e2bf8ada971709a48694b858b1e07d25c0c17303e12df6134861e96eb009c8534b2587f22c925b8c17b0b1e07ca5b7c15b0a212db62e386ed04520e0a5b4c3d505410cfe19f82a096cf0a74150826506311bb637186ed0b8d2d961fc843896c30fdc180821304ca0a6a327c64f0ca6171a07fc40f01fd2d7655f918296b31c347d54b4b882245f25a2c419154920c617288309687164489a4b3f87da44ba59cc30d227d2cd62eb90aa965f0fbc5814ad18b222b42567c40d159d2cb6024920a965717dc8734b2987f6442a592c57f22492c8620c8f4e8c9719b42f682ab0c2a192a3ccc1d10f310d061fa81e882570d0409545098bc2142258dc02f21512c5e0178ff29623106c53c904f0e412c3620c91ec960f15b426585a6960715d48ff4af38aea41248ff4aef8b2e16b2573c575086a3d1c8ff4adf8f5e407c14c4adb887207ac03b8f7a95a7057c0f64ad188261c5a567c58d22352b3637186ed0c552b262ca84210e412b1e2bc84d70b512b062c88f291e4a07cc1b28716941b15d45064abf814a46a255ec0a720512aee32a80bc956f0e541dc4ab383ea43ec0804aaf80ea00545604aa98b1e05d40f947c385e61f0a552c30908892a8e7d48716953716742138720952f1b448b94a939f6e169a546c187083e0e02543c3f7225a0d42542c6e70e0929c62c081ea941b02240ef48b3884a195438f47ab8dca1eaa35bc4270b3a02f439086510f5512ce25584b30acd04ae09586b69133177c14a821a8a1300b428447c78bf241f426d86108f67011409481b903411b7602386031e791a3634686dd04b2091c69846dd9a7a08fc69a468d981630341208c148c5b302c11a8c088c2734ac6988239181900e60ea81d700711296001846888db1b9c89843d78096038a1e8c043157d0dde15589c2852f0da44cf42038ba61f1a09fc13f0ff604f4407413f828604fc3fb4039804e003a009c4af0f5d00465a4801104062c0c5b78039052e128c02a8203160600e414b84a306ee2dbc026805107b6156c1e8856107ae09645e78b2115de004c23682cf17d614d45f882ab16c90f5e2528b02807300e45cf825316b900e612c88988027185c10183d70ac22dbc2ff83771f3e129412c824b179e2bbc5908b69007203b42ef829709462b3c001801300ea3f4410e834706922c1c35f812706f20a9439b44a584062b321bbc37704b609645ca4377a0322e7a101c37704060a5c54486130946129402a8fa30d321eca309c6fd0c260ddc10182971512128c028804b094a2b1c5c5862d15be08fc56d462d8946012c1e8805107b60b244c2862d15e62db2316c1191071184e30982030ba60a5c2518003043a0ddc54485f9094a0d2486d85f70aa6158428791752431184e10182970946000c85d85d3043a0f5c2b0861306921afc2e3862d1391184e2e98203052e128c001821d06ee2a241ed83d107ae15841c284a5009a08b416786170b8e1b2c35f44a5894a2b445b844a5847e090c5ca4297804e0a5a101c377003217e41018a97151a092454d900d06ee092454d8abb150e156c1e885530ac21bf42978ab70e4214744e486990d1a2a942d48aaf0b4a1c54538420386ee00642fc820313921a642488d8a8407093c1258b95094a080c236c3db07a20de48b49016840712945d58ba3201a2c442fc85d307ae15845d4846d0dfe17ac38a8b99174e1afc28f86af0ba2080a252c5f92435080e36e86130b8d00669068b7116ba08e454b40119692004400c84a504061f7e5968239165d080e2e982910d362b243ef4019894a0ddc1e8855307ae15845498019150e080c54281ab11662a6c5858381038e08dc1b08b790ea6484428684fb116122ce5438a8503562a4c2ad83d107ae158437e852f07162adc1b4851d038622ca101c37700322a1c549855b07a20f5c2b08aa316161bf4297838b156e0da428e8a0c80330ddc101801916162a8e0158b7880330ddc37e81bb154600640ea81d1005a0e9c0b24aa38ab615840e98f81033e014c295420386ee0f242a983d70ac22a14101875316162a3437f83571566143c54fc4fd14fb0ccc4fa4753805e2de2101c37700332a7c1bb847115fe2a8a008cb4906ee2b9c1018b79002241149088489155100465a48ae70bbe0a4410c832d15a62de4017802b004e080c1bb8b0d157a00443a98019092a2bba3a9c495164100d63ec86c48033006424a8b068033006424a8ace803300d403a8019092a2f12008c01124222a1453e8a87150240c4093807500761d4a573c37715120ddc57d8ae7162e015423f8bce962f2b4c1bb8afb161a2b9c2ad8561202e14bc23f8f71179d2c360ea855b0ac2074c0288f8317712b9e1298b2c95a7)) (q (ReplayFast.packedGroup 6 0x345a138c00504e145be002800301b50366006800b01b11ae635c8566a04f17cc813435d88160e4418e916e825f04bc35d42b786ba0ada974d173228d4b9e18e8fe7881645ba38dc40d0db61c6c7f39154a5cb08ac5d3805103814b8e2ed86d4a5a716040a892d28f7f1efc56752e18da2452296fc3f523853fa60bd8fe89fa7166c7e94ad38afe0fec0558ad2a5bb08ec65a52db881a1c6a3c4c0c515650cd63c48334a14f0e4485352d98b36402296bc2051b29470e8e18442a4ef10342c8817324ee07ca66cccd91ff236123c3c64504c21e1a19cc31d06714b560158298a5a702b40f352d187ca10da964c6e125914b3e37084f10a554b3663e847d18f14b2e37086eb23154b26375862a9f9718047e543938ece1e3c1c952c78eca4b1613083eb0e71487e1fa909487270c741c9921e8f4329344c8862314ed0db618e840125461e841b652c3871e2eaa960c57d09ce12f295fc66f1b610ce61f6833925490376006800b01b94af62298030a5771b9c80451a587e644da35ec3ed02764a6459f432b8d7a13cc1954337863a0cda1b8c40d234a0dc282fc70920be1c2a95cc50d0a1e1b3422c52b789ce37ba38dc58d0e35485e1f492169e8b0c741c78f44a56b0e749148b3ea2bf10648af433982860ce2314c4210c51499e2fb85c6a3230f141c2505b883e499a807c02520b6403a581d19121122c0a89fc2c3062d0b1627784ed065501ee162807a9fd3103436d8fe9159d2a368f88187227e2a32959c5df0571009e14d80272563176410e4fdf86521b247ef42b98042087215ac2b9077a0ad2957c6ef031e40b47d08530a55b176414e526d840a49b2955c4e71b154aa636686c917294a9e366870aa54b0fb42b9814303b94a8e200843496e3102c5b852a189d61f7294fd04b22d61c9294ec5f50ded4a6e01790aea5331d743c58334a2df05ec2c7836f22de07ca94bc3051fb13d162188f45066d3d8e02180dc86733d8c19c52958d9a171a938c29f0536009c8635257a4ae370a3ddc7bb0b8d1b1e0778c348d8749c43ce45b78d8e16dc3614b958cae2e52949c00302cd4a4616782cb009a3f72947c009000602da946c591082607ca560c41315814a2e00e907ca223104c8885289a116108c22282c301790d4e2738dc0869f0d4c010834ea50f09ac04e906ea4d702fc93552858bb217541aa52838c8602fc166463b8bb618ea92ac60d24a90dae8b7836aa26746bc209859122650d4e1a78353043540462ef863a8e371b6c38d41958e2640420c8c1950322003a940c5ff00a20b2293fc57d1e610d9e206859115a20d9c0f94bcf8e222f3a93ec025004e0d522ffc2cf059217fc11847db8afa1f6a93dcc3f186608ec61842718006037203dc07b04e10eee2c083f9077549e61f38436a443107c91041618da215fc0b050ed86a643b41a7519d884246721a9c34f0bc60d4a0b0c1611e6149de3b38757036d49d687d80faa4e7101c21b52719e4a2b42141d089050549be025819aa4db021c130827ea4d7166c10052698afa12da933c59b03320802932d08904fd498e1288e48a27f44fc1c2526198c231241288c68a4bf491484d8384a46b48d461b8d99048e370a92cc74f020549563018702a4533d1c21a51658ae6496270cc01d245138167028e1922ca31f2702d255048e094c702525d88162aca92dc57307d2496609e81dca4af08ec6cc4ff183163fc24d6c2f505c226b292acc4b0476317a22ec45d21c200a414c523187ee084491852538832110a0cbc59b032e0802928c0090455493e2ab809b00fd493612a8259047e394a925c23d18c53cf627886e10d963cf28d3c4130b22469c8d752499b4e0d8c6e4524788e6329a793c4131e4d491619083809a7f32140218d3ea4870b841118c5ea48307f40258f3282bb0fdc0ae80ab03c901a6034923d003e079291fcd971a2e0abc6da523d803a01aa89fc603227d48ee3f68ace9fdf010c7f74fc3a00a3f0a27ac4f50acd48e62c78413159e05ec8d34b69881e2da291bd237049e090c6c05237986608dc6185235a46a09141218c3ea46b368412d8c329cb31e343ac4e119cb231cc1278e10a46709446c05231803a0a62793c26505923d7c05f86431e4e4442917d16b20961c7a818c59d206148b616782c90bfe48ae0238230a453002405a47d3808e1f4a5b4c64516d23c9e79391aea44f1ba454d522589f23b02911c58d16952d863198b60a4431bbc0cc8384a43f05cc1b74f6f800608aa37ad04b1ede08ac028853085630ac41df836a8c531bd439246278dae2b422dac6290b6a189a90ec6d12437056c1aa52198c6a0a7235bc0bd0c9a1ada90bd01914193e1e213859d1f0d48561e782a0a4230fa4506520d805214328ffc7e50a61469e79381f2a30715342ae84bea2fb1d6c177917b8f3e10da8b9c4250b3a02f41618f32a2d3152c8bd4ff386023fca89fc04d045d44d6389826907c144be1fb82130d9e0d425b4c59116d1418e0c29062a25b010c036512584261b3c1aa511b82fe459a83fc78d0f02088c1ca907ea167072c85981c4a21713ac3e050e7881e07d279dc1d506463cea868c2b1077e0dc27bdc0d71ef50eee0ae83baa15303142078b84a14f088c6cc50898efe1d7a83fd155077e0ac2828c2111fc1413e7998077176941162ce8f1ea0630f84799807b176940667a384369e57) (ReplayFast.packedGroup 6 0x4aac11b86fd00c22984393807309a6181c37c86fd0bb2183c2e985d7066237bc6238da7251613a2198c33125f9233e26784c714990cc619893650b623c24039935b022212ec46784cf0a76362c6f3937312ce263c9b386e70e4e2652467c99113f2293410284c71b150cc67848331195e3714039830326d2233c0318c30919f389c469936d26aa23044678623089a38b2713c53b0e4e234437388d69b8b0814039935b11524dcc6e24caf91364c342a2899126aa2632198cf0900e64d6c71381c91ee638ac627937312ce32842388caf06623222650cca10662321a9b9c623040a279c9b6926913f24dc62a089f4989f313c2388c50a5fb3c248a7899314ee4dc4536853b0a8e29cc46a86ef243a28744fd8391040a4bf29b8d14f0a8229da9b5c39f26b627ea75cd36b194938ae245847f1d72093c715512985fa44a29aed25300e60fcc18a444180e211048a253578aee42e4285520989a2131442f4f13a6ba3c4a8dfd295237d02ce05992089c4f07247c18e0d9c1a3154647823718d53836713824f04863832713ce27047239526e2cc41036a371270dc255049e386a762d3531cc608dc762444187e615e48ae844126ad4cbe2c4932ea4d315f4285855d24d2045425f536f8afa142a9b6c4d90a654da69b4848b26d738bc1278ec0a6d3329462e8c9508e208dc6598fa118e53c2618491288ee7362c76d8f0926ce006c27c8773089d4d9e6c58f0906623b229b2c11700e54d8e82393618dde1f92945c5f5008e426c2eb85d30c1e17642df86fd0df24a2c18182fd09764d7e80784e695cb2b9483e529380164a4a807c53309b215e48a3831526aa4d642b885ad082e4d7c2ab9195097e02cc807920b039544a61f99128a6af10549ab444187e6106c7da844105fa1972617cc2f036a122c7604c2f994a325423881af19663dcc617535fa2e244dc37b535d89f23b8a9adc3f1265a110a9acd32d236d44ae2bb912aa6ab15dc9aa53578ae21bda299c5790a6616a29aac50b0aaa16b29a9ce3508e238ba7e9c4191fa52cfe2bb8f3095532cfc8098aa8a6a30bc493c514986420e948a4534f8846167484581fd02fe3dea9a6c4250e3d4d2e2fb8464a6930fb40ee41f7881607da945c11125154d1e1fa9252a237052c88d53458aee2bba5a2c3f3168942de1f690b6a6870f6c008862107920a7a8adc3fb22b52bce1f78af2a68310344cd522987d248a299fc407080610044d3533d87de077a534c53b0a8229a290ec3b324394cee0048003017548a691481dea17f052485f524ba496393c11f8c86a49709549254fc7880a3f1a873c0c521cd11ae029846a8167002400180b2a63318142e352eb8b161d643ad8f290f6e07d407885a681e74bac98c8c0701e6333a363c02908b103e67c1852a81db1b1c0768c0701f2347299cc25304723992137c26f0c3d0d5e1ab8456a66f16247dc533587d23ee2999c05303f54cc62ae854f0a1d24ae49587f2a65f2a8c2d3532d879a0f0c1a840b7801a001c05b532b825a059a828c3f70536414414f5329880e2d627ecc3f11fb1053e277814ea64f30d46d882471b2d2b9e1f78ae69c93437c14784ba991b3234724532587d2077a991d0df09754b2630092c908d549f62a3854110093fb693e8feca17f13cc85f4971889a25c2988c7af08aa3ec42f08354a49b175c22d4357805e0d5a07ad31101e932369268c8d0482095c6304c8da49a31a411e8c8c91b34c5c5e0432381122362051c0a3001d053e191814ea17f0c8c85f5303880a10da1a3c347260503b636380ed01e230f2990c56f0ada243a92bd2571b092e665cc84271ee607f25e2c3f71789246e2b7856b12353dc60128f70a63f0b7c702531d8bba115298dc01f1ee201ba98cc0ed01d22fda98bc3e907ce23aa989c0491a2f008403646c79a2e1b1c6d752618116021c46e4343804244b219dc343067538967129315262608ec1299260a62b389412d824524c14c4e62682471c0d38967129313046e093c93053139ca608e46464e259c4a382c1218c5286af0fdc014802d06ad4c469888cdd01e630f2988c0f701f22fda07acdaf01ea30d2724d3111c86392412d8c5ea6234c4463e824518e94c4612382431cf54c3e1c681c8903f0c8c0a4813285af207c16b53038f5e0d242884da38ada2892695cd2b07c1256e15582a71b4524ae3cb85a685af0b5c4ad82eb106d207e17a93028097012c02181c69037206c17a892a9037206c16f881e92570b844954a71814e29c2986c54711354c2e266897ea613162c20287638b4e1d8c0fa53079f5a07d28aac40922a94c162b6856b1491490e0309242a6070b7c174882685af0b8416b882aa6034a948098b70a52b002c001816c83ef163c0bd81f68d931b2494a52ff965e3d1c93c4b038122188c5814aa588362a9297ecd85220a370a552c3f315490ace16b82b28f0f103417683eb0e1a1e1a97dc29f00564562159c26105654be658d919f1ff212ea97bcf7903954bd60a1929925490a26144921ea5e70c7496252f19ff2441c0f2437387c20dcc164439388160e4a977c57f03d54bb609783e081b303649374ea380f63a8a1bec00d06f93e3e055815103c90df6213922705a20682097c37d025d0a2654d83f524a6109c2ce81fd06f6490484580bd03a21c3c09783e100f60a240f282d11f1d4bae66b8c3501ce)))) (q (q (ReplayFast.packedGroup 6 0x110613284f70662175c30785d90dfa1be4394872d14c211b422084e901624512274c07100b246fc54f81c4888301c42e985d90dfa1be41aa83f723ba055c0dc82a100da110470c446d89d22022216c4c305ee1974394846d119e0e6c1ca83a1085a202437488b513b60d547d483f723ba04d415088ff010204542b981dd10a21d7c03092588cbb234c617824f190d11b6394846d1ee60bdc404865d00c6072446b480987360e544fe8a7714411cf637c86fd0bb2183c2e985d70662081c4c482f70b9217d439e83530e5220244c882ff08da29bc535887700c21972535c39b0742235c90e89fc8cbb16f464487e90dce19724c8cfa111a348dc6c28d99047230da404c729119e0e6c1d08809246e3e0c82581c90dd2235a404c2ff10120184627823711a20b044c88471193a19a464f4991995619a46564809908a21bc90e8808919f38ac4c8473d8df21bf42e485d90c1e175c19882070e7a045c81d8a6126aa1ec439484e914dd1ec62eb85d926a61ec400f907d1d8a315c23882371d811ec62ec85d726a64a1428889f5073629f4760401b8036083a3d4c7b10fb215242db8517206a3be239ec5a10e5a0d4c08b84e686a73ae42458c5d192a333400d839b0b6e3f5c107420786620bdc05985d70ba6183c2ec86fd0df209cc1a98c4b040e0c6c18988cf0c4609f43d4873d099e1cb4535824f18aa045c0888d0698ab32f48668c0494d73b248668cf8919f113c70682c1119e324464448cf849e31023d4d36d26aa292239eca6b24d22932227c117022216c425d88cf1bcd081e19885d70ba617642e486fd0df2081c7448e7d1c3611c411b8c7f1d2a392c9b09034840f081c102862304fa1cf43d4844f0cfe120c747444f9d4a113c742473da3c2093c63b8c83089f113c39e85b68f531ea473a8cef046e044c00e907d1c891ea6238844f0f521f642db8e99165a33ca625c2f718aa3854238848b1c2e40ec6254c5586360c4c6508c931c5a120c2458d8b022e3152650ce2f0906122c6c5811718b9324e334867f1b16045c6498e2109163132649d237058236421a9c3310166175c2e9860f0bb21be41a98d8705ee122c27c8c591c7a324c70e4c2f9c5e13e4720435386620bdc05985d70ba6183c2ec86fd0df20d4c1278c2f1e26321c6498eb709f23a3a649c2730636045c08885b1097615043d04c879d7213e46664c2f8df21bf430785d30bae02cc19882f706a6093c6178dab09f236da617c273063630bc866811717ee09f46204c2f985e120c27c8dea985f374413e867f19f6044464c435391a6321c1a98bfb0cfe120c75e435384e60c6c617811704fa0d4c648c48b1d79321e73f84f91ce930be18d90cd022e33d4245835297f73b1c27c8eba95cb406478d4a77864244ba220c6fd0df2176499685d70ba616fc2fa857926da45c42b88441248a1bda495c5790b59234e9128ecc90e3162449591868b47045c0364353990e13e464943318c1e298a059c5d70ba6183c2ec86fd0df2181c198835310ea0184059807111aa4dac4c885470a7e151453b8a7315ca29b2059c60f0df20d4c37e85d90bae02cc2d18a730dde28741c8935913f502ce30786f90ba60d4c30385f50dfa17642eb833110ea01842df85a314e61bbc05988710fca08c4023899090e3395c6308e4f09f211c45368e510a22056485245a38a7614e453b935514d902ce43a8061143a088c4e98417232a247c8948993010e02cc6438bfb090602e49af8c8a81674d644fd891f10ea02cc4c98205010e33921a9c5a306a6181c37c86fd0bb2183c2e985d70662234c038880900c6151c29f8545132221cc438886f15cb14842bb850a91a7168c1a986070df21bf42ec860f0ba6175c1988ae510e21b9c43b8c2f10e6133c39388d2985f168c1a986070df21bf42ec860f0ba6175c198935526b611042b8886f108a15ec2bc881710c2050c2268d551c9e38848df823919412b9629d853910e64d5443745a386a6181c37c86fd0bb2183c2e985d70662168c439935526b621bc4228539072221c437788508b47150429d854710de21c4404921d0dde21141c8885088833e0c57281c886a70d4c30385f50df21bf42df85bd0bb2183c2e985d700c20cc42d1914726aa4d6c6178a9f0392071422092df237d2a7e7b989910372324453e8ebf153e355253ec4711d86355c27c8a7c992338842388e22985f16c40308c2f0882403c2714c579cc611c472f4c2f83923dcc7c18c4f046e23422d1c6fd0bb2183c2eb86070df2174c198806106a6168c03887e91912315c4648c2f035e19a47068f831859315e64f8c5708e208dc6568f8518d9322664a8c8f0cd2324232ec65d2262313c4c8823711a20b04631cc7708e231e24c8cc8708e23222468cc6508e2318a2d1c5b109d347048b843538bb2134c17c8a6106a61ba437384e90a76151c53488d1143248741c889f689d31b9c3078a6100c2181c37c86fd0bb2174c2eb833111a614ec2a385a314d22344288921d068204d44fb891d26921d7c3a78103010202248f28a4a86a71bf42ec860f0ba6175c30386f90662134c53084e913220d4c2a0853b14de29d490e86ef13fa0e4451049918a8e235a274c60f14c2181c37c86fd0bb2174c2eb84d300c20cc439388d309d201c42738cbc91a7139c76444e98df21bf42ec85d70ba6181c307833109a6) (q (ReplayFast.packedGroup 6 0x1f648114a1b973a09045c149f9891226423bcc779044926464c28b4689f713ec55749858bb221ca469c6970cb5233e3898711263121ce389871124cd20265c18b7b00262e223ecc7130cca199c556829120210d8e1b4851f06c51eee23e8bb08f6312242478bc286c70aa44d0421f87ba0f4c16583d907062f8c5ce8b8317662f841b186730552268c8508f91043d1ea6375852a8ee711f42448bbe8e7b1c4c38885e50b8d1ae626b84dd0d2602e466f86b909ba135c05c8bf70ee6137426b80b90e7a137426b80b9048233523b9c4dd09ae02e439e8771049a334a3b8c0471a2d1cf634b8cd68d73137426b80b90d261a5c35c873d19e2091c674473d84b2135c26e86930172337a36ec5e1167d1ae626b84dd0d2e1a4c05c8f850d7233c467f824b19ce1ebc23a8cfc8d73096466b46ad8e56461a34dc8750c46218232ec3f503c9189693d8253048e36022e8c3f3061611122e4c64516b1149631a86a68a2b10142c58fb889d3106c390420f8b2e10640fe4017802e1744107444f808a007c28a42078a4a44c2059c01b0df217d4308844f000602cc0168023040e4d8c11782310a421bb434c869304da434c30f93311f49081e103844f0166008c37e802f09d11486290847f09223ba2290ccbd08ee32ca274ce1104861a6a059c44f000617d4274846901663ba42418ed689d3113c00d85f50c22081c34f84e9004214849b19353049214ca290c44f09d2008400182070a4217249a945339d3a11c474745218bea11a2274c5f5089e000c299865d08d21ab2227c01b0bea1844274844f0a421a7c37c82070c4a1bf432e86ad26c6122c9258e8e8d5b122c76b465d803617d4308869f040e32cc6428f85047a31ca290c521194a120c65e45218922122c76d444f803611642fa86f9040e13a4312844f0922197429084af1dd23a9c86c823f1ccd148632e801b08b611642be85f50c22081c35686930952148412a8e9c8a43006c2fa91310dc2148429287ba8d5b0954753465d8bea081c59a8ee921b2090c733444f8036116c22c857d0bea081c65990d918e6197459a8aff089e0d4c34dc23718b9197686c8c73040e08f464246258c221994299845b08b213dc24f847708fe333465e90dd175a2cd43498c0519923214665827b0b9a185431287cb0fb2092462e92b104360cb41fb86c5053e1ab45de453388e211fc65244e989d214cc2388dd68167117c23b80b28b9308dc62b45338bea40e46f144e9803617d4308845b08b215f427485c90d36136c299865d00924b24227453389b615f400d85f50c6a0c3425e86a7053a125c299465d803617d4308869b040e43e435c82370492398c74e80470cb91a6e00d845908b617d43088207214a41f40388e630d3643e411b86b88d37081c2be85f50c6a08dc11e86b91d3a4ac459a84f88b9313a486e801b08b217d430882070d36044405485c921f21ae412482371c991ae681d8e348d37429483e8e63046e08f471a83531d3913a6274847721ba37ba2e4c0472456426c3718acd0c9e1a9a299c7ab2562430c33144e98036116422d85f50c221bf437c84770a6613a4072907d00e244b46f790ab12f61a4c2548985059a17240ad821d00e60a7416b8dba8b9315f481e8f310aaa157c27686b921a60f541e783810e461bda299c01b08b217d430880452146136c6f744e989d235ec28d801b17ca2f9c22c845b0bea1844103869b1b161b7473385330b9208f4753469b846e09247338ea7008e41f432ec3072135172622f857d02161ee434d83071a8e3c1c25e82af0aae455c4e045338036116422d857d0bea18441038071047a08dc7538d8b0d364ac427cc4bd0aba2a5a274c01b08b201642fa8611040e42ac3e3869309b6428c89682cd09d20b347268e73212e34da274c23d1a7e3e3475a446d808601aa227c01b0bea12f48988497085b1b842e34353851e2c6a198c28f17d5081e37e8dc881673b6c2388ee88037006c0598a3080370cc42eb85d90dfa0bdc1038353003610b41cd83950742259c4b5889b243a1bbc4c68539131d10b68f08e7508e240ec73b401b86a60cc417b85d70ba6176437e86f9150e0a74216801b23c239d4596844188e239da00dc5d306a61be42ec86fd150e081c19882f70bae17241cd83950742276c37786e913ee20243948e1f1d6e3a3c12784f908e2006c29d8c850f521dc2216c2f7085a0e6c1ca89db0dd220243948e8f09063a9a216ce811cfa19fc73c4353840e0cc42eb85d30bb2172437e86f9131210b42208353089e233c27484d3098e11b443990c1149911b6299935710c2292417f846d1f423832274cebb0916322a236c65d0cfe2fea227c39b072a1cf49ab844f0cba1ca440486e90dce14e450c444f93ea29dc50b43538e5a15041a94441885a1be437e85d90ba6175c19882071312172422090c10222113c2d8846d07360e54274873d93f229dc50d44e9899e1cb46838edb094e1dca236c46d149a131c75d84a719ed11b6267872d1d91110621683310bae176437e86f9088213a4942851113ea0e6c23644e9803e42942d887b10e5a2982236c51110de134c6c58ec706663562220c42d0a8216c4530442d8df21bf42ec860f0ba6175c0598331040e26242fa873d085a045c18c903b0882234c617839b072a08dc236801f20fa315a236c6fd250a276c377853913ed) (ReplayFast.packedGroup 6 0x39ea58cc72b26512c561d791989627168427047bb81a61eea587c081023d2c1620293509607100c21b4aff85fa40ca57cc01305352bd61f78b0295e3004c1ee83cb05fa0a6a576c40507d23d0a574c2fb02012b8e2b783e90a292b861da807322e64d7256ec41b23292b562679208959b120464c4a9f884a2a7a565c42705a12ae611c8d8a956b103c55446bd8732081418e86bc8f13103c3c44ab1883e061c8674aaf8da22dba553c44d1b992a861718e04953f19541674a9d884e47b2545c58123992a1e23a8c3e94fb3d1c0ee4a7788324682537cc470472369a34bc697017929ae0b886d70a6129361f883b12355286e26685a693f3162435649a18ab616b24c8c6d50e1526162c9852c91a7106487248cf861e451a217c42f1b5923366de842f1b5520262cb87d98af616b23eac54b08711f2e1f991848f77108c79947b1891a491a3cac30121851dce21181fc8e7b109c187873187e21112362c40708690dd61ba90528d5f044c91e46198c2e18641674691808e40aa30ac3f52325173668e85a51a4d172e2e58d610a3a37822e5c51b0a3235922b1c3ad038914d63d780a91635147e26284cf1485144e2898de508fa3762289c48f08ee376a27dc5d70f7111261d38f9087bf11241c543d99ee204ca1c5d14120790dde5a3824716610d962fe85c686c7011485a42978e261c3c2fe88d2820b041491e421f821a0d0a092c7130e22171a01ac60d0b8d004e01a8013168211fc545403d8be643ba01ac013004200d4958929b007a1dcc5e8403d802600d494d8021256200f42398b46807b1dcc5e340358026049401e80350c2a1eba01ec013024a00d40928363007a11dc5ce403d807a011c092836306ca010c10f829686cb11dc5c1429788ee2bb210fc013007a049458d873d0f5e087c03883d307ba010c02382c9054e0a5c41c82f5047a26a41d78bb286c7004c01e812516361cf43d7821f07a60f74021804705922f345748b7f17360a9c14bc0f11071087e1e983dd0086011c164804507961c3c0328b3901c2087c5e68ae916fe2e6c1b18bd4843f0f4c1ee82c90e1e038410f8297161e2c4c58f8ad5164e0d8e33b82a713850a5e2ac83d307ba0b2438780e104020f642af829717422b845b98ba50bea0e2c29a8690852f1c3c070829717062b745c6867706ed0a5e2ac870f01c20f4c100829715da2bd433b82a913850a5e38780e10ab20f4c1ec855f054e0a5c5f685f5071614d42894297854e15642af892d1142270c11e81750cee2ecc4e08bdd0dfa14d210fc4791435049600983dd079604940388113022e2d0410f8473167a2c6c4bd829e843f004c01e8043008e011409280710226045c5a083dd0796087c59190f9053e25ec2388b18843f2cc45a083d307ba0b2438987110ab20f642af821f15e22b842ec85c70bea17cc1c5853515f20d8c57a421f87a60f7416483d30ab20804389871107b2157c5a385d90b8e17d42f9838b0a6a1a445a6412587a600f40218045008e004c38983dd0e220f640928ae916fe2c741b28bd10bb2087c2e382c9173617d4153838b052e2f621b2c03d0026011c5bf824506c9049623e812486cb004c2a8855f0ee61eec86f8449240104960928b47043f00f4032804700860f741e583d30bb21ee434f82d322ba0c62092c03d07a6010c2ac80450402011c00983dd07b2157c1648125168e17d42f9838b0a6a0ecc10f8ba515c22dcc3488b12843f0f4c1ec838b0ab2080410f8b0f047a2c5210fc21f15ba08f4571421f843e2ddc5c98b8d0a3e0d9415589a0843f1a4411e8bba824b0f4c1ee803d0086011c16480650e261c442e385d904262e847aa82d6807b008403683dd0ac600f42e5920b021a01fa01ec02100de069c036801307ba0f2c1e983d90abe003c09283df0b96482c086821f065a4c6c09981bd03020d3c2ff829f25ca25ec2e68b7f15962ba45df8b05007a13ea2e6c47116f62e5c11e8bae8b97008403780130aa2157c01a929b152e437a1efc0130ac615444668117022212f43d78035806a120c2388bcc806b2efc23b8bc28027158c2a880130b964c4c4c88035119a045c08884bd0f5e1ec201ac0130b960084024806f26260f742b18035165a043403f800f043e42fc838421f87ba0f2c10b821d0bbe0a7a01ac9f9167a004c2e589910042012403789850e26158c1ef85590aa2157c2f2929b0e7a3f343d788cf1f9617f40ad850f0892123c10f401393f2261401a8bc70bca4a6c3d788cf170e1abc3a9861517d2004c2e686c517dd1abe4c285e5119e2e1c11f8ba08c2b158c2a8875306a612f2009c035130a27e45e3873d0bfa2fb42ac85510e26158c1ef85e51f962fcc4678b870bd2437c94d801317d2185436286af17dd1b161a486c48d5f13dc19686ae8d8b090c5db46af8d5e1b1439887d4806b27e424986090c16096c12380351f0a2dea01ac7130ac60f7c2ac8551005e2c6c2f2929b0e7a1ebc86f8273119e3f2c19685fd093e13dc4048b7717262e34223902317221f2c35780348b9727e44c28aab15424a6c86f87950b961b4455a479593f22a842f288cf152a1cf42fe8ab10ab21544389856307be3f2c55c85e9005e2614555848f154e004c3ec8aad0f9218543ca86af156a111c1228a9c8fb31cf42fe8ab10f5e127c58d82730bca261455583dd0796004c833829f155a))) (q (q (ReplayFast.packedGroup 6 0x369201fcdb31a4a175c6a98331188a40ec01187b91bc237f401f85ed166a437408b8ce300da005403a80451aca172c093873e966b40ec6f0880788ee37b2198c3310d3e2cac6f24331892237b202bc2391b4900ce00180591a4a0cc467180e70066015c29885cb0bf2201c59a811a80670cc45bc845f0bee421459a90df00663e4a6d9cdb30086013c6228de588fe37826dbc23d1b8d36ce6d98d931f1637846db847f1889371611f8da49b6f00bc03782b921be0ecc36887049b6736cc6d290211b7236dc6f6824b188a008c5d84db79b6636948108db90496311481d84771bc136ce11a8db91b4e08e46224da78086042c8514d9980464292194c6e306520e126cac01b254d364638280b30e15363e26b85b09af70c047a64bb783f607e42a58bb68343001c00181a09adf00848264d6b87e644826acd29b0975355e7cd83ad0dd2193432886c90e090db61f2836c9a7f0f9469f4d37881234da5d7cabf22b50a56009829494ef004c5d747b187e229da242c4850f6103fe2c580fe9aab004c8654cf7861a33da644c3ad19112f8e2cd8be28e4b109439240178666005a1eec01321790ae62ec82b887970f2c1ee4b8b8c5e2e2a5adc01316b52a3e0098a8e96bf004c5af4373883a0dca6a3c40921a12db620e8b6c86db0e3c1b64d3f88023d1269bc2df20fd0d5e98e835685230a447244b998b3a2e6219dc0130675345e1c693149a0f0ecc9704be18b322f843904cff880a2d3267ec41b05a133ee827902899f3487458d8aae99ef02a490c4b1d87f62c72630d111055646ba4adc31d1fd10aa64ad923f1a460aa468a4b1f963e08d41258c6099eb10149618b70954f131c553465f85ce197c8d84351874e0d42679c3e9080a162c571843701d63fda579c38f15e533c61f48ae499df101c6774a0d87da2832677c72b266d33a6632823b1951339e1d692ae99c30fa42ba81dc99af46e42d44cd585421a7414c49a18aa62682666c4d9192931fe2ca91d0952b08ec54a4c73a492380a13ccc7f19c231cc669827919ad332e16c84309993444494191ae997b162438c41db810e076a657c58b21cd32861208c5298eb2c7c63a82391c8532562bc914a8c4b189493d8da104723632649c1170b61324636d8fe6991735bc6b54c89831e40b25efc73917bd321e1f692b4990b166495d4c8388d214c263fcc731b1e09dc6d94c7384fa09ec6c14c6987860e0262ec38f25cd0ce61c7833898af026c055800e8e4b195439248ed89a2133c434483381160224476469b8d3620ca62ac8c709aa200a627c4d51299312e7bd82ce9867002400180b4985f3eb40f94c05955e1ebc90e4be58012000c5f24bfb8aea02249144bf38b2e1faa5f7c40305b24bfa5f6c40505ca3cac8734beb88463d3a5f3c42301a607e232cc6e50cb24d325f2c59720c6033c0fd4bdd87ea15ec8808bdd08712f8e27981930a5d2f8637986f10b8d2f761078bbd16412f661f4808722fa4cf25eac72b14d52f4e1d981c4979716542744a7d87d229f4362450b8a1e2f2c2854bd18b321c725e6c57b0ae12f1e2bd9170852b0a2c14a83e0978716540704bbf8dde063c298409384f6024a5dec077004a3cd25ddcf33176f0f0c0f54bb385de2f4c8f34ac98dd22b2235ac04f08cd0d9630b836488771ad428286d481f703ec21d81de8fcf1ba47ce45ef8b2613ac3d444ad8fce445a249c1810316028a1c5c4690b8212720a7c5990dce1c72019c14f0bde00cc61d87af095212446ec414f80661ebc25485e5029e45041c585650026480c91a414fa1be1ebc2ae929b0da240f2019c7af093212a42ae90df253600bc2f28033092601bc007814f217e43fc2894493808e2ecc0248d9d048a376a019c565002640ec85e80331b390e2e6ec8c3b0926376a019c2210f5e12a4256855d005e437c94d85e5176e00cc1c585ef1876090c6df90db088e40f22f7c7af092e4a6c2f285f70b8e3cf423240338afa2eec019804517660124021823d1bb2336c6b08ddb1a3636b4075836100ea1ee42f78dde97772a5c0374bb7844212642ae8607048a0e2c5d9806f001e053c85f81bd21fe36fa1c5d235088e0e2a5d9c04907be36fa5d8c10d22592ebe01590b0975b2eb461d847118712eb6245847f1b952e96011845697430e3c9514b9d93ce259c31189fa973717e49154b97a58a1e7a5b9c23504962a5254cc01316e62d7c11c8a98972729744e0864514b10d8e00f8362972310141f4856f03be1d6c975917a971b0bec26a8fb8971300bc58d90c3215d2e1e2fa801b0c210a061028280814702640514b83813e3d6201cc03909452dfe003900296f74c9c5bd8c3f047e36825bdc259048230ca1dcc39b05d20ee25bbc2f507712dbe1f2917e969b0bbc93c4b4781a647c25a0c26505fe0b3a535c3e516811ab67948f251e3229ac3564b41873a10d259ec59b0f752cc62ca871c8d8b0fa436245af8aa215642d7442188421c8a4adc0bf12b5172639385c8874710541d145c988221722596cda51bfa0abc692495b92b648fa593c4190ba12c7605282989437162450d43a38746433a537c05d05d62aca3a4ca6f1b2909363a48b1d0492093411a8e52963b2c7411b926295f3470c039471f88361c7a1eec3dd15f111e623c8493192d12e605484b89647092c11a824d18d12c7e7038e13047e313258ece430476) (ReplayFast.packedGroup 6 0x1de0588bd300ee25044a28959099a15b449a84070b120f9417a8fb880ef2f4c05891f523da38d48f7807707fe28c405f86d7152e27f417a89f90fe61fd43cb87a70ef22adc4ec4a978dae0f941cd84350f3a3c944fc89d71a6e2882392c4eb0afa2a5a379d18b15e11bc618082650b32109432a87250de21bcc7134e598caa34c272bc183001d394e0c1814703892f4e0ae8153217e46a404d800f031a2f4a728c8770e4e21d246ac8d70e4e23520afc3fb0afe1a440af84389c9f026c03f854f0d2101de71191ef031214c45f187dd009e153400780770d213936027800e9c9711141e792708e87162c3a18cae9c930dd4388864f05951eae3d586510e3d390e65780c524e908363d5934c8417082c106918c82fb05f43aac7550001390636f8b949c7b36543d54e35884609941fd8e23008235547bd9063249e3cca020c17f028e0102717c57922e138b601181ca9c571c145c3870a9c5330cc7ee4e27a3164a446bd4e2387f63e3a710c3b5268d387e18291469c3b162c4a54d47845a170c2dd86d524a90ad611182b51a8e190c36b871e938327044a54e1ba1ce386680991f283b704ec1f681da8e231c447ca4e178266003a70ac7c70d511e361f9878c98970c2c8e343cb8846074c31a83f704ca0c045b08795179e0f2c057864f1e76312a708c1ad1acd270606289c09c1b444487d80fc9c0f3dec9434e0385de1cfa1bec4270b3a490480591d106fa2ed2700c40717b137f618e915499e739648aa4b91972233cc07480f7261137ce062840f00ba0b845594deda36a08ac02890809bd708141c88e288c4f3c943134de584460e5416f8e4287270e4c7de473d8766449219ec40705ce3c845a5428987ea422c2ce84270e1e074c3e58a79268e0a24944807b067a1cf26f0c2e708063ee21b3c4130e1a073c7948f2506ce1e4a110c21721d608826eac2fd07623f621d1c7650fda2b4494686d702e20e8a3c6c30b22790ac63c6878108020b7c11182b09b8f15f4051845320f1371627885c69b67178422a4af38612451a56dc3b3155e487436885e50e0a1eac602864d17162c6a216c6eb0859201e16c8af28faf100c40341e38832166c6d988d283a3062c056415f83c6057c0e88bbd15b6013c3eb4db98b36476410040ad813a02b40074bbb83d20f0c8f641f983d240a41e283c3013e02540fc47b39516029c2c092d3028e1eca1e9c153217e46a45c1818d00ca070a0e8c59b09d615fc0e881fb1e662eec8ec83d3208536de1fd91529b672ef40fe4da78312054c5e94da58ca2053a6c9c18103162e0a0fcd11b1ade418c0fc4bb79ade2eda3d9c1eb078635bc0fc8bbb030a1ecc8314d6f819e41826b2d1f11aa641826aac4231ef607e26a9c0cf23d51ece2ab87b8832306443d94d2b8e5610d2692c7b1051133d61878f6c8e7b109c2ce873d209e1972671c4970b8d2e6684590f3173131867bc800f08a61432622c51d15a12f7e2bc8aee96f3119423385bb000611625a7c45922552cd61c6905c965b18048004b018fba14b4375900095870c849104a77882e4572403c2e5242d1f5e2cd91568fab270c062894c8f9b101c386826107ce2f7a3e4cf291e4a31823e3c04f0f891ee65c1908f00fd1eb6257931c8ef315b450d473f87ce33ba39bc5f500651cbe088816b84d601fa0b2c00f02ca05ac04d92ee8d230fec0f5464b84ca0b4a316c3cd1ea1185e26a91e88be317d400d90aa8bdb00bc223424b8c5a08fc1258d288b6f08f41248c488b6b0f9467745a38d320a6a27dd1db09f639a411c8cbe89f7094c11d8c6a88c310a4695444f87ca33d21b0c20524c90cc62c98ac6846b05ec6874221963600ac28840f98fca03e20dad16b20961c72049c6a90c2e1aaa02bc12700761cba01fc03b00ea1cda019c03f1be600cc2448dd480831f540fe403f807e31140198dd508e240ec6f0403f8066122c6ea4033807e00b40198c4500ae37840498df30bae421c0208da50f8e201a020c03f012637cc0198c4500ae378411080410be2113c6b285cb036a36e46d384fb166a2cb458081bf08c2371c3d683610ef106d601f80931be608d46c990db1b6d015e0198c452076024c6f94033807e024c6f980571b26436c6e38b4f005a00cc6b28d55066100ce01f80931be6015c6c990db1b8e06d402c8b4f02e207241218da514ee013401982551b71015e0498df308fe378486c8056812700fc0498dc70a6a364c129823b188a1a446d245358bca4502049c03f005a096c1288245188a364c6d28d6f0bca437c0ad821c807f00fc6f98093092a3112049c023012636e401f8df308fa123c6f08ded0092168a049c0931bc200fc23e8df28127024c01f8df32072181429a40938126311229ac2411b49024e01f82591be500fe01f8db90126378481d8c4521b23712049c03f1b7236cc6928d530a6a37b486e8ce3002a024c84387af188a092c6c94093a1ba338c03a80e90bae127c2578df901261d143e6803d0c9637f229acdb3007e36e42eb84c30a6a17cc2f68023210e116c24f84f70e7e369411a8d9321f20ae43088ac304e60cb436886651bf238042db85b50f921f5a29acdb3007e130c6dc8d2501e214d42f6873f8046421c83e811f20fa011c2fc922b00de0eb424981c48bdb11ec62245359a4a36e46fe82ab1b4a0b3411a88391b2614d408f43318486)) (q (ReplayFast.packedGroup 6 0x45946778a568ef32a7441f416787d2059c26a8c5522ca294a0b3cf1b07d223248b281b115d2294a09ec5b507d200ac561813d267e059c3db87bd0eb61e9c908843705f60b944dc416780562b0c09e933f0b6a15bc0b392170ef2291a0b3c2fb05ca26e450d89d4827b16d42d0805521162c94272827101ba3f8454e8cdd02ce02246a88a3f027a22fa47dc42304ca42fc1d981891f823dec05f8157038e016491882d5020123d63da8f29195e238246dc7bd0f4e057c47e48c589aa133448648c3899a2422356c2e5160516d602a8916805700ac43544ff8ade2e42015c4d11016168402a802b256e28c446188bb14ce16242d387b51e523c9427f8caf0d5a3e144e28301199113fe2c485a70f7a1e9c3db875b0b6a151c78d86c5111e04d449a838d071e13fc49d48c38ade245a2dac8db05ea16d245dc4eb0b321b9c6428bd11e8214aa451c4731bc51f7606289a8872f14bc295818d20ad0db624c91d90167230c96c402b80aa202c275859b03a62b2c8fd802b10021f747e086d708460e5c1b6402b90161ff4275859b03a600ac21183011e66228c29583970b4213840598512872f15f451a88c28057015456584eb0b36074c5aa83970afa18d451a856709322ed41e183cf11864b648ec8453015e22ec286802b19a9230e3758a229177114c05784ba915718343498bf0910b437c14e48478a82295a41fc5470a822312405c54114a920060c4859b16011ff647685a1256d1fee2e185bb0dd61fde36a87008f2f13343a1436da6420db426887970b1220fa3cbca2713c2241c50189b3141a0c741c88cf286db4c841b68589230e1fcc3cb84d10b4d0db699f87f70ff60db41cd8bfa86db26f41b68a0a8ff727a43eb89988fef23d447d890106db088c1b6439789d647ec1cb87f70a8e1ffa3fbd321267e202c2c487f707d21fec64387fd10020e3c2628a931a551fee2a387fa8fef151c3fb480b901620646438846872f13ac8fd83970a8e22ea1cbd33f26420e5c2c484d10b4e1edc3de875b0f4e221490883e919de0b944dd488591062f5447c4397a67e0e5c442843507d22482442c79f0eb6151c46188ab141a2212421d211128920fe2d38a971545201678086671e0905960b2880508e62a1a402cddb091a30ea0b2cdcb1b9e120461c413f827e2054402813b1085053686f9175054101561fd8055029a05942bf8ad302aa07b404d807719091d8e43484cb10b507961cd8395107d05960b28864829b01540a681e48c53171c30786cf0e01079693e816580aa0fec0f2857f15a632140a6815500ee026c0f6414d990a1b9c2cc84eb0a56014c2bf816115a60fec314814d02c918a61fd84388587162c3b141e580aa1b9c1fd85a10c520b0c0c681e48d2303144df42c380aa1b9c2988b77009e01247c28b590b420b0c34880ed09a20a3c55ccd9f157230f2378cd051976039c6a242c3816213820f2c18318ae07940c18c57153a16641fd8151037201dc7ed80b11c9e037c3788fa709ca0b0c07a4b778dce16645ac852f09e62dda314c0550dce16641fd85a1178a02c426884e117a618a40f284390156438c2a68dcd0a56122c029806b187918a62cc83631912014c82b86291f01322661e847f1bb12f4e37380b10b322d6429785310d2213cc8718c571b9a01242458c3c978b2b2c02a4bbf996a32e43338cb69753186c03e849c8e4316f43908b6396c61c8a5d0cbbf1f0a3222432c54110c921762a0885c95870e9c561405580aa21aa5bbcc570d212d662a690c4867f0f5419f46378c6e18bc2e34b2589aa13345214af1a25e2f12566d1e3090a2b347674ab7880e2a5e2089340916f3f6c03f4397872e22dc1c788aa842b085414e49dd89e214ba1cbc397073a2772535c56b14a928d68fc8b8a944713ac364842d08a24dba3bcc5890ef2169c26a8a4291473e148798f5e8f4b13c435f41af801a13cc886415f85ea2ada0aec3e5174101de0c68e5680ab299c0af807701620fec02a81af0afe2c947f28ad3087205940ae856d14890576209858b0b42057446488a30d5a1e9445cc4e115aa37ba451c79d0f6a2f543bc89e28f4b1684027804909c203b418089c4835f01dc0af805501624c144648a4514361ed43de8f290f4e3c640d78b7680ab057c03b80b107f61e942bf8b251fca2b4c21c81651b46288c4518941251a05c488880bf0826162c5ac85a70c861ed47928ad1117226a436b81730a6227fc02a8f529447162c87388a39e521ed43bc8a228f4b057c45d85431469057e5338077146202c45e98a4501620fec0f493050826388c2c584cd14364c243da87bd017e3ca435687a71e3205c44f883e5086a0e3472981c900923f6c727800e82bb162c0628bed26120f9426689e680ef01dc4a780b10b42057433284d5175105765338a3102be47d41fd87a5015605740f2802b14d602c41fd88a313b2283c1c783b71b911e963d28a3094d722a42a189f48f4b02c40af819323ea29ac54b87a50f2e1de451f4a9791922a5c4e54a6b816229ac058815f260a286c3de87a7032647d44648a97134a0e5c5bb4a9785ca3c5c50848a3a60a2a5c4518a48952f2a5c535c5431181228e1f28407099a286c67787bd05ca1e9c53588a2952f0f9420384cd143633bc3de82e50f4e29ac45249d984ca0c0414c41938b36108c79981fd03263dea4a0c4cd1445) (ReplayFast.packedGroup 6 0x104438692f28647022c1914543937e150c45248ed8b122542153cdaf05560a9a3e9c63317710a9e05f8daf054e1f4a472d33b023121c63118926906b188c4b5483389be37ba406c80d0112022c472480da40a203240cc0890116239a3ebc8331032024441a47499fb61d2232fc72b10e10ac61ca82b08c27101c695433d8e520cf2179c7290cbd092e125861282c70bcc07281628d071a0c3eb47ab8b821eaa19fc3f7067d236e0c98a3882cf10140b348d58056296a082c043020910ee2f0843a91a7101461744ad8aee12b245fc58b127d1f4e0908de90fa6367a451cbef131121b620182d924f120c692d8a528f5321a441c864510d90bce4b782db05e626ba331c645145d126e79e86cf0b8d09be24d826e82c70bec41882ef12c1024e0088663268500ae01587a922a2024c0b145a3a36a168a42ec1bd0c491ff667386f48ff716647df81b48f53024c0158cfd1ca21ff21abc56d06ad168e82d92510b4508b6116916b0bf21a8a388c4150e21198e310920e8b9b174c95645b58a9a152c29645a3a0b63dbc6dc406b89d6007c0d9806a8657099c03f401f8046007c28641b3808a01248ab40938056447c04940d9818a2712049c02b036601cc01583b5076217341f981b3227a168403880930c1e183437e80d9088a16d406f83cf2562168c07640d987e6074c2cd8419065602be42e852e81270ed403883b107e644f467e80930dd61fec38084eb015e138431a8e4a815f1bac35485fd0f5214c42cd80d901d9024e04984e10c6a1a8c33185bd04d20a7c14d80af0439009e013829e8b9b1684273802b19fa22fc06f85cd114522fe01583f303664252427c54d0a961ea20d9c02b0616168427381b28c53256406289d68bc71c242f1870a836700ac67e830b117e06cc06f85cd8c52213c2e648bf80560c2c2d084e7005606cc18580df1147349c4278dee9113495c4448245246522266c682371b41217686b852a8a5314a438041b380562c341858cfd0b4201c427388ed187a37bc02e88d48347068c60b81b3186d213e26a87d4909716ec71948438b7e170c30847dd8fba3a8240dc183038d1f763eb8efb0ce63c0a3ebc66d0cfa3bf23cdcc3324791de602e877881271aa404986628f2b228406288888d671acc4c847799c0a2c8c6508c488483300c1208bf88bc7178c216462981c237a44698d1d0faa1c9c31489d68ec731ec63382411969177e14f85df053118a606286288e93003c62b807e8e7b15b44dd46298c8a2542195c4f1065644d42e345b580064014641402b90d600ac51844a1892a122464c4055880a1282015c02b00aa11763958a6680ab01540a7864d05a20ffc3738acb1b4a3efc2cc91d108ba3cf4314445d929e27c4508845d1389128617284a080ab00ac02a88590e5a21d202ac02b00aa064e2da872d0e5629ea02ac5a10056181402a84e7032518163968a6283272b2c8eb81928b6b28f43938a3a89432eac657445d85ca32bc1f292c2885313ac849436d914637d2015c02b14610d5e26585c88327037c01a8d1c80ab135451740358fba24fa015c05500563cf43fe8b610602193c0c98635171600d4351419386023cf45b0864f1626057e35486a70c1a462a02ac15f00aa00ac0c983b30e4a37241ab86ef0a820e54427435797421bd42a08c73109d0a160318802832701540b1c5471005057e0c980550056058c1d985a1180a4c4442e8dd702be4b2c6fd84e10941057e1d985a119ce1bd42708c7302be37ba0c9c02b050a0d5c45d81930dde10a40c986ef20961b445a9807106da10b41348749067636421b6c2130e91064e3688705074e1bd4038819286af015493e4285805601548fa927d0dea1b440388d9103270d1c3a4416380aa168427287631bdd057e262884a81d311542f0835680a713ac29580532011015607484eb005601543688f3d02be1ff40b18b610602193c0c9863526de2e2c3ca85c709621834352419391764c84142891682c703a401586d11176057c275805502c61c9481e8135032615bc1f48b9112a2206c2038ae4832724842c488e111e6220c2688df282c703a402a815f2642058c5c889450fae24c20b1c8bb2642117447a88f282bf03a401583f700aa166c3fe836d02be0994211830103263ccc8288adf02c50db62cd81d30da213ac81e857d26de1e6c5aa8503146a0db20afc5b507d2057c35689c48b6b4c845658ac311b611764848a1b12310a165c882850f6e1d6c42142858ade2e444a18a1b12b1059e2038401127903a62da856f1722253c01583f700aa03a40b3826507962d84180845d084609941fb81d3179e2d84327830105960f2c1679051231617e43028193246205920b3c0e90b6a0fa40158ac315964cfc0b38acb15864cfc39e863514aa0a1417a8778850b1e7c3ad925b0ade4c94040879d1e4a2b0c99f873d0986299c4fc88c90dae06241428b5909791de61f4856f19de299a39ec3e902be059e17a843682bf1e7c3ad9211148903a607485b500562b2c5618a5507d215bc0b3815f09aa0bec21b8cef0802284a0afc15f141d059e2a187a30e9e232447d84d514c503a60158ac30ef24cfc2da83e901d210dc17d813d85ca270a074c02b0ef204f479e85b50f3e1e8c3ad874f1e3604d40708b8b01d20ecc0c4873d085a171c38485f70a6103a62b7932507d2059c46480e901d6))))) (q (q (q (ReplayFast.packedGroup 6 0xc3447d83b30dc6288416f8d3c87b3026c47d8a6707b2245c1f484030ae61ab44fc86d71561287e1ca8a1e974719145314b6589e635ba59bc45d013623ec59b83d99e7246a404f809507b12cde5b289888ae715cc0ab8b3696cb026c47d8a6710da0b6420189170f3a3c944fc86d719e204d459b8ab194b62b3c1d98ab114212cde2b9818900ce070a599c4d51385281e26a89148f07281c4c441e98ade1cac700409b83d223ec4f8878311aa0ecc04d886b0dc6161c59b88f3134a10045994b378b0e100c48b8b338e5a15bc1f48b8c8f071994215816317451bb6490899523e621da0f4c1e913891b8e1fb83b303a6107c1908ab1225e44d437646cf8dc63f7a364c3b30da2341c8a4870b0e0a0c9494e46ad8fea1e9c16f8436856f0ecc3688d0722921c1438583250c1a1bda0f4c1e9015714ec46a409b82a646a45b280ab0136152c83181fb1ec607020f4c86b13e20b9420188fb085616841d981e90d5a0c5c36786c9017a3e1c50e89930c860f9c130908b166e2ccc6d48d97017e0ada367c2e51b751ab61d982e508061adc05e86cf0c86422c05f86ad13123fd43c1875b140f47cc48b46ad89823fb48d441e991f6299c1d98be114b62fe435683f903d23ce4982854b1e3e281c4b586db2616197a503c72b10da380c3ce84cd0a6e3c945678a068d5b1cac2c482e508064c5c99086ad1f721e742668f25159e27e436b8ab114112fe639583b309824c5c356879d1e4a2b3c4fc86d7156225ac356879f0eb647cc260891697c31cac2cd81891b4e4c5c356879d1e4a27e436b90090e56246c48b874113112e8e3968ba297b71b4493f48db89b602a431a8d5919ed1c0e2cc8d310dce0e5a364d22711b501ee0e9870f084e02f454d908b00f6402a328c6e91f361c0c32686510d9128e620c8b471472457a5eac57d18c128e61e38a388927124c0a580a28483090411f825919d92f4e26d92f897a3019c0df8e1682fb3fe40be4bcf848e34a25dbd02700790dae0bd836b03ed2ebe18e822316e205ec1b54281850242240ef44bb89763e4c2288ce2848b091462c8e39048e383a099c3c502652e56003800303492e46087908a80f701ec9764b038216422a122c2450476094c63742459cda08e466142439722090c122825b18d5090e7348243197d12865ca84a116052e56241848f0922326a5c8cecb191e091c72a4b1d9a9606b460b4b17996a11f46534ad1805a1162529d02f1fa21b524f4c00517b526661e7826917c10a8698e82a0932316ec3f48bf0900301440e447f18612427a2b9d1ef217e35ba1ecd0630a9a152c0fe81fb079a033c1ec8d6e82730fbc130886d0f3a0d9c2b983ef0f3a1e7c794875b22224a3499281dd00760234041813881774cec05d8f7924191efe1e28c6882970c9c0a591668d871b0c36247938f3e2b7a3c0c4c302351df61d6901a8e930fbc8d9473b87223d7239cc2750f2505f658b919f097d04e609c817c8d6320048f7464983c2050c94c42b38f020aca323cf790385189e20f8a8c8c130bfc1328bae8b730bfc1328990877f02946b78bb7030a1d220f3c15103cd0dc62c8841102f61b6c96d83710fe20efc89c4575880e1efa18fc3ad1b260722156c31d071e3fa212fc2e925fd08263948574811f189c4f4408587d22e42000c2df07d21644203870d086e1f243ce879f0f462c746708f291e4a1df4042808f251a07d48d78ad1024e00ec3248647055a0abc39d80010e720d9c35885b9063e08241cd860904bd15d62c883e90aea101c362922911a629f43ce808f024e3ca401f81f493232d1c529487980ca003a0a4c14902ae003a388cf9b0dd20eb49548704870b1ba421282ff04ca0ca41c28b95078a0c9c4c846f390f205ec43f42118422003a013c60d2316009a329c60f0c9d0dce32a88b30dca2fc2049c30b0126099420b83f313321c44714929106e6194c3794bc5a026439a5dcc5770a1d1fce3f98b708f93101c3ac875b0f9245ea465c8cb08c92e5e18e8c9097234a941cd904896ef1b6c62e4b5388060e3c18e8b9715bd1f3616c838f063a1f32592cb250cea4afa592cdb50d0e37c258ec57526490a8687082a096073b642458cb491971ad458148a181c237fc46588a0962731f42458e86960717f47c282cc9197191446548938446224a31cc5d30c7217044e44b018dce2cc23c8c79105652ba64bf91e710c12b96135800e920f241c48c4adf87ce100c6654ad387e244da565ca630e4e299a561c3f318952a8e062886a952f106c3748f9b226e0eac54988b30ca20f147db83829527106c374913707564642543c205044636023f9c76b0fe64b6a480c30b120122e62d088b89077057449d417782ee24ea0b1c1631075278613589e094a7108c51c4a3da3fa4262140c2ed050128ee567899e9473034c9408be692fb161c52e485f90be479c4be4a1b8c460bc450d4a3580ba30f2513c02b1311288e2c48a6694370f9c97f83bd05051db63b689949417101c9a8469b8d36379a4f4cf251e524a34664817123fd278620e8fd493b30334068800e93ab0ba493c49bf88ba28c24dcc9210e4e247a4ccc26513b24d0c2ef80131c91264604b85de8567102411182b2927b188c48f4907965e2652480ccf5079e448c4804283965e02441414761839a1d848f3490187ea029458e92fb0cb923ee2a388c891eb) (q (ReplayFast.packedGroup 6 0x202c0fe809b10560f6446784db0d8a28c429d8a75123a28644c781cd0f991b168f691ef079a1b221ecc80b105607f404d87b310660f6436285890f2a1fb43cb81cd107e23d450c8b0d140120fe4c78b0d12e91e5e3cb89048d8b1b1452e43d98b063ff499f83d914ce162479087949067202c0fe882b01361ecc5338a11159e1fb448b81cd11ea2622415c1fd13891fc627586b08aeb0f942ba41fd8f762f9c04c8555030a05fc5ea41339e4a2b3c5084041a5a601040bf8e0720c501062118d5503fa051c020855502651ce651b87f11495079e3dd8be701a6152c2ab818502fe2e0c3dc81e7001d1b165868a3286bf101c38683e9039a1ed43db87bd1e4a1d6c3d389f903be1b1493c835f0e710c9e20f8326904b47b41e6818923de15bc53e8135238a070c40bc0671add10d61cd84348aeb0e3c2ba47f1939e263c20888cf0d1629ca3e9c58313d91e5e586891c864f061c0e48a8d00ce0c9c6b247959696298a3c1c9ff145623d491d4751898a250a30fd0990c3d18ae04c862b01a2028c8c4800e8e8f3864854458391f633e440541458ad62632064c56f09fe10142c1403b89fe15bc202858b05e24d44678879d0f3e3ca43ad8f1903ea4cf401d8127011a020c0a280c90e8e1d423b6c51f10651d0e3ce89d48e5f4a3401f911086470c8c93089228b7f1f942df82308e570c847f886f702911c9e2c588ec8def075c4f046ed84620b321a5cbe7030a05fc3dd8557168e034c211806720c61cbc1f742a386960a8a32ec88b0a6e2232301c8e3104a479c494409984d6033424c809900fd17fe2c38e1c8b7f180c29844c1a4560b3224dc2f705da20aa22ec58912f9112629d8a5a87df2b942ff41dd87de15bc0ee43f985fe09941fb8b8e874716fc2dd86f685070fbc14143578f2a200a153c53d1191054e29e888e813f296c000c00102a623ec04f88cf013627141538a27129e103c2c580ff102e2cbc3ac8f29154607d2153c02b0cba23ea04fc00102a623ec1d789c508ba0a9c1ab83a3013e46dc20d89b914c61c9c57a8994874733f472880ff0ed90d5e1fc802a854f271422e800102a623ec1f8849b06ae00ac3f8830914c6127c015840f0ada168426582c309be0a9a1abc8fb075e112404f8357122a264c1308b2f07de29ec3ac875b06ce0e8c50e4449893e15b422443578b160d5c58387b70eb6241a24dccfd000111760008153138a026c67e894d06ae25620a9c8fb185e162c00089c502a6126c58a802b08ba197499088610982243a356c9110b16218c70d898088bb2c5422e46a78eb61e0a24dd1b708362b2a0a9c00111f6054c467849a8c57048408f80650145126e47d89c5185e000422e849b264200ac484885b0b16130687387650eb62ba224dc02b0cb91176260802b0b1621ac5e2878283831d943ad86ec82a7000447d89c508ba33f4522872514c60ebc04f891b14ce133c2e4409fa17e054c8d48095013e2e0c03b80650381117647d8c2f138a117424d93210056216c2c590e70e862ea43b288c50eb6217a24dc09b138a30bc47d845d0e4a00ac48d849b081e162c315854703ea1d943ad886b23e6264a315cba910d5126e4098a070e8511760158f39098215a4224c63f0b422b5427287430d350fe6184807287a7019c43c413982722542159c6a70d52183431541398c8a2532000ca5b056611244e2809b093628c422e8a31148a23ec24d83b3129e0f4c09c802b061a339c3fe8a6707f2073c00043f99bca23f209cc3d311f6301409c43d38ada1e5c47d83d310d50eee5f789168567296c22489c5077628c43958a6705660fdc46a8b3901520c343e9899885673cf47df86e71b4a053c321864d0b8e183c606838d13122b7c3ce82b314210eee1dd8a31089230bc4e283f90e4a1ab409cc1a70936295448b89890272299a1fcc449077628c44e28c2f081e026c5fd883f17b604d448b8cf105b226221ddc449187a0eec2c0816107f230bc4e2883f07660f4c0a981ed0102027403b81c700b20b5c7218864987b0584356c8d509b61ab446a4c2f8136253a24dcf3d0dce36940a7864d0936171c3078700982f136c3564bfb87ee235459c80a9061a136c133811f2286048a224c4491143298c3968a308893296c2248a628a8f1f544344449938a026c5188449129e151c17388a117f32b8c48b48a1899629122a3c8fb07a605844a78ad514d61d0c435444988921c9440544498892151c4504449889220fa5f0c927010e208a224c5990dce32142758bdb00a614ac7c08f8b08912ea626a8742966f06340a44ac1989e208232ec3f10766054c8ca865d079a43b2542c3b31b4a2a140a7864d09352ac60a481ca8b07162c7948ac11e3207d49148a7d02f2005401f44f5a01605fc2ce84272482422c38781d31a4a3eec1da8a7925ee2ea42c184f493f727ec39389fc88db09c4236419183223fbc840409b813627c2345c2dd0d15078e2c0908303c607aa04dc09b0f6228c2268c4d123d1228e1fe807a877f36dc5948e23028e153c1df46e387d227cc2c489f3067a27ba364c0cf0196446c7bc8dc71add1a2e2c486450c461a2a04dc09b13e11ab60548635264633da2b9c3f70d91026e04d89c48327228c522409b8136064c2ce842711f6422c80592410196052483180670766072a1ecc2d905ce264a0c9c09b08562cdc1ec872b0326) (ReplayFast.packedGroup 6 0xec04180c701a713fc43540c78ade07340208583158224cc47685a70f6e1ef43ad87a70c063c6c99281fd04d5020e46f88e7102633fc353879e807728c4041803b018e064c4e240c78076020c48488f10776239a059d3090a2a0aac58c403b8076031c0598307153e09b432a91d10aaa152c106860f23fa1a8a059c0830166162c48b856f026e03544bb80d3098a169a069c3e900821ef43d380d281ab15bc2c580d5054a14ec52380c9140a2e8452041378b0625942b7858b0b06279c06acb2f098a3da2059c0410b060b6406b8935124a23b43a885a70f6e1ef43d3875b264a3c6c0e68b2f03fa251a041c0c7010622ec224408381aa02cc48b858314ce27144f88083131102ce02080d50166035c0e6853b12b21c344a58ba1124a24b45a9893681ab00ec09b891709b603543ad879f0b060fa45e08141873627c209bc4db0082160c06b80d50eb61e7c29d8933129605745d0893681ab15bc18380d4811b1ed4794928d0f6e1d6c2b781dd267a023409b403b807628c209bc1271e521cba01dca631312031c06e803b026e0bc42678ae2826f239c582879d1e523c640b883e70b1614ec09b8c85123904de0b188f0807f0fa401f403b826e00ec06e80c7028214ec18b8a58828314ec0c282a514ca03245398ba1141d04de01d8914807f234c28e86c2807703740638917034e0a944c4856f080a162c27b80e500760bc45828cf10f3a1e7c0a081371e521d6c78c81f5007e4c9218bc4eb0e050b662b7856d11b90b163d38b6e84d7010449241e79e523c94622928c818f031c51841e183c242243a440c781ba245c063826b0b062592063c91703ce0b12041c31707d215bc202858b10da0b643e4879d19e2077c7948f25028204dc0418f1903ea1c5c28e80c70eaa40fa18bc1cf0f9a03260ae80c90f39079e0f38a54858b160c9b8426b93060fa4952875b0f3e0e6c5e041e7880a050c1748cf0830b160c4f74163867a2462097c403125903d68eb894a81bb01044a740d78082238206acb0f2649034e1dc839b11b2184c49440b38b0624d2051c16d03aa141a020c0b31016034c0208a9b076a04ba020c0a3008222e2069c0b3084e1674051880b01aa33ec2c180a3008202cc06b880b07fa035406980dd01ea2b5206bc0a30166160c1fe80d51016035c06980dd01eb061454d40d78082028c06a85a109ca058a06ac0b3101603540aa934f205200a40f340d581662aec02080a315aa168427280d301ae202c06a8f79016603d49a7802303cf09ac28840f5808202cc05180bd227e18fc05c80f50d35034e84580b2808302cc020880b0146160c2d081d30e1e16742139241201605fc0f384ed0aba0ed416284e925d23654588904f2581010640580a30166167421380d32052010482742c58d6e1b3430784510c62179c883851084d74aa405e4195a3063dd20c2c4270e1e074c6ab8ea3017904be6ca86b681a7034c05982c50b060ff4051900b084e1c3c0e9812f2061034e05982c50b3a47442c183fd014602cc213859d0e1e202c2d0900b0afa074c0c2817f025e079c0ca83e10aba09ac7bc906308a6144431d80d2858b2a6c05941e78afa159c24c8bd4816714ec0598b0d14b502ce405853b14b6166c0c49009177602cc53381e7058a13344a088c303d225da162d3210dae1bbc32f932f081a27fa0b1c31702c63a9a059c80b0a76296c2be81d30b360624275852d201202cc38984972039097e0aa857f0f82143436686c683fb0fac38684070e7e41b430941e7814621aa0c3c7d710c504ae162812b1ee9034e27384b6817705642298510814702ec805908b0196418c033880b0fe207e42c185a1014613d445140a38176402c84580cb20c6019c213859d2482202c7bc817f0146114c0188f7925ee173c28840bb830e079c19381fd04be0d7c05d8a0901a61b24208868b143a233c50040bb83ce0d7c12f818701760d2a1afc32712d50d2e40581e706dd097e1938a1283fb0c9c0f38969030e079c1af83ef039a145c19380bb01a6026c50489a508221a2c50e88cf0f05034e19381fd13fd02ee19384070176034c5f78a0481a7097c4ce40bb90160c9c0fc84230f762f9c069834b0aaa152c0c2817f0176282450d8a1c864f2d1c19343ef90160dbe0fc836f064e23fa1b7c1f9168e23f21afc1e707de0a941938a2083cf079c533835f107e124c1b7838f104a263a249c80b03f2239a1afc18703ce299c2c4836f081a202c24981cd06be1b1436488f50fda1c5c36b92a10e711b264e78b0d13611b1659e81fd14550d7e2b781cd081a16241c788250f9a48a4573835f010226dc2d380d306961e02249c80b03f2245a1b7c09b167a1f4a0f3c98914ce2b3c3f6870d03ce0a9404d831d08122d4496241e787de27140f3831d159e1fbc3c786db081a2f9c0b8839106dd079e56787f50f4e1fb43ad840d06b6061c40585830136108c3dd8be701a6079c1a585550a9606140bf80bb03fa259447b89df26a22cbc4f243ef87de124c4d38327875a0c9a249cb4714250fbe4eb835b030e202c21187bb17ce034c0f3834b0aaa152c0c2817f0176124c4c540bb860e046405d800507dd124e0f3891903fa28cc5238a1b14c907f61818a38830f160c405818703f90f661c8871a830f15f478f91f11aa6061c2ab80cb0926052c0be800f1ef2019c95e41fd8f66))) (q (q (ReplayFast.packedGroup 6 0x486050808d061a16843b640a1814202342dc894e81430284090894f011a422c8058a9d084e411406580cf02fe418c04b80670246023406e832d03a6073405d8a68839b168426f4121824224fc0908727014202941f4892d12a20cf44a64121811a028405281d901ba0cb45aa812101af038406b8dfe82431ac48f7812109e6205a06bc53b1725028604680a101ae18d467b84db2182073456d90de81af0234050820b014a035c54289c50bfe24fc3a8856f08060b7c99a40d781420884046820b127e023410580a50ade035c136893481af1d442d385ff1176035a136c7bd0f4e20ea110c08d0416355c06b40a18142023419680dd129d028604688db04da0284518415d956e26cc2048a0282431ac48f691ef0b361fc4110854d0aba13cc1e183cf019e028c04b92d48143253c99f80a5011a0374050806704ea288c052856f0b4e04843588b6523dd048629d84c51481028604680dd014a09fc0ae80a10b12211a050c0a50ade02342d384c30242048c06580810142418c987922882bb1edc3de875b0f4e4a940ae8a1684ff023406e80a50ade1fc422e827f098609d42d3427f8242048c06580cf0142418c323427587d21ef43d3843484db0c9c4a7426b8cc626a2110c1890385056683183d6823f422c8058b99019e032c0bf9063037a025c0b2802f05390296046811f061a245c5ae80a51652182409181190a9615a426180bf04420564161840f0816104c4808a33233a266a131c6e7072e053a110c08d122e0efc052811f061a2d7409184c3023202fc59485692612253a10ac3e505be3f220f4c31d072207a2105c30d0d6e422c80580cf019618cc0bf9063012e085208fc08d15e628c448b808d014a2ca42b480b1157e056453189f107ca168452284cb2612145405f82d5023d056648b808d077e253a08fc4df023d04ae18e83d88177056422980bb00620654095829483fb0e9439541f58e4a30120f4c40b06d5078e1f692f483bb438c150414580060512006c0090019073646d8bd28097101402541af81420fe2000c5170001064e1fa81e2830b16ec3d5403b84e600ea04fc32d013d05e60d388fa82c71cb46f0414b83aa06ba0a2c0071b8d003600687b881bb16e404d40d591d628344b3408d931200ee06e858b01aa13442c1808d101600ec42283b5044237ac428853b1742296a06ac03b10160d0448b408d8076233c01d808d1016160c67e82210a764b5c4fb408d81aa0374072880b0b06088496b89ef0ade162c26785a7011a27f206ac80b0b06088406a4139821a48b206ac03b10160d0406e858311f224541da81cf124203545d0853b123904de882870a81f740ec29840f595ba299a071c777220a48d2046c5c90119035647f820505da03541c883031c25035e2a0894881ab23fc3c388f281870ed40e440c18dd23e6c549838303161f8201dc03b1461029e1f58205014d00ee4c4803b01ba15b41f382e9098a145201dca45146200ec4c4404185f64b4201dc0dd07ce00ec0208cff0f3a3ca40608f1902e2030c6428a5b16e205542b18a108187162c5f68405019a296c53589c5171a396453140c18a76296c02080dd0b16101467f879d1e5207d406180c11e323c9417783e70076160c405910b14ce27c45d086c113f232f45088d3f0bd60d9c0bc86d904c6082a066c53714a90106020886a814f0e4419b4041946200ec53883c707c62a2c0a392d3014e2af42c0804101ba162c20280cd028a035c05f89d903ea0b0c79484c30f3a10dc16a812300ca45e407140cd880a162c53883c707c62a2c0a392d3014e2af406a84db019a02fc0fa8f290e850356202858b01aa29ac06b80bf03ea3ca43ce8b0510da274a06bd06f019a003c26180651f720b5408c40d58b0602644ec800f019a0194261910702320b5428a856b25ae27d2066d06f10f2046a041c1391259012e209840f136500ee51880cd010603542c5803b017e10140fa8f290f3a3f1c27f804b0b060e6c41440cd81aa020c2c5803b017e10140fa8f290f3a033206ac041124a012c041856f008203543cf875b23ce208206ac0410096020c01d80bf0b060ee41f4856f103a021c8f38b4d05de2ecc07d875f077a1dfc127827e8097020c01d80dd0096162c05f840503ea3ca43ce876b0eca262420283e9086e3f1c2b7875b264a3c6c0e68583165e09d406a89e3254a057419783c10e1a29445248d57141103565828b2f149d012e2c580bf080a07d41f4804b080a3ca43ce843701a70b7c4e240cd87d2034a025c58b017e10140fa87650eb63c6c09a856f1e521e747e3838d00964c2406680d50ade1d6c99280811e3604d4261858312ca4a940ae898320f6114c00780c712d5035620283e90b1602fc0fa8f290f3a034e1748436818f06040a540838076035c05f858b080a07d4794879d0b06239c1dc88f6807728c401d891701a6245c2b780c70106010401d80d501ea24945ec84011aae24da07ac56f124a25243a0853701ea24b206ac0411045031e51880410076245c063892509fe20b2063c9170076034c48b8041018e07a44a840c7808200ec41040838076020c06a896f008222fc06340d59206020e041803b01aa034c0208925158215bc410874123d224b42c380f481ab035c473891510260bc45038bf88107010401d8083117e240c4b780c7945e185c42940838082) (ReplayFast.packedGroup 6 0x1b5c6ca86df0aae0304310818302ee0d7447f418386ba25aa0bbc3ed0ade021c140416f8e2203320a1c05501f6253c48b80d909aa15bc3e1898881f700ac53140b58cae4aa471e8704816709843b04055804e21aa015c02b00aa2c9c059402985360a742f38267005212c405a40b3805633f452d8055244e02f43218a9b0dae2aec144832d01f6050c29e887b10fe02cc43e4143804e2aec9138f870d6e183c2ce841b028503ee0158cfd14b6015491380bd0c862a6c36b8abb02de14f42b78177112203ec44e4177912e02cc457416f80aa2aec9138f870d6e183c2ce802b08360cb40138143876a2ed40028217111103ee35e88a481671e4407d4055816600ac20d8055060a40cc1e3837280ab009c0158cfd14b60154411883901a6213202ac05501672a5c01540558056061420d80550caa0c14059903280ab00ac67e8a5b00aa050c0cf816f0056009c3e580df083648bc0c180c51a2a343c0ba86f30e8e224a0b7c02b028633f40a98a5a828700ac1da894f005633f452d8055138a2b0c0a587470285052e069896880ab00ac1fa841b030a01542bf8177029622cc32a91d1060a4a5c36f86fd02de155451e8372829700ac56e8cfd07ea01540bb819f004e296c0a5892d030714f406f8357046a22720a5c1530a7a052a0bbcf9b075644f434a865080ab00ac67e8a5b15ba0154459918f0dae05e429b865d06ba22c202ac02b15ba150c0158cfd14b60fd456e91370a7a14dc02a865c8297034c457405581a622c2015c02b004e0df4518802710d600ac0a5918f00a9052e015814b23ae22cc2ff814f8dae23244a783931421052e015805587ca23244a789c5073a015208ec3011ebd00ae01384490056396437387fb0296009c188832d0239052e0a7864d1b4a16643078dc504c5047638090eb1f8903ee1c88dfc8183196430f820c817716946cf4027804e02ec565402781f6009a05dc8fb004e106c67e853b228e0ed48db83030886273c1e280c1245e286485389f6804f009c45040a587d6081408e4027937e009c29d91d714b5009e47d853b013e27c40a58a3108921b9c7df82d1079a0f0c1e783ff1176009c05280bb134a23cc4b189cb063a0e3c10281e28177245c4c48a1114aa0e3c05d92a4804f14ec04f8177061a245c5088a5506721b0438087a5004d05de4e28917148a26244038a10829714ec0a58a7107860b4452d414b813e1c3c52d85990dce36940a782d102ee2d6432683c30a6214bc594814b03d63e8427892f11706171c032860f0c4905de16883c30b32060c0c68b8303d6153413141638a7a22a2090c1210a7a034c4474121916a23fc090893a82bf14f445241598a7a22d2060c3a9083603020a1c8e101a623fa0a0ca0f01a70e4406941218ade2ad208ec31d0722192207dc179119e232206ec17502ed035e45a888f11520e445cb88a701a7103c5d740c98a7a220205dc75b0f2502ce1e38bf0814b136c0ac8c16814323ac10288f8813341c4233804f809e0462047c1810fc5015e12f90288077024448c4015811a2bcc518803b014a028402b808f093e023400a80d7014200ec0528057011e127c046801509860564069408f811a02ec7f9851f011a02ec7f9842504ca0bfc2c580a50ade168498485a7017e1ed43db87bd23023ca43ad87a71e324c947e3817101020e3426f811d00ca0e1491640578142023c02b80b3011a0bfc01d80a5093e099400a84c30242026405480dd07ee06bc86182990bbe18bc534884700ee178c21680fb0191037604682ff098604841328a69108e2e84064806500ce364403b90c70b7e0a641e18f268193130c08e80bf01a22d0c36b87091f16148200ac58b0ade0052059c057011e02842d0876d011a0bfc06e84c301662d845348f3d0c9e057a059c0dd054a02940a08a691742211c06484c51411015e050808f0166015c04680d7982e034e2678a628177035c05280d315c502ce06b80a507d215bc4e280b314cd023e050808d028613ac05d82ff04ca023c05487250132015c261812102c601940338d9117aa3de48638077238a0f1414c4163813213ac08e80d117aa3de440d4057893e162c052856f007600569848ae30b4e1ed43db8f290eb63c649928f1b00ea00545b580570e89023e05d8143014207d406e808d05fe02941f4814117420e6c5e0879d011e131452840bb8286145c050808d013e02ec46d816314c5050e0508143099e07620b1c0a5099e0fa42c5856f02c627120ecc0a505ee2b8a0a1c0a10176050c2d081ef0b3e023417f85730132232c5aa808d01ba130c0908d910d9a148405493430afa01940338f79043a41ec14e84ab0875050e05080dd098602ec052808d028627140ac85730dc505662be80a90c6a13e446d4143811a0cb446d8a62828313144f14121880a02941f4858b0ade0e3498391df245103762c580a50ade169c3da87b70f7a3ca43ad87a71e323c6c59a8fc68177028405d80d7898a291205dc58b014a15bc2d387bd0f4e3f1c60281408143253c51880a10242023406e832d03a602a417f80d72116402c21390451f0e2e4458180bf019605640b880bb014a0fb404682ff061a0b541488ab903b2100c678843702861e7426782b11429076626789c281af0294050808d01ba0bfc16a8327267e33c40a18a550142023417f830d0fe2035a0e6c6631465)) (q (ReplayFast.packedGroup 6 0x23404d882310ea2f1c43b86450e5246bc04ec7f50f4e0852046c9c5011a28c404e894f07ea43f4208870d039e00ac8a88a11063a07dc9638988813b27140468a3107ea02744aa864521fa04ac49d409d813a023451883f5018a43f45d191a3142102760468a3107ea21d441e864521fa04ac428408d81ea023204dc00114c102365198bc7000228b200ac1e70f3900060bc88c900020054055808c81170fdc1d286f703fa0c8484e8ff1042101564118aeb126100ae06c80b4804f10140974001804e18140008a30804f00044df809d11f62a1452d8adb019900060008acb149a009c000802b13f624d467e809b14b64ba40b14027800200ac4fd805507e62bfc000802b13f6015401389c505c2031467e8a5b195e1da43c287670f1e022c8d2802b13b50156000802b13f633f452d805502c60004013802b13f633f452d8add11f21d1c8f989c50eb23ca45b8853713ea1c444ed40558056259a000c09d00560fc447d83af252e027c0008055056e033204ec02b13e1009e01580271089022e0bd82b480ab33f4224402b80aa00ac56540698a3a30846b682471ad1015601589bf11f6387c01589bf011605e445283b5065a01541fa9147061644dc97889630e76269202ac02b011601a40bc88a500aa009c060893111e6027446a878d134a2dc41c88765172e1d6c50689bc813b022c479806902f222941da873d00aa0cb401380b912c608148f380870a761d7452d878b19ce269405383910d8204dc672408b80d205e402a832d004e027405083f5164e4bc405d88c11136133404582052336362c6698ded01664a3c35740bb8142388404e40a1813a2c9c034809d02f2015406088c11106283484480e2813b00ac0bc832d004e027418588d50f1a451c06b409d82f20cb404e80a111360ed48ca8341082a351c06440a180d205e402a80a1118203fc44740a1813a0fd402a8069065a0ed48ca8341082a4bc46a380a1150e24ea050c02b039e32bc07f87650176294204ec8fb004e015403480a105b6027452d80b9076a339c3fe80d312760c8c111839119d5034e0158027039e32bc07f87650d5a02ee47a8a088143249c1968caf0eca1d6c06a897e813b4c841f58261013a2384191836123cd02763a380ff121d01a604e806912c60274034832d01420fd42c080fb00aa009c05d8121114902ee04e8069040a0cb405083f50b0203ec1da90fd1b0a0e444cf409d81620282034c0a10b020fd402a832d004e03ec034921f0326420c7b38799013a0644710919b1bda1894059869f12d6088c05d40b3840a2a1c618805d116901a619680a107ea160407d80b314b6262402a80a10276034c464858907ea009c102839f00ba04041d58c311f8601a4024814f0a61040601380711899034e02a80a10276009c102810101a504ee1da914725a6339c3fe8f6705aa020404e80770186016472190a7127502ce19680a107ea160407d80b3028201540138121119102ce19683f50b0203ec1da8341228e44dc6a380b30296249a059c51701650486102810180ba01c461840fb9ff2441c0f640d38056235a059c8d11112081434f87ce8143034c47980b3004e048452d80d311aa01540158b0d11061064196802701420e7c170805d0202168c47f822304ba04ec07d877a82772a443bb8b5682032c340cc905b075640b423691031899034e05980270242296c58688d500aa0404069875f0e9e258c45280870b4a47da080cb0d01a61d7c3bf841901c604ec3ae87570ebe1d3c1cf82e100ba06dc2d2817124d60402071c3ed01c6226a090c917138a02cc060805502420c2c3c68635045a0564013807124850486069875f0efe04840a0c53d113504861f680e385b649b2060c055065a0ed4593925300e60f141f182d50c4e37b406080a111fe0e440718d8481830cb40608963134a021c1c8820519b1030606080c9a14e25aa060d1f304c2021c1b040b380aa009c05980c911aa048449888f300aa00ac06987591e5203044eb41218242220c470858b0b4a37ca090c02701a61d643af8f290e9e32bc447805d05c216945f0810281a715bc8f390b711350326064893111e600ac2b780d308262aa445240d38a7a229a064c0c900aa00ac196856f02a62ad4069878d01ad034e2b78747156a226a059c0550056009c29d8a5b11aa02cc49888f301a6271a059cce700aa00ac05988e111fe073c657876501f7248447a88ea81670fb42b78ce700aa03ec3868411024224ec493831d016504862b78055195e1d943ad91e7131103ee015895900aa00ac01381c1195d034e4b191f30eb23ca4060c0d9222102d6551883c805702d401588a0816b02d467e82a714b502d605a802b004e2b8205accfd016a296c56e82a6816b02d401383f320660bf446a80c1234a04840af40c1816a0fcc81982fd076a030417e82d5004e235402a8141129e13541da858719fa0cb406f80d901a603ec4d240d381a628420a0c41b05fa48bc1da802700aa00ac0a0892f12720e4411180df0faa34ca0a0c3b505fa009c02a8cfd0056235406f87d502860504599414385aa161c1968141134603ee1c881e902f6497411c82471a2234b46a08b95256103063748f9b00560cb40608a530e0903063748f9b0fce1c142f986cd0c2102d667e8a5b054e33f452d805501f6050c0b7894f019a0ed405a871f14f2) (ReplayFast.packedGroup 6 0x53a0afcacd02be121c2378ca882bf326c23d8ed082ab077422a83c30e41054e7888f0f0cf63c1a09bc26b039a26ca01fc309146209cc09b815b02aa026c2bb9171232e00fa0a2c5b1013504de0ac8153013604dc26c8144826f0c34184815902a6001c001809b0286072c0e18137075a465c0d24137802a04dc51741598aee026a0a9c09b0b5a1554287850d0bc246b422c414f8af21fac8b4855722ed052e2a790768287324c04d414183021182097c06500ce044c08688b707a504862ca83cf04ca09a45b190f4820f473c46440cb8da22cfa03dcef30cfa3bb200ac09b0cca00c403d812b020e44640708bf317ca04dc097814108ce032c0ff85b1022a045c880801507664c440b28f970242050c3228b930a72295a0a1ced508fe327a090c48b08e232b463282af1821032e5f280cb021e042c8348121002905068f786b1021e15347f1412f806201ec5f98137025e019c22b911922762e9c332812b05ce041c0708143028241c488791ef17c635ba0a1ce8b1c8a19141118a128283120c2388e911c8e3a5c08682af1a7504be018807b17e604dc09582e717ca04bc7c58fa50277318c245847f1d0504de0fc87f1180a0052097c07b02560b9c3058bf317ca44ec88c8b1304561ebc98f41079c5e041a084d2cd08fe12547494107a116032c805817f07a644645cc84270b2e445c3918b9f0b6216f422a803d02c901ee518803180f604bc5a28030819f4c74442403180622c842d8810f224500c603d9345161a2c840658fd301fe05a40678fa50b62042408691050061033e03d934522322c840658fd323ea033c095810708aa437c01185bb046616c40878aa0820f01ec5868b2101963f4c07f8169020e16c43848109021a1c042e78030820f2c841078f730b6204340b2407b9642033c107812b2232165c33281071f6a2f2c5528b9f0bf63fac2de87b1222e294c10c861100f60ed4385407b8f6201ec91381a100de2a8421e8e24820f446433280e1164203fc09587b1268a2fcc5a28137122e291432286650c7e26243118106826f295c48c8a47131607844f9410785ba024475881071a1504ce26c8f14825f15e426c8f6a825744644e2412187662ac208fd22b100208c2082d103233e44143bb82428203009c5e68a5a81a3203404388ee809b1f5c04389108087265453d862314a100e64388944804b23a449e890c8033135c3554001800204840ea83c903a6105c00c89d901a20f44251843f004a232401c83ab24dd00e657e8a8903522c2200cc0010792105c21f80010022188409083db079200649a1829b020a00e40268dd5023d006600083b10fa2000c0268043042e0062000c00107620bf415f830303a61f448b780430201000618282fd057e0c0c0eb81d31e5e156c2a985ad002215942a98001151205f43ef411f8032047c001803882430f2453b411f80324ac45624101961642ec57b40ff97ba026a07dc097076d03d62eb85dd0d55038e34187dd0cee1a2478540d79c1608fc62940c9837a2f4200bc4fd002e1dbc06440d59676095c11e824904aa373c6cd8d8707ba30e2069c51b1bb5000600087a0819b00044d640c980021522060ce11188d02ee619920a816b193c84c82ce81670fa4824925a81630b8c16f8856814f029c056c42521e9029e72091d281430f0c856409f8002297a04bc09b002b245c00a85b122e215dc2a98ac90e1e458c04b9119084e402c54d80bd17222e7c0bf86e50d7640542de861d07c20ff45c3811f0d65025e4a78a5514b627c49808a10802b299c01f914f14b6005439482f113e215d44a78327142100563948015160900fe52d8a67229e245c01f89f1080e1ca41939119012e0b143fa4097a44628ea01fc94f013e1ca42c6809712ca0e6c01f40978af213642d585570e5202a40508ccd2536029c13282ff0c560a6404c800700160f0c8ba8f27012e08c42fc8512814f0fa419e89c4813f253c2c689f1148a0fa419e80e50736082204bc2ff22c60eb420e80c71e4e025c1138005013d00fe2c6803e813f019c97b409785fe09944ec809f012e029c00740a18af212e2046c02714b62f3404d40578ae2026a020cb7d0b8d009e0008027239e2982013c9f1004e46f4020809b0fb215542d884d700ae14e452a40419462026c2bd8aef011a2f1c05080410e5202c2020c0410143028443b404182ce0104099879c814329ec17d80ac8083028402080b1941e2ddc4aa40ad9442113c4ac40a190a20ab4411408d813615ec1d687d90aaa02840aa808d1efe40a428681cb251e428a050c09b0fb2155c1d6857b004e02ac05892d30636028489681cb03922ef471586610b8a12fa055d145013502861d68bc7013e02ac05083c7220102ae1d6841d013e0b241678f5b0fd2445436a870706fe07140e4815100d9029e20e807f05920b3c30d82290cb5028696980ad00da051c0e5409f883a089c8128ff0804f026c8e789f1004e0276404809a811b055478e83ad018e07440e24027804e023404e87d90b62155426b80570a72272a04ec00113a20236013809b011a1f642d8855509ae015c29c8952811b023404e83e507360b942018bab2151027604d80270fb216c42aa84d700ae14e44374027938a0234013809b013e02842c680a712aa1914394809d0e31029e06287d91786037c5d18d228143026c5e38a66813f)))) (q (q (ReplayFast.packedGroup 6 0x125466d910f17ed08ce0d3807100be2fda117c05f183d022e20e808a83270c04050819284270fcc87e41ff876a05320dfcb590ae1053604d81bf04b6053437f84ad030d053604d85b1046a096c83880230466026c0de897b176207fc271907d14b6097c25885cb0aaa16541178247029a07a414e88852536084c1ef414d8046099416983c3083a03a40a683a307bd091e1d69090845f2c6c12341ff84b6008c04d81bf00ca07fc0898117174a11643d782110b76157427783d3041208bc7e2425f8466026c49584e284b7096c11a81bd206a1bf412ec5cb14b5096e11a8253a0e208f2123c31b1f8908f61148ddb08e2373a11ac1bd044f089c04d4233813606f40df8d8f044e41c452d85cb0df61bf425680d3174a08a2115c02302a508a623e84891b95089e2b8854d16b2443c4c242218b2614b42a685ac842f0b3416b42158046115c108c577257108360488d0a84170fdc14f41a18a9e0682104c9d902d507fe8d6809a83fb3a1c2388e92819311f47414095837e15ec21c83c51e3a044c04a816d019102c60d680b1106d07ee4d582e110a9034e0698d62809b1f5c02641979efa065a068c0e501a105f634a817c819f438c06741f98e52282a0fbc42b012d02c617080b082bb4cfc0ae41878bae3f32018c0310135024e0c3809283eb41c49a584a083db175c56841eb82763e940844055805601520f3c1e7013507a6189803d0631079e58086e70ae204847a08b5883c71b844ee41e18a3614646ba41dd9ae6147474d41d98c8a27120ebc03912a907563d79311243614043698459003e3cda068c0d110322572071c6a501c621a20e8c5230a4e12ca026c04d1301073e05490f30d5106b617a81ac83630bac17a896c835b0be417089ae8263072c0d188c8825b04b409881aa813f4a4c04f41ab8386027a0bac1ad035606c46144083810605d45c941ad9a9a06b460d41cd80261ebc86f84a90fb507161b68dd6832f411c82082c88273108c7be8139119640040cb41c197120a720dbd119013501f603e8e4c81173cec04540af815e1c220dac1b50d0219e46d841b59b7619f46fa40198c6a00620d7c59319ad06a6638851d1845021e40c890b010e25e204fc09f119106862ab85ac833f2dfc80341998ae241aa0a9c4590dba115a071c1530fba038c342867f1d51064e1808f7682d309c45d840c980ca0322053c303228e029a09ccf7d08d1029e8b1830302d2105c22283c72232061c46480a7132233f40cf809f032648b2053c0a71ad60c0c20b8731043223240b48445078e44640c385b10272027c0cf85930ae2153407c82cb222a18920b4c417060611141e3873100e63db40c381690aee465c465916322e216c426c899115a24d5437f813902c9064e2d8810d013d06465ad8b5f047e2a3a0c7c2050669061e1d5830300e50136139804d030d060e0c18b4e830b21a442c872910ed060e895802d167d05fe048882e82a7054c402866b0ce23c32092c60d0c1e04920afc2f30411053e0a78c151a6a08e4697414f829e302c11d8c08829f094c5e7412b8256398411c8e308257094c1238e08817b362c99c92dd18cd00fe01f8491091e11dc654403f962e125423f8ee6807b026c01e8643007e02f401f8597007a053c8b0830d05fe0c2416a81370742057c88b812b03062452095c12b0c8a295c059891882bf100c095403f85fe0c340a7803d007e057c2d884d902fe16c408b811500c62fdc61c84a70912310431c8c3e807f00f4321814f22c200fc18682ff0b2a10845809117166206d40cf85b1022e2e1c04f923521e218920c1c3e908621e7c3ad883082ff05bc521417d9fa243a20bbcdf1188640ec6ef403d807a130c2d8403d82ee1c3c0af830d05fe05f46e98dcd1fa2045c01e8c391b9e2cec129825b048e361c6de81831b3505f62d8817d05fe0c347e88117091205fa0c1c287051a0dd48b5417f807a122c61f417d82ee16541868de9022e310c2468df1170e1c720bbc2ff061a057c2d880e11ba6045c0bb4179a22e05a20bbc48b1885057e0af85b082db153485c415f89b21ebc08b814f05fe057c04f8509005a11642eb870b0e020de4312415f89b21ebc08a811702be053c8b0803f02da40dc22b84590aee17842d691970aaa067c287850b067e0fdc1a8416d805a2dfc80281a306f6465c22a8fa523a9057e01f85970b62045408784d91e9e07ec0ff87af079e03a420f81dd206e465c0d0415582aa3bbc28e8d7682ab146428d8d7e829f00fc46440e987864852054c15f159a121423c409f963a06c40d58c1e807f02a41868309145e02a404f9161007e050c186830901d2025c2c985710a9a053c0c7818d01f205542958b8702c7059486f862482ab3e2c23485c30b761b54294414f838614bc29692950e6903a617f8143007e02a404f814f22c20ecc074816302362eb204fc30d013d02a6054809a8243164c295854d0ae1046e7c590d70016000c0e481c3076605b2054c2ff028600fc00a80a9061a046c0908a550c1611340aa8fa5154e2edc6e941559be230fc7e8848b08aa373a090c2ff028600fc00a80a9061a190c0aa81210c8a299a0aac2ff138904862ca8b31160204845c3913102aa05920b7ca470c8a26d208dc2ff028600fc00a8a4501531364054811a82c748d47fd8fa121be05920a7c4d901522fcc08dc11b13d2) (q (ReplayFast.packedGroup 6 0x46b44648029008602140a281170efa096a072d13120d643fc7a94095875a04c2042c09b007615ec04291011e3a04a41e2815122c60eb40f48ff113b2003c0d0800c810b021418f408f9ada30ac11c8d70810b026c0858111022e019c03291010252052c00783c700fd010e01488c90086019408b81110216026c01e816d029602141e98149011d02161d2832100fe05ac1e783c7069e06e492f4043919200a41d281c90262062c0c081570292051401d809b022a13740f481a1041100a6014809b119202140838145022a1374087809b1e3a054488090c9078e0f8c1e1803d0c7e40a47d881bb026a02542bd838d03fa00ec16a81e9178e03ec5c385712696047c08281cf03ae2e7402180e502021ca436d8c8b02f6261c13e8cd081cb0c74200895b01ca10ca07dc09b0af605947c2819905a503964c7818f0f3d021607d80290136232401d9163029a465c0428b8702360482042c09b232e458c0f383b30076053401e863f071a07f416a80e504c2050c0e781d7004a2e740218167010a29b40af8a4884c300ec0a6803d16363ec422a81c30b763e7c3124147828e11f424a8caa81f700a407d88c884bf449c38084ad07462b4207dc03b076603ec0e74147997e11fc7754143828632742448cbe8287122c24a8edc823f3ec40284105820a283a028c051195611c464e4051891611fc76940299192014404d85b10136164c01d916303d2045c0e48131031a050c08f82bd0fca00a415d80f90b8616ec2f785f90e0e157c2b082a30da9050e04d91630ae238ac05786f9022e48d2028c14300a104a60a38f1c80a3232401e809b0262458c715834d039207f409481a500a2234212dc1f7039d091e07a8edc841b2e947bc82148123260c0488a3e83fb026c8b181b7007607a20ecc5bd08a21272012c02511ce188c48741cf807628c20d8c47d187505f60be8c3e8247438c5d28122815f152c2a680ae8323182c6d8416180ba451a07ac48908e23baa067c4d31005032e0c88b731531000617e841704ca0fcc7d99291000245bc7a6829906764562064c1fd09120322020d18b008102a628e85191a2500a67c185be8033006426480288033006417a8a24805303b41198029146a2322014c0ed0032232406780a901ea0edc11a83470da215dc07282d5019613ac0b08429030607b41a29109005208340d886a310321ae207ac0ed01ea151446440f585ea28a2067c0ed1192017c0e78233186d02a600c80e509c1006604d81d904660b5426b80cf003243cc1988e148033039416a823300320b5c26b80cf01ea073c12d8233019e170c5eb82d501da0edc19286cb048e02a458d82f505d61de444a42478dfa05b435f40198466135c06781cf01da0b5412383b7066200643e3825b9b7e370423d8c36848f0b5426b85250c8603b41988a5b048e0cc411a424785ea22b4170889f18fe0f2c45e87f3110d03d6159865301e908d629f8a5a839f03b446482f5073227fa07ac1cf0d5203d4327423381ca03b40384223891e300a10ccc01092a34020fdccc50912328a0bec489187103b68dd82f51461033e16a80ec819b07fc00e90b2804f009c52d40b782fa033406780e503f602dc59041fb85ea033c17089a882fb07ec0668aef268a15340be86b10a72296a0fdc0cf019a4d147b082d500e6039452d82f50a7207ea03ec57709d6455c03e8566840b0be417082eb12c1033616a9147019a033e0678204841b0bd417c82eb12e5081616a914703b30bd40ec41db847a00b471640cf9c3e026c16a80cf032f0bd40ed40cf8b62363c21191ed227609940cb9345019e22ac11e41db85d625ba0ecc2f9145d05f617a83b5145105be7ff809a82d33ffc0b6859309664c72099c4ad013502962c987da8077026c8a7809b235a2914099803b028a0294322809b007a0c3c18180e1022a3d9431f8989122e188c106413381363ed41818ac90b2a106c94f8a4d02660c3c01e817d1fa20864649863f09f6041641a8a0880770c3c01e863f01360c0c021810501c205a478181151eca342c4c5803b148d05a62638a46820b02940998303007a284c0b4898b15a60eac30589f3020a081471b4133813602941878303007a0d6c099859303ce465c2d886f50fd6045c31f80e103b2010c0ed816902de295c27d844d04462c6c72d41db844639c20ecc6450c16088c7358c6d1f4a122c72e4133826600c44a7413394b6029404d803d05aa14e411181d90466076c3118a67026629120edc09b0b62026c01e8233014a0b5408a84d903b508ce4c191271315076e7b2826103b628fc141891283b709847b29127148e0a0c48c41d98c8a0dc2052c30f0606274c04d8303007a076c0ec81331592449c526896311e626ec4d289cb014a265a0ecc1db060607644eb41db81360fd4119910083b3076c18188f10606026c0ec85b109b226ea0ecc09b093e188c263809103b208ce08a85b083b30c3c01e863f0606340c0ec8f991a15076e181803d12bd05a60b48645229e026a0b4c09b060605f47da8a66820329d451b872914e5017602e830f10d503fe49081db1329017602e8d8f013502de0b485b080bb026c1858a4500ba206418780b9016e08cc46440b786160c3c05c823480bb026c07f830b061e3d9408080b7251e353c464805d179a296c0ce8c1f2336037211ac3b50b621a7c3848cdf08fa) (ReplayFast.packedGroup 6 0x19c5d881290019019603f807b03fe01649b2818f0452019412484670a9628bc04b81d5047901fe114818f00f607fc02c936500ce2ec412482470aae052408686110bf217d403f8a2f004a0b3407f82a90066287c4e686db134504362ea801b0e0901ee012806500b20924233822900ce01ec842818f029218e408581ff26ca043203fc11300ce2ec40ff9065070e01fc0c083d2821b0bdc518410b82160444334853280f707fc02c93650226019c5d8818f0452019411682470ab615642ab855500f6212c7c481f7021a3f3c10490f725662264145812f0656050440f4209804a0932086c18f0452212c012810d083a18645a0863c83ef07fc2ed870a80f707fc02c8067045201941248467004a01ec064845902d71784385407b83fe01649b2811300ce2ec40c7822900ca092423382470aae152c2aa80f5174a11640ea820d20521fa40fb816b026e37c423e807a81eb03d4340867d1de211c476f409b8412026a094c129013505260a4809a807b00f404d41e183c2026a01dc03b01350836106809a82d305a404d422b8456026a110c221013506fe0df809a853f261404d42118422026a10ac21501350a6e846809a814b029404d407d80fa026a14ccbdf01350a56198809a85232ee404d41a18342026a146c9a101350486090809a82a7054c04d41838306026a0bcc179013506be0d7809a814f029c04d416d82da026a056c0ad01350a263ec809a850f3dac04d4283a3a6026a140cc95013509fe577809a84eb2f2c04d427397d6026a136cb3f0135083e107809a84d74d5404d42699642026a133cac70135098e9a2809a84c3440404d425fa22e026a12dd13b0135095e8a6809a84ab41cc04d424f9f6a026a124c5930135091e2ca809a845b165c04d422989b2026a0bbc4d70135048e2d6809a823f16a404d40d58af6026a037c5790135016604d87eb03fe019c0378059045a36fa02cc09b00de1fac02c80250246137408980d51b5a336c123823d0452372c0a481770c72047c253866d1485091e6d6908704ae376a06ac025029a11f423880d5210e1ebc1248d8c8247026c01286410246091c6ec84711b99091e23b84831b9501be81d809b0b62026c0128f8500de3f1207fc0ff045b11f42388dbd210a370a0a8c60702a212042468e8283230bdc0c841f18bee3e1480082cc83df026c2ac85510b59077e2d7809a83bb065c3fc82e90ffd073e6ae851b1b7d05ce5478a95155505862fe804f88d20094024804e826b05846c1813518e9058658f82550b6d04d611b824f18bd03fe8388dbe81fb1f9431240f380be2aca068c495091e31ea062cc7d09223a7a05fd0fd20fa1efa006c00d07a5024e94a8468809b124423b8483192d00060c7816100e2063c062809b09ae013405c81dd000202fc02e80f2809b0774000911f01b10006062809b09ae058446481dd00be07640f784c301a2000470680fd0e963ca40268a1301fe024c7ab40ff80ba07640ee81611192017c06284c30002383407e874b1e5201345098f230e9a1d6c07f89fc809b102c5c0400181a2031404d84d702c223240ee81d9031e130c0408001009a104c2c8881914de25fa068c1611192077402f81d9098603447068a6681a3026c0b98135082a063c06284d702c223240ee81d909861744026881901a216440e782db12fd05ce0ee809b09ae0584464805f018a102c0b981f109861da43a780fd0113245c0448a44826b031404d84d702c223240ee805f03b2130c5098e0d11fa022450240c58136058446481dd00be01740ec81ef031e0fd488e861500e6111409a80df071a10540ef81ef0c52031493b899e841314fc2a288670b26465c3ec881483fb063c038400187e607bc0c792971af61a3c00041e184be4d520ecc1d918fe026a0ecc09b178e07620efc071180d07660ec81e714b6163c04d81dd09ae130c518840503c2077c4da41e1813607640ee81e714b628c40f088f124221d647948b711592267a0f0c4050b1e130c0efc0c505ca018455941dd831e21aa0ecc09b1f6a0174349868f03b2057c1d4822d03fe2dea0ecc1e703af08d446441cf80be1e22086c025021a1302092d1131f2e000c95883a70249066674e84731d1d063e26e809a824b0c849a186990bf204940508fb706522bc20c5cba520e235842388d5e82cf39dc2178e9c82bf017403940fb9dbe03ec663415783c207720a8cc7718f211cc63e40b181620bdc434414d88fe11f42388c351b62421c6d5414b8d26138a0a1c09b02861a4c0a4c5f30c22445400d803a8287416407a406fa07216ec8388049004243dc10e806f217e068409740f581ea091c23e8ed2823f37442388ddc822f19b477b84711dc9045677984711dc1044674484711d29043e61b848b1b79042e74b84711d15041e2208e74816734e42388d3a8123024464c847f1d9d02462458471194d021680e9130807b164c3ec88e480772cc40568fd0804b021452d809b22c6009201cca450c462622014cad10a0616ec0ec800908d1009608380b30136164c08087d90fd6015c2b4802903fa00ec01e82d50c7e28c46fd931700720094981879f0eb6496c04881de820f02cc0f3803b020b28c43948a66816700ec517809b179a247c0fe8955020200a420282d514da0e840594101a32e026a07dc4751de1021629f80288087449c04d40298136))) (q (q (ReplayFast.packedGroup 6 0x14602e86a88087310423f8ddd006e122c6204037808601947c28dd100a239a401b823f00b613ec1218ea921be17b429a835304da356c684846521fe1ad483591310bd235f46a481811bf20da40938075025d01466e8807f008601ec5a4934b1f16000c028924c80ff010c03d8b491ba200a65bc82490052054c002800308d20e2c2dd84550a0a060a03dcbe91792175c439406783921bf40df40658086327465f85d70bee0194252845880cb175c5568b4926963e2c001845b00a30294254816e8087125464e848f196e2ab45a480431bf2081c0278601226200a4234800302a5013e03784a90109010e2478cb70c0e2d247c280430492073427d404394b643fc28e8c2c805300a47d8403d807a32c423e8cc4807b11fc24a8eee807700e477f8495197500e62478491198900c600a8144804b4a4c0ba40158062056403f8025002a00e422f8099221e012412484eb2012007c8034039802a00c412b8229031e009401d9087004625ec22c8161007100ee12b802500760144114818f0c72009412b80f5007700ec01880150452063c0a1884b00863e2201dc257004a06d4089862104ae00940284015802a2eb4018807f004a040404c4015807a095c01280150bae177401cc065007200ea00ac22908b2000c568803104ae040409881ab009e00541d6807a809f08a4568803108b2000c00381010356056413f819c807b01fc01281190452063c0a482c7007a1ebc04b403d831e03540a481648063063c01e81490062063c1148639007900c6114803108aa095c012804f00a3042c02880670cea0452033cef508e23b8a028c681022d013e01e807f004a40ec86a8118807b095c012803d009e014406a806580ce00e47544051809e00f4114803108aa095c012805100ce019407d8cbf1dba11d4775406780723c3433a8f0a80cb08a40188455009e095c01281b50285014601e80251b61013e012803100ca095c5928df5007b08a4018845504ae063c012803d0c42212c0328083009e0664339805080cb08a40c79054807b095c012803d00ca050c06a81510d0e0892032c257004a19e433e80d5033100f612b80250072095c012803b80763c443398eb280771a1c3378eb08063009412b818f00761fa40188039007a16ec11480650106019c6f840838d0e19bc75887ad1d1612342398c8120723a5a033c6751d5a3aa438a87ad1d0e291c2268a5680cb00c46fa802504ae063c01d87e9006200e42dd80650ce63acc3d6804f033101960128257031e00ec3f48031007216ec78887ad009e014677284731ded00e601c80510cce19f475a405180723c3c3368eae807319a434086791d5500c6114802500fe1734018803904ad00c62dd818f0ba6175c01e803b0fd2095c114802500ca029c0189147009e232409080510426067c041818a80cb174c012807f0b9a17642eb803b04ae08a40828e3f1dc63434759827705ee25c44b6403d831e00ec3f482570452009401e80650f5a019a032c01b007a063c01d87e9036d00f62dd804e8077063c032803b00fe00941238723079e0f0c2ef803d0036095c114863f015906de12b802501eb2c940e2403d8b7608a40129001207244c401e8468815b019c07a810a80cf3e945d2806703d5019606a8065031e3f44056801b047901960c78fd1036e08a47d28ba51f62115c0019057007601941ac81aa82c3010c3f44113831e052206ac07f02c1027e68d84731a3d013e027807f822601fc04f8249049a01fc089817c813f01fc089812301aa05645d6809f02fb05f424a8210813f3e2c86b811b013d08961128ef11dae1234659424da6962eb207dc6810cfa03ea112c22508e61204652407f845201fc08981b1022608a486e807f046f30fc23f8dda80ff01fc8714225998e11d476f421384ae00946da8229031e00946ff8681164a18e46fb421182fa122c6e741b1892a06c20edc09102de2de2048cfa508aa2e9422b85bb094a00fa035c24902b201aa026c04d012106ce0d98025028a138c03780a90bf217cc2fa85c10b76170c0f4831b0242048c13f8a5b0aaa172c1098bad03b608440dd86ff0521084e00481ff1e5e08943168b6c84131ca451840a9841206cc0a283b50bea048439b85f90be6009490982991e92075488f821314b602a4112c045172a01b2054c055015108265d681b3076a0824108ce2b041b19840e54209804a008c0ff90b30cc238aa0fbc53f1191076e13290dd0bf217cc3d6924d21be001400180e91f550756012831515f2105c7a541b38d3e05120c8c06f024505060a08144830f01bc02b41819cd235241578f0a828f34642448d1e8283015c03784e280b3171c327861e80930164124804500920a7c2a6812280b305040ff8059028e12246de41479b8640ec6df405983fe01645d08021028e1f9481d8888828f00846c48ba1028e2e6c11b8d9c828f07fc0ed4059849201640364141849201640a081b32145050686f824900b236646c48141049201646cc81ff1b7d05060c3824900b236641288dda825f1ccc3ba8224823f09242a7811e80130014004806c825b4c5c939412987d24c0a088cd43092a304a07fc0250635025e0128fc480ff04045bc407b972a069422b812d0421019e0a3867d0cda3bb423f8cc080cb00948a3800d007e063c5188a63004a0642006c14500b2155c2a580650226) (ReplayFast.packedGroup 6 0x560188001000a01c4026400980020512003c001002a138a000c015000200140324001800e02740004007800a0054038801502ee001c044886a800f00540bb800103a6002434f86970d3a0014464802900ba14fc52d82d50986001c61980b9051e0a4c18085b320b61bd40ae886b02061d3c3d180cf1a2e10c2014c05d1461002600281d700520004116817704be00240158ba5047900ae014808500130004116825f00ae001400a8f85001200ac02085290d463dcc97180af069201c4312404183de000411681d3000a005412a87731f5e2cb4236827100fa14bc99581aa8057000411690f32666415a014c001045a00a40bb8123034205647d2805900be04842fa869902ee00540a58001045a183c015804080bf000486b90d504a901060028071259e04ec02082d680b305dc000822d024605647d28005002a4d2c0388bac805300040bb80150052216c20c8731164e02e411680051192048c0ac8179027e01c45fa854502fe026a014c001083211141e38177002a09a41078073000a00a40a590d7201a47242368271210a2eb2014c001083211141e3873102ee00545938269000a02e411681d31192048c2a6815902f200a40038545010d00a62368215027208f2003cc0314fe11f42448bff00522ff2000c007016a000402c817d02ee00540a5869f03e204ea02cc2d5000e02d40008177002a05f40a581f1175900ae1248177002a052c0f8860f0c1a4b3c02c4007800a05dc464800708ae040411a4007816a00b40018007000a05dc46481ab03462dfc0cd837b04920a3409081230aa200a2000c94f03b2299c03580051192017c01584c300020fec06c8e0d01020982000c06b0b220764000804b000a2324261806d01b203ca036c06d05ea25ba036c2ef05b626a2035c01510d500ae035806d002a00aa036c06d002a2082036c005119201ac00a853f0a8a01ec080807480d7005406f800502ee2324035806d00be2b6456b8c07005240ec0a3406d80d6005406f8177000a2b6456b80291a3202546678c330f363e2c036848d1a3d025656b817715b200a468c801510b6129c6908699028d01ae04a809f002a037c0028177119201ac29f886680d7346c035847f180d01ae0358ba4813f027c00a80df02ee00146678d1b1a321e6c23a8c06813f005406f809f012b02d404a409f82ee005442d8d19094e027c34c8d20816b00140fe4095800a232402f801501be301a036ca81150605dc0148f8b181e122460a403d8942076c01f4019835a07040cb40098b863cfc0f140058012296c0a2803d02ee01b48428005002a3e94131800301b61a7c34c87af21ba0a74003908703da175c004934b003202d404a81a4816b071c37e815680331a7c349801501ce006405a86ed05ad02d636782d7083a02d2036c145007a039c06a806d028a00f4349869900120054013817701da02ec05b80ed0012051400a802702ee02ec036803d0d3e1a4c34c80eb1e920b340c9877104f220b2075c14502ee00540768009004e02ec036803d0d3e1a4c34c825b04c609cc2118b9b043e047413c8539105d02de05b81971e92064a036c0ed00da08cc06ac009028a00f49a5869f02ee05346d6406d81d603b406a800903fe051401e934b0d3e05dc00a885300da05340b3406d81aa00240ff8145007a4d2c34f8699002a0b5c14e80a1024a0ae4010820b00da0f5402281cf07020e5442640ed8012093401e40eb8012051401e934b002a009c0bb80bb1759039e34f914681ab07fc0af403d8012035401e80dd8e121c2c898820d02c900f606a8009028a005452d83b3075a00f40b2904708ce44c423290ff00061c042e185bb043a1b54131807f0a3a07ec030885102f6208a03fc07f092a023a01ec3ad01aa00240a28a5b02ee2de401e80dd03c2115a06ec7010f5e000c016901701ba0266095809881bb0ecc122853908fa11fc60e8c53066604cc4f5403d96f21bec2f08db308b2098c5ca815508fa055401e84950a3a309a06ac1ff028a05dc38580d5004645b206ac00904a500e62488039091e147461540b384321bc4088851d01ce30a2049c0bd0166053a03bc0310396008c85940198bf2085a004c24904be0a545d08009174a3e943d7845708aa000c2dd82310c49002600c80570126002400c8165031a03e200cc00901ba0122004c14500322e8401882490c1a183c34c86930d3e451c075903b03fe00240d0822702424b3c03b83630df20164020802105ae0d5406a810681d7092414480eb0dfa046c09040eb821e051434f91470d261a64307860d00322e8401880d51e7a171c13781c9166e072a06ac1e510920e4442040b381d603bc111401981da015c124825f003203540c680b301ea03e62348f730b8616ec05783b30fed03d600c80b301aa09245d080570a9a03e412f816281670514124825f05120a5408d869f03d5006606a818904920a545d08031009206f41b1845f00ae05140d0815f04560484967884f00323d2406e810d0be21a6402c80550165037622f823c81ab089c049c1c907660924144825f044206fc0e186eb0125033e1f48916815b130c0a240a7819e231a04ccce918a1025e00a88c9030a03741174085836230fa041cc1d08fa306203fcc25091230aa007c4970932171c231800e80f7270443340758d222522032c0610509016e18d864b03d1)) (q (ReplayFast.packedGroup 6 0xc446380a7177e00ec28e84951af100660598802802f001c11a4013800600f4008d071000f001c0a2400f8062138c01e4003801200c442180030155001e0c38006801b170c001400b83fe01c2001c06f00ae075c0058031000600341a1800f17590036005800d001f4a6c01490de801b002c0028003001a004400781650bb23e8c30881b30599003e018800e8023000c0058031000a05240b2800f804207fc00f90b2801b00c4006800503d201cc011813a801700c40028003001600440c381ff003e296c00780470bf2428c83e861113920074942801b032a003429c80330a3227ac514839b1b7d003e008800b006200340028013004601cc0078265006200140a482cd0596108c7a440138022002c0018145002606cc1014013806201bc009827f1e91004e0028149001a03fc018801f00b60334074400f806200340028197001d00460058003175a00145c380110a620972008c06f00220eb437f81bb00ae09fc0998b952499004600285d70c2217e40d981348017000c0058011007e12c40b24011801600c400f80cc8017000c005801f03fe01dc11e400b80620014005886900c20212005c03f02ca12bc008800b0c16004c0308c3e8027182c006800503d20b04018800d000a0a0c0c28df480230594018800d000a042414e8019001f126c434400b807e0594257804300620034002809908fe11f46298c03164609f408480ff16ce0fdc0078031007e026423f847d18a602340058afb02ca12a40d3806f14b60924052843b048a005c041802d0145003e23e8e250a362174047400b86ee05ca001c031001e002c001931302f9003e00580031f0a061c838913121fe296c03f80650a3a122424a8ca28017061c9a5400380064d2c124806c800700c4005800f0bfa01d40018011002601bc25e811f20d5004e02081df00f23e1457d906b049201bc0b685668023179486f8b750975000e82b800320d609240208f850022437c0e68af7088e14d41364011852e12a40009057000641ac0208f8515f6029422d81e70fd1003e0208f85001e061c89890ff14b6019424a81a9047601a462d400f801e12a4005801321be1794017929b04362e2c2e38601002209240528053240d004652d8011006f00340fb401194b643fc35a800100823e140f4805b01ca4d3421180291192025c060400f8016003c00885e516ea0a02008c0411f0a01bc01b8011050e43fa01bc2872261004605e81af006d003e0208f850ea602f43108011203e123c2488aab001e011435a9131012600e44334045892201042478aab02d1003e0e890fe801701047c280cb0016188425784ab203e177403a8011001e00bc10d90df0c6e0294300804900ce43fc52d803900d5003e7c280411c0a02f40228b23048203dc434800500a242840ee806700c6314a005c0411f0a002c00780e300c21d8c0278e051646019c629404f9f0a0104646802f21be111c29a826d226243fc01bc03914b5003e00780411f0a3234833803721be00bc10d84470a6a2e24050829104da155435a90ff14b61a34100853f03860d5a01bc00f20ce12a40008041089600dc7c280cb00de2bec702829d048209ec02788cb059a09243ed856708b6148c3b9916e809f381410288691542209a007cf850082032c2dd85e50bc2400457d824b001e013c380400f9c0a02f407880e280173e14020906b21e60924346800b0b7a1794702800f017a0114078826710d1003e83585fd0002079c32d400ba0ae000c005906b04923e1402080cb08b6003c56287da80eb17741b24073835a02c2036c267165501ae732823f0ec5019e024848f04b21d8a024c0d10189011605e8e0516461a2406b404180623662011c0ad004601ac0c390710081008e0358049008a3a7c033847d0046116474885bb07110126035801f009208ac22f80c880d700c4002806b14b6061c05684e31b5d01ae0ff801f00ee145c81a81ff003e003429c806b1d06146474686f90a6604cc4668a2880d7145c81a84711b59019e74284891d3d007e0dc801e80cb023c28e8cc51cde08e471d405f803e00140e481c300be182c29a806514b6019c37e8b2b0b95019e312904701a5019600f81c9075a019c07e822080bf007c0e483b3038605f45d686ff00ce1f14046826b252901361f4812924e6255a00fc04d00de048c1238a67003e41c452d805f00ba378a02fc05d0a36359a02ec00d00b300141048a62809b0514022c03100bd007e024805708be16d2006c14500d6003402c805d20e208f402e806b03fe05aa006c01f00b20174035806520e208f414c805d001a451c011907d00d607fc0028f49008a0bf403685fb03a9011602e800d1e92016483880551a3611f468f401f80d60194037805d001a016402681ff04fe3d2482f812315a601cc2aa86b3003e031c05f804503722f5414d906720dd01ce1e783c722b901b602e81ff0e1101ae8a3805d03fe016481a810d015242aa032c05d001a017e00284e2809b451c02e81ff049e09d48e591ab20ea17c41f9804c80bb0ed402e805901b9017602e8005076a451c08681b30c2101762fb805908d6030a02cc00500620502026c777111101066d6847d1b6100ae0d8823680532abc0ad83b300ed005600081f5002900960188001000a05bc14a88c9012202b400a802500e200f2012c001000a3e2c81d90d70049) (ReplayFast.packedGroup 4 0xc12f800500060a241338000800b00c405581910007092452d8037000608b44a740038062003400582470012012c1248003004e001452d822d000e151c5c28f290f3a003c48a9133026e04f4026400f800601740054007806200340058003000a091c00480e1045a037c0078729006a001a007c031001a002c00482490006009c116858516d226a447883e900aa3cb2006c0310016091c0048003000a214c43487a90e52003c8d3400b848e299a004c24714ce00c41248003004e001452d85590826002442988690e5248e4005879d03f20034473881101162dbc407400d806200244298003000a21a4394800b0f3a0bdc094400b80620024001800510d2104c2c28010801300c420980030b0a00240058a31001a004c576400d8062002c51882fb0012092452d92390826000c013858511fa0034009c79d00233ca40f9800f82e2017a006c0310492009c2ac9303025a0f9404588f68017000c0028a62801301640014007826e348a001c24903ad0006012801500023e946d9870a8003001c00080030055001e018800a800300c400380090002119400684e28013001c001801100120014232800d001d00260188003002212840038013002e296c87f906b0d6a44c400d84b50012029c00c401b8d42))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok26594 : (runProg 6 (evenMask 217) (s26594,get4 s26594 0) p26594).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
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
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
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
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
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
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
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
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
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
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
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
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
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
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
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
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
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
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z895 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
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
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1051 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1088 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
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
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1171 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1179 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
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
  have Z1230 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1237 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1243 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1310 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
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
  have Z1364 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1386 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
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
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1427 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1443 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1449 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1455 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1458 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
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
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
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
  have Z1619 := (m.upC 31 0 [29, 27, 63] (by decide))
  have Z1624 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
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
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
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
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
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
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2265 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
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
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2447 := (m.upC 47 0 [45, 43, 63] (by decide))
  have Z2452 := (m.upC 47 0 [43, 39, 63] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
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
  have Z2527 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2528 := (m.upC 49 0 [48, 53, 33] (by decide))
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
  have Z2574 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2575 := (m.sepC 50 (by decide))
  have Z2586 := (m.upC 50 0 [48, 54, 58] (by decide))
  have Z2587 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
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
  have Z2644 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2758 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2760 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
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
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2842 := (m.upC 55 0 [54, 53, 63] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2845 := (m.upC 55 0 [54, 51, 63] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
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
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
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
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2908 := (m.upC 56 0 [58, 48, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2969 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3020 := (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))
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
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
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
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3216 := (m.upC 62 0 [63, 58, 54] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4641 := (m.poolC true [38, 61] [16] 0 0 (by decide))
  have Z4642 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4643 := (m.poolC true [38, 61] [32] 0 0 (by decide))
  have Z4644 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 38] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [7, 26, 38] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 62] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [60] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 10] [12] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [12] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5977 := (m.poolC false [3, 18] [12] 0 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 23] [12] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 27] [12] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [12] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [12] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 39] [12] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 51] [12] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 53] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 54] [12] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 57] [12] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 58] [12] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 63] [12] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [12] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [12] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 10] [12] 1 0 (by decide))
  have Z6108 := (m.poolC false [6, 10] [60] 0 1 (by decide))
  have Z6110 := (m.poolC false [6, 15] [12] 1 0 (by decide))
  have Z6112 := (m.poolC false [6, 15] [60] 0 1 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 23] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [6, 27] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 39] [60] 0 1 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6162 := (m.poolC false [6, 58] [12] 1 0 (by decide))
  have Z6164 := (m.poolC false [6, 58] [60] 0 1 (by decide))
  have Z6170 := (m.poolC false [9, 10] [12] 1 0 (by decide))
  have Z6174 := (m.poolC false [9, 15] [12] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 34] [12] 1 0 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6234 := (m.poolC false [10, 15] [12] 1 0 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6246 := (m.poolC false [10, 23] [12] 1 0 (by decide))
  have Z6248 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6254 := (m.poolC false [10, 33] [12] 1 0 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6258 := (m.poolC false [10, 34] [12] 1 0 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6278 := (m.poolC false [10, 54] [12] 1 0 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6282 := (m.poolC false [10, 57] [12] 1 0 (by decide))
  have Z6286 := (m.poolC false [10, 58] [12] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [12] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [12] 1 0 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6301 := (m.poolC false [15, 23] [12] 0 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [12] 1 0 (by decide))
  have Z6303 := (m.poolC false [15, 23] [60] 0 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [12] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 33] [12] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6314 := (m.poolC false [15, 34] [12] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 39] [12] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 51] [12] 1 0 (by decide))
  have Z6328 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6330 := (m.poolC false [15, 53] [12] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 54] [12] 1 0 (by decide))
  have Z6336 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 58] [12] 1 0 (by decide))
  have Z6345 := (m.poolC false [15, 63] [12] 0 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [12] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [60] 0 1 (by decide))
  have Z6349 := (m.poolC false [17, 18] [12] 0 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 58] [12] 1 0 (by decide))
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
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6438 := (m.poolC false [18, 57] [12] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6450 := (m.poolC false [23, 27] [12] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 34] [12] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6470 := (m.poolC false [23, 51] [12] 1 0 (by decide))
  have Z6472 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6478 := (m.poolC false [23, 54] [12] 1 0 (by decide))
  have Z6480 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6482 := (m.poolC false [23, 57] [12] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 58] [12] 1 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [12] 1 0 (by decide))
  have Z6494 := (m.poolC false [27, 33] [12] 1 0 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6510 := (m.poolC false [27, 51] [12] 1 0 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [27, 54] [12] 1 0 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 39] [12] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 54] [12] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 58] [12] 1 0 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6614 := (m.poolC false [39, 54] [12] 1 0 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6626 := (m.poolC false [39, 63] [12] 1 0 (by decide))
  have Z6628 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [51, 58] [12] 1 0 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 10, 53] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 63] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 58] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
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
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 58] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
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
  have Z6852 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 58] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 10, 58] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 58] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 39, 58] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 58] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 18, 23] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 18, 27] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 39, 58] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 58] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 15, 58] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 23, 58] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [10, 51, 53] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [10, 51, 58] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 58] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 57] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 58] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 58] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 58] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 34, 53] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 58] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 39, 57] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 39, 58] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 51, 58] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 53, 58] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 54, 58] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 57, 58] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 58, 63] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 33, 54] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 51, 58] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 53, 54] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 33, 58] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 34, 57] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 34, 58] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 51, 58] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 54, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 51, 58] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  intro h16 h39 h44 h62 h80 h84 h100 h103 h108 h124 h126 h128
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u39 := negOk (f:=f) (i:=39) (fun eq => h39 ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u62 := negOk (f:=f) (i:=62) (fun eq => h62 ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u29 := Z1466
  have u93 := Z1467
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u60 := (R u124 Z3052 124)
  have u17 := (R (R (R (R Z4641 u39 39) u62 62) u103 103) u126 126)
  have u81 := (R (R (R (R Z4642 u39 39) u62 62) u103 103) u126 126)
  have u33 := (R (R (R (R Z4643 u39 39) u62 62) u103 103) u126 126)
  have u97 := (R (R (R (R Z4644 u39 39) u62 62) u103 103) u126 126)
  have u20 := (R (R (R (R (R Z5395 u39 39) u62 62) u84 84) u103 103) u126 126)
  have u36 := (R (R (R (R (R Z5766 u39 39) u62 62) u100 100) u103 103) u126 126)
  have good : Claims4 f s26594 := ⟨⟨⟨⟨⟨⟨(R (R (R u1 Z18 1) u17 17) u33 33),Z4742,(R (R (R u1 Z18 1) u17 17) u33 33),(R (R (R u1 Z18 1) u17 17) u33 33)⟩,⟨Z776,(R (R Z5661 u62 62) u126 126),Z776,Z776⟩,⟨(R u29 Z1554 29),Z6723,(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u113 Z2615 113),(R (R Z7486 u16 16) u80 80),(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨Z247,(R (R Z4913 u39 39) u103 103),Z247,Z247⟩,⟨Z1118,Z5958,Z1118,Z1118⟩,⟨(R u36 Z1828 36),Z6825,(R u36 Z1828 36),(R u36 Z1828 36)⟩,⟨Z2855,(R Z7642 u128 128),Z2855,Z2855⟩⟩,⟨⟨(R Z378 u16 16),Z5137,(R Z378 u16 16),(R Z378 u16 16)⟩,⟨Z1231,Z6182,Z1231,Z1231⟩,⟨Z2170,Z7010,Z2170,Z2170⟩,⟨(R (R u124 (R Z3099 u108 108) 124) u128 128),(R Z7807 u128 128),(R (R u124 (R Z3099 u108 108) 124) u128 128),(R (R u124 (R Z3099 u108 108) 124) u128 128)⟩⟩,⟨⟨Z541,Z5480,Z541,Z541⟩,⟨Z1407,Z6418,Z1407,Z1407⟩,⟨(R u109 Z2364 109),(R (R Z7398 u16 16) u80 80),(R u109 Z2364 109),(R u109 Z2364 109)⟩,Z3536⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R Z4776 u39 39) u103 103),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z936,(R (R Z5707 u62 62) u126 126),Z936,Z936⟩,⟨(R u93 Z1592 93),Z6765,(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨Z2734,Z7512,Z2734,Z2734⟩⟩,⟨⟨Z285,(R (R Z4971 u39 39) u103 103),Z285,Z285⟩,⟨Z1146,Z5992,Z1146,Z1146⟩,⟨Z1936,Z6845,Z1936,Z1936⟩,⟨(R Z2887 u128 128),Z7662,(R Z2887 u128 128),(R Z2887 u128 128)⟩⟩,⟨⟨(R Z404 u80 80),(R (R Z5192 u62 62) u126 126),(R Z404 u80 80),(R Z404 u80 80)⟩,⟨(R u93 Z1281 93),Z6270,(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z2229,(R (R Z7077 u16 16) u80 80),Z2229,Z2229⟩,(R Z3260 u128 128)⟩,⟨⟨Z562,Z5526,Z562,Z562⟩,⟨(R u20 Z1430 20),Z6472,(R u20 Z1430 20),(R u20 Z1430 20)⟩,⟨Z2435,(R (R Z7417 u16 16) u80 80),Z2435,Z2435⟩,Z3616⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4827,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R u20 Z996 20),(R (R Z5790 u39 39) u103 103),(R u20 Z996 20),(R u20 Z996 20)⟩,⟨(R Z1654 u128 128),(R (R Z6788 u16 16) u80 80),(R Z1654 u128 128),(R Z1654 u128 128)⟩,⟨(R Z2786 u126 126),(R Z7565 u128 128),(R Z2786 u126 126),(R Z2786 u126 126)⟩⟩,⟨⟨Z302,(R (R Z5027 u62 62) u126 126),Z302,Z302⟩,⟨Z1181,Z6046,Z1181,Z1181⟩,⟨Z1976,Z6870,Z1976,Z1976⟩,⟨Z2946,(R Z7696 u128 128),Z2946,Z2946⟩⟩,⟨⟨Z476,(R (R Z5266 u62 62) u126 126),Z476,Z476⟩,⟨Z1343,(R (R Z6316 u16 16) u80 80),Z1343,Z1343⟩,⟨(R u44 (R u36 Z2253 36) 44),Z7122,(R u44 (R u36 Z2253 36) 44),(R u44 (R u36 Z2253 36) 44)⟩,Z3337⟩,⟨⟨(R Z612 u80 80),(R (R Z5560 u39 39) u103 103),(R Z612 u80 80),(R Z612 u80 80)⟩,⟨(R u29 Z1483 29),Z6538,(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨(R u113 Z2511 113),(R (R Z7436 u16 16) u80 80),(R u113 Z2511 113),(R u113 Z2511 113)⟩,Z3767⟩⟩,⟨⟨⟨(R u36 (R u20 Z160 20) 36),(R (R Z4874 u62 62) u126 126),(R u36 (R u20 Z160 20) 36),(R u36 (R u20 Z160 20) 36)⟩,⟨(R u29 Z1044 29),(R (R (R (R Z5830 u39 39) u62 62) u103 103) u126 126),(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨(R (R Z1791 u33 33) u39 39),Z6807,(R (R Z1791 u33 33) u39 39),(R (R Z1791 u33 33) u39 39)⟩,⟨(R Z2838 u103 103),Z7599,(R Z2838 u103 103),(R Z2838 u103 103)⟩⟩,⟨⟨(R Z351 u103 103),(R (R Z5071 u62 62) u126 126),(R Z351 u103 103),(R Z351 u103 103)⟩,⟨(R u20 Z1207 20),Z6124,(R u20 Z1207 20),(R u20 Z1207 20)⟩,⟨(R (R Z2078 u100 100) u103 103),(R (R Z6941 u16 16) u80 80),(R (R Z2078 u100 100) u103 103),(R (R Z2078 u100 100) u103 103)⟩,⟨(R u124 Z3028 124),Z7759,(R u124 Z3028 124),(R u124 Z3028 124)⟩⟩,⟨⟨Z504,Z5427,Z504,Z504⟩,⟨Z1368,Z6358,Z1368,Z1368⟩,⟨(R u109 Z2324 109),(R (R Z7298 u16 16) u80 80),(R u109 Z2324 109),(R u109 Z2324 109)⟩,Z3456⟩,⟨⟨Z696,Z5607,Z696,Z696⟩,⟨(R u93 Z1499 93),Z6616,(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u113 Z2556 113),(R (R Z7459 u16 16) u80 80),(R u113 Z2556 113),(R u113 Z2556 113)⟩,Z3861⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R Z4749 u62 62) u126 126),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u20 Z898 20),(R (R Z5678 u62 62) u126 126),(R u20 Z898 20),(R u20 Z898 20)⟩,⟨(R u29 Z1564 29),Z6734,(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u36 (R u20 Z2644 20) 36),Z7492,(R u36 (R u20 Z2644 20) 36),(R u36 (R u20 Z2644 20) 36)⟩⟩,⟨⟨Z262,(R (R Z4929 u39 39) u103 103),Z262,Z262⟩,⟨Z1124,(R (R Z5970 u16 16) u80 80),Z1124,Z1124⟩,⟨(R u44 (R u36 Z1832 36) 44),Z6830,(R u44 (R u36 Z1832 36) 44),(R u44 (R u36 Z1832 36) 44)⟩,⟨Z2859,Z7647,Z2859,Z2859⟩⟩,⟨⟨Z383,(R (R Z5157 u39 39) u103 103),Z383,Z383⟩,⟨Z1241,(R (R Z6234 u16 16) u80 80),Z1241,Z1241⟩,⟨Z2182,Z7022,Z2182,Z2182⟩,⟨(R (R u124 (R Z3103 u108 108) 124) u128 128),(R Z7816 u128 128),(R (R u124 (R Z3103 u108 108) 124) u128 128),(R (R u124 (R Z3103 u108 108) 124) u128 128)⟩⟩,⟨⟨Z545,(R (R (R (R Z5486 u39 39) u62 62) u103 103) u126 126),Z545,Z545⟩,⟨Z1411,Z6432,Z1411,Z1411⟩,⟨(R u45 Z2385 45),(R (R Z7402 u16 16) u80 80),(R u45 Z2385 45),(R u45 Z2385 45)⟩,Z3564⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4800,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z980,(R (R Z5725 u39 39) u103 103),Z980,Z980⟩,⟨Z1604,Z6771,Z1604,Z1604⟩,⟨(R Z2760 u62 62),(R Z7521 u128 128),(R Z2760 u62 62),(R Z2760 u62 62)⟩⟩,⟨⟨Z289,(R (R Z4989 u62 62) u126 126),Z289,Z289⟩,⟨Z1155,Z6006,Z1155,Z1155⟩,⟨Z1951,Z6850,Z1951,Z1951⟩,⟨(R Z2891 u128 128),Z7673,(R Z2891 u128 128),(R Z2891 u128 128)⟩⟩,⟨⟨(R u65 Z434 65),Z5221,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u93 Z1293 93),Z6282,(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨Z2235,Z7082,Z2235,Z2235⟩,Z3273⟩,⟨⟨Z567,(R (R Z5534 u39 39) u103 103),Z567,Z567⟩,⟨Z1445,Z6486,Z1445,Z1445⟩,⟨(R (R Z2482 u108 108) u128 128),(R (R Z7423 u16 16) u80 80),(R (R Z2482 u108 108) u128 128),(R (R Z2482 u108 108) u128 128)⟩,Z3637⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4838,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u20 Z1000 20),(R (R Z5800 u62 62) u126 126),(R u20 Z1000 20),(R u20 Z1000 20)⟩,⟨(R (R Z1658 u80 80) u128 128),Z6793,(R (R Z1658 u80 80) u128 128),(R (R Z1658 u80 80) u128 128)⟩,⟨Z2805,Z7572,Z2805,Z2805⟩⟩,⟨⟨(R Z323 u39 39),(R (R (R (R Z5034 u39 39) u62 62) u103 103) u126 126),(R Z323 u39 39),(R Z323 u39 39)⟩,⟨Z1195,Z6066,Z1195,Z1195⟩,⟨(R u36 Z2043 36),(R Z6877 u128 128),(R u36 Z2043 36),(R u36 Z2043 36)⟩,⟨(R u124 Z2975 124),(R Z7711 u128 128),(R u124 Z2975 124),(R u124 Z2975 124)⟩⟩,⟨⟨Z488,(R (R Z5285 u39 39) u103 103),Z488,Z488⟩,⟨Z1348,(R (R Z6330 u16 16) u80 80),Z1348,Z1348⟩,⟨(R (R u44 Z2265 44) u60 60),Z7158,(R (R u44 Z2265 44) u60 60),(R (R u44 Z2265 44) u60 60)⟩,Z3385⟩,⟨⟨(R (R Z616 u80 80) u108 108),Z5566,(R (R Z616 u80 80) u108 108),(R (R Z616 u80 80) u108 108)⟩,⟨(R u93 Z1487 93),Z6552,(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨Z2522,(R (R (R Z7443 u16 16) u80 80) u128 128),Z2522,Z2522⟩,Z3813⟩⟩,⟨⟨⟨(R Z188 u84 84),(R (R Z4879 u39 39) u103 103),(R Z188 u84 84),(R Z188 u84 84)⟩,⟨(R u93 Z1077 93),(R (R Z5841 u62 62) u126 126),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨(R (R (R Z1814 u97 97) u100 100) u103 103),Z6812,(R (R (R Z1814 u97 97) u100 100) u103 103),(R (R (R Z1814 u97 97) u100 100) u103 103)⟩,⟨Z2842,Z7618,Z2842,Z2842⟩⟩,⟨⟨Z356,Z5098,Z356,Z356⟩,⟨(R u20 Z1212 20),Z6136,(R u20 Z1212 20),(R u20 Z1212 20)⟩,⟨(R Z2082 u100 100),Z6959,(R Z2082 u100 100),(R Z2082 u100 100)⟩,⟨(R u124 Z3032 124),(R Z7775 u128 128),(R u124 Z3032 124),(R u124 Z3032 124)⟩⟩,⟨⟨Z508,(R (R Z5446 u39 39) u103 103),Z508,Z508⟩,⟨Z1380,Z6378,Z1380,Z1380⟩,⟨Z2329,Z7307,Z2329,Z2329⟩,Z3464⟩,⟨⟨(R Z720 u80 80),Z5624,(R Z720 u80 80),(R Z720 u80 80)⟩,⟨(R u29 Z1503 29),Z6656,(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨Z2575,(R (R Z7464 u16 16) u80 80),Z2575,Z2575⟩,Z3880⟩⟩⟩,⟨⟨⟨⟨Z35,Z4756,Z35,Z35⟩,⟨Z926,(R (R (R (R Z5685 u39 39) u62 62) u103 103) u126 126),Z926,Z926⟩,⟨(R u29 Z1568 29),Z6739,(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R (R Z2677 u84 84) u100 100),(R Z7500 u128 128),(R (R Z2677 u84 84) u100 100),(R (R Z2677 u84 84) u100 100)⟩⟩,⟨⟨Z267,Z4952,Z267,Z267⟩,⟨Z1134,Z5977,Z1134,Z1134⟩,⟨(R u44 (R u36 Z1836 36) 44),Z6835,(R u44 (R u36 Z1836 36) 44),(R u44 (R u36 Z1836 36) 44)⟩,⟨Z2870,Z7652,Z2870,Z2870⟩⟩,⟨⟨Z391,Z5164,Z391,Z391⟩,⟨(R Z1248 u84 84),Z6246,(R Z1248 u84 84),(R Z1248 u84 84)⟩,⟨(R Z2186 u108 108),Z7057,(R Z2186 u108 108),(R Z2186 u108 108)⟩,⟨(R u109 (R u93 Z3150 93) 109),(R Z7845 u128 128),(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨Z550,(R (R Z5501 u62 62) u126 126),Z550,Z550⟩,⟨(R u20 Z1415 20),Z6440,(R u20 Z1415 20),(R u20 Z1415 20)⟩,⟨(R u45 Z2398 45),(R (R Z7407 u16 16) u80 80),(R u45 Z2398 45),(R u45 Z2398 45)⟩,Z3577⟩⟩,⟨⟨⟨Z87,Z4809,Z87,Z87⟩,⟨(R (R Z986 u81 81) u84 84),(R (R (R (R Z5730 u39 39) u62 62) u103 103) u126 126),(R (R Z986 u81 81) u84 84),(R (R Z986 u81 81) u84 84)⟩,⟨(R Z1627 u16 16),(R (R Z6779 u16 16) u80 80),(R Z1627 u16 16),(R Z1627 u16 16)⟩,⟨Z2772,Z7533,Z2772,Z2772⟩⟩,⟨⟨Z293,Z4995,Z293,Z293⟩,⟨Z1169,Z6016,Z1169,Z1169⟩,⟨Z1963,Z6854,Z1963,Z1963⟩,⟨(R u49 Z2908 49),Z7678,(R u49 Z2908 49),(R u49 Z2908 49)⟩⟩,⟨⟨(R u65 Z447 65),(R (R Z5233 u62 62) u126 126),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1322,(R (R Z6300 u16 16) u80 80),Z1322,Z1322⟩,⟨(R Z2239 u108 108),Z7095,(R Z2239 u108 108),(R Z2239 u108 108)⟩,Z3318⟩,⟨⟨(R u44 Z580 44),(R (R Z5540 u62 62) u126 126),(R u44 Z580 44),(R u44 Z580 44)⟩,⟨(R u124 Z1452 124),Z6500,(R u124 Z1452 124),(R u124 Z1452 124)⟩,⟨(R (R (R Z2486 u80 80) u108 108) u128 128),(R (R Z7428 u16 16) u80 80),(R (R (R Z2486 u80 80) u108 108) u128 128),(R (R (R Z2486 u80 80) u108 108) u128 128)⟩,Z3729⟩⟩,⟨⟨⟨(R u65 Z128 65),(R (R Z4847 u62 62) u126 126),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R u20 Z1004 20),(R (R Z5816 u62 62) u126 126),(R u20 Z1004 20),(R u20 Z1004 20)⟩,⟨Z1755,Z6797,Z1755,Z1755⟩,⟨Z2818,Z7579,Z2818,Z2818⟩⟩,⟨⟨Z332,(R (R Z5045 u62 62) u126 126),Z332,Z332⟩,⟨Z1199,Z6082,Z1199,Z1199⟩,⟨(R u36 Z2048 36),Z6930,(R u36 Z2048 36),(R u36 Z2048 36)⟩,⟨(R u124 Z2988 124),Z7735,(R u124 Z2988 124),(R u124 Z2988 124)⟩⟩,⟨⟨Z496,(R (R Z5291 u39 39) u103 103),Z496,Z496⟩,⟨Z1355,(R (R (R Z6345 u16 16) u80 80) u128 128),Z1355,Z1355⟩,⟨(R u109 Z2316 109),(R (R Z7194 u16 16) u80 80),(R u109 Z2316 109),(R u109 Z2316 109)⟩,Z3412⟩,⟨⟨(R u109 (R u93 Z654 93) 109),(R (R Z5579 u62 62) u126 126),(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨(R u93 Z1491 93),Z6580,(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u49 Z2531 49),(R (R Z7448 u16 16) u80 80),(R u49 Z2531 49),(R u49 Z2531 49)⟩,Z3826⟩⟩,⟨⟨⟨(R (R Z192 u84 84) u100 100),(R (R Z4892 u62 62) u126 126),(R (R Z192 u84 84) u100 100),(R (R Z192 u84 84) u100 100)⟩,⟨(R Z1091 u81 81),Z5856,(R Z1091 u81 81),(R Z1091 u81 81)⟩,⟨(R u44 (R u36 Z1820 36) 44),Z6816,(R u44 (R u36 Z1820 36) 44),(R u44 (R u36 Z1820 36) 44)⟩,⟨Z2846,Z7623,Z2846,Z2846⟩⟩,⟨⟨Z363,(R (R Z5107 u39 39) u103 103),Z363,Z363⟩,⟨Z1216,Z6148,Z1216,Z1216⟩,⟨(R u109 Z2121 109),Z6976,(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨Z3037,(R Z7786 u128 128),Z3037,Z3037⟩⟩,⟨⟨Z512,Z5457,Z512,Z512⟩,⟨Z1386,Z6402,Z1386,Z1386⟩,⟨(R u45 Z2334 45),Z7326,(R u45 Z2334 45),(R u45 Z2334 45)⟩,Z3493⟩,⟨⟨(R Z745 u16 16),(R (R (R (R Z5630 u39 39) u62 62) u103 103) u126 126),(R Z745 u16 16),(R Z745 u16 16)⟩,⟨(R u93 Z1527 93),Z6666,(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u49 Z2591 49),(R (R Z7475 u16 16) u80 80),(R u49 Z2591 49),(R u49 Z2591 49)⟩,Z3884⟩⟩⟩,⟨⟨⟨⟨(R u1 Z44 1),Z4767,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R (R Z931 u81 81) u84 84),(R (R Z5696 u62 62) u126 126),(R (R Z931 u81 81) u84 84),(R (R Z931 u81 81) u84 84)⟩,⟨(R u93 Z1582 93),Z6755,(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u113 Z2714 113),Z7506,(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨Z277,Z4960,Z277,Z277⟩,⟨Z1142,Z5984,Z1142,Z1142⟩,⟨(R u109 Z1906 109),Z6840,(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨Z2878,Z7657,Z2878,Z2878⟩⟩,⟨⟨(R Z400 u80 80),(R (R Z5171 u39 39) u103 103),(R Z400 u80 80),(R Z400 u80 80)⟩,⟨(R Z1252 u84 84),Z6256,(R Z1252 u84 84),(R Z1252 u84 84)⟩,⟨(R u44 Z2197 44),(R (R Z7072 u16 16) u80 80),(R u44 Z2197 44),(R u44 Z2197 44)⟩,Z3235⟩,⟨⟨Z557,Z5520,Z557,Z557⟩,⟨(R u20 Z1421 20),Z6458,(R u20 Z1421 20),(R u20 Z1421 20)⟩,⟨(R u109 Z2420 109),(R (R Z7412 u16 16) u80 80),(R u109 Z2420 109),(R u109 Z2420 109)⟩,Z3595⟩⟩,⟨⟨⟨(R u1 Z92 1),(R (R Z4818 u39 39) u103 103),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R u20 Z992 20),(R (R Z5745 u62 62) u126 126),(R u20 Z992 20),(R u20 Z992 20)⟩,⟨(R Z1631 u16 16),(R (R Z6783 u16 16) u80 80),(R Z1631 u16 16),(R Z1631 u16 16)⟩,⟨(R Z2781 u126 126),Z7554,(R Z2781 u126 126),(R Z2781 u126 126)⟩⟩,⟨⟨Z297,(R (R Z5004 u39 39) u103 103),Z297,Z297⟩,⟨Z1173,Z6024,Z1173,Z1173⟩,⟨Z1972,Z6859,Z1972,Z1972⟩,⟨(R u113 Z2933 113),Z7688,(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨Z466,Z5254,Z466,Z466⟩,⟨Z1330,(R (R Z6306 u16 16) u80 80),Z1330,Z1330⟩,⟨(R u44 (R u36 Z2244 36) 44),Z7108,(R u44 (R u36 Z2244 36) 44),(R u44 (R u36 Z2244 36) 44)⟩,Z3323⟩,⟨⟨Z593,Z5555,Z593,Z593⟩,⟨(R u29 Z1468 29),Z6518,(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u49 (R (R Z2505 u17 17) u33 33) 49),(R (R Z7432 u16 16) u80 80),(R u49 (R (R Z2505 u17 17) u33 33) 49),(R u49 (R (R Z2505 u17 17) u33 33) 49)⟩,Z3762⟩⟩,⟨⟨⟨Z141,(R (R Z4857 u62 62) u126 126),Z141,Z141⟩,⟨(R u20 Z1008 20),(R (R Z5824 u39 39) u103 103),(R u20 Z1008 20),(R u20 Z1008 20)⟩,⟨(R (R Z1761 u97 97) u100 100),Z6803,(R (R Z1761 u97 97) u100 100),(R (R Z1761 u97 97) u100 100)⟩,⟨Z2831,(R Z7587 u128 128),Z2831,Z2831⟩⟩,⟨⟨Z347,Z5058,Z347,Z347⟩,⟨Z1203,(R (R Z6112 u16 16) u80 80),Z1203,Z1203⟩,⟨Z2071,(R (R Z6935 u16 16) u80 80),Z2071,Z2071⟩,⟨Z3012,Z7742,Z3012,Z3012⟩⟩,⟨⟨Z500,(R (R Z5312 u62 62) u126 126),Z500,Z500⟩,⟨Z1359,Z6350,Z1359,Z1359⟩,⟨(R u109 Z2320 109),Z7240,(R u109 Z2320 109),(R u109 Z2320 109)⟩,Z3451⟩,⟨⟨Z671,Z5589,Z671,Z671⟩,⟨(R u93 Z1495 93),Z6596,(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u113 Z2552 113),(R (R Z7453 u16 16) u80 80),(R u113 Z2552 113),(R u113 Z2552 113)⟩,Z3847⟩⟩,⟨⟨⟨(R u65 Z227 65),Z4904,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1108,(R (R Z5868 u62 62) u126 126),Z1108,Z1108⟩,⟨(R u36 Z1824 36),Z6820,(R u36 Z1824 36),(R u36 Z1824 36)⟩,⟨Z2851,Z7635,Z2851,Z2851⟩⟩,⟨⟨Z372,(R (R Z5125 u62 62) u126 126),Z372,Z372⟩,⟨(R u20 Z1220 20),Z6164,(R u20 Z1220 20),(R u20 Z1220 20)⟩,⟨(R u44 Z2150 44),(R Z6991 u128 128),(R u44 Z2150 44),(R u44 Z2150 44)⟩,⟨(R u124 Z3080 124),(R Z7795 u128 128),(R u124 Z3080 124),(R u124 Z3080 124)⟩⟩,⟨⟨Z524,Z5474,Z524,Z524⟩,⟨Z1395,Z6410,Z1395,Z1395⟩,⟨(R u109 Z2357 109),Z7371,(R u109 Z2357 109),(R u109 Z2357 109)⟩,Z3506⟩,⟨⟨(R Z771 u80 80),(R (R Z5645 u62 62) u126 126),(R Z771 u80 80),(R Z771 u80 80)⟩,⟨(R u93 Z1532 93),Z6718,(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u113 Z2605 113),(R (R Z7481 u16 16) u80 80),(R u113 Z2605 113),(R u113 Z2605 113)⟩,Z4736⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),(R (R Z4743 u39 39) u103 103),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z883,Z5662,Z883,Z883⟩,⟨(R u29 Z1555 29),Z6725,(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u113 Z2616 113),(R (R (R Z7488 u16 16) u80 80) u128 128),(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨Z255,(R (R Z4919 u62 62) u126 126),Z255,Z255⟩,⟨Z1119,Z5960,Z1119,Z1119⟩,⟨(R u44 (R u36 Z1829 36) 44),Z6826,(R u44 (R u36 Z1829 36) 44),(R u44 (R u36 Z1829 36) 44)⟩,⟨Z2856,Z7643,Z2856,Z2856⟩⟩,⟨⟨(R Z379 u16 16),(R (R Z5140 u39 39) u103 103),(R Z379 u16 16),(R Z379 u16 16)⟩,⟨Z1235,Z6198,Z1235,Z1235⟩,⟨Z2171,Z7011,Z2171,Z2171⟩,⟨(R (R u124 Z3100 124) u128 128),Z7808,(R (R u124 Z3100 124) u128 128),(R (R u124 Z3100 124) u128 128)⟩⟩,⟨⟨Z542,(R (R Z5481 u39 39) u103 103),Z542,Z542⟩,⟨Z1408,Z6420,Z1408,Z1408⟩,⟨(R Z2381 u126 126),(R (R Z7399 u16 16) u80 80),(R Z2381 u126 126),(R Z2381 u126 126)⟩,Z3538⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R Z4782 u62 62) u126 126),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u20 Z941 20),(R (R Z5717 u39 39) u103 103),(R u20 Z941 20),(R u20 Z941 20)⟩,⟨(R u93 Z1593 93),Z6766,(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨Z2750,Z7513,Z2750,Z2750⟩⟩,⟨⟨Z286,Z4972,Z286,Z286⟩,⟨Z1147,Z5994,Z1147,Z1147⟩,⟨Z1937,Z6846,Z1937,Z1937⟩,⟨(R Z2888 u128 128),Z7663,(R Z2888 u128 128),(R Z2888 u128 128)⟩⟩,⟨⟨(R Z405 u80 80),Z5213,(R Z405 u80 80),(R Z405 u80 80)⟩,⟨(R u93 Z1286 93),Z6272,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z2230,(R (R Z7078 u16 16) u80 80),Z2230,Z2230⟩,(R Z3261 u128 128)⟩,⟨⟨Z563,Z5528,Z563,Z563⟩,⟨Z1440,Z6478,Z1440,Z1440⟩,⟨(R u44 Z2447 44),(R (R Z7419 u16 16) u80 80),(R u44 Z2447 44),(R u44 Z2447 44)⟩,Z3617⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4831,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u20 Z997 20),(R (R Z5792 u39 39) u103 103),(R u20 Z997 20),(R u20 Z997 20)⟩,⟨(R (R Z1655 u80 80) u128 128),(R (R Z6789 u16 16) u80 80),(R (R Z1655 u80 80) u128 128),(R (R Z1655 u80 80) u128 128)⟩,⟨Z2787,Z7567,Z2787,Z2787⟩⟩,⟨⟨Z305,Z5028,Z305,Z305⟩,⟨Z1184,Z6050,Z1184,Z1184⟩,⟨Z2030,Z6871,Z2030,Z2030⟩,⟨(R (R Z2969 u60 60) u62 62),Z7702,(R (R Z2969 u60 60) u62 62),(R (R Z2969 u60 60) u62 62)⟩⟩,⟨⟨Z478,(R (R Z5277 u39 39) u103 103),Z478,Z478⟩,⟨Z1344,(R (R Z6318 u16 16) u80 80),Z1344,Z1344⟩,⟨(R u44 Z2255 44),Z7146,(R u44 Z2255 44),(R u44 Z2255 44)⟩,Z3339⟩,⟨⟨(R (R Z613 u80 80) u108 108),(R (R Z5562 u39 39) u103 103),(R (R Z613 u80 80) u108 108),(R (R Z613 u80 80) u108 108)⟩,⟨(R u93 Z1484 93),Z6540,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u113 Z2512 113),(R (R Z7438 u16 16) u80 80),(R u113 Z2512 113),(R u113 Z2512 113)⟩,Z3769⟩⟩,⟨⟨⟨(R u36 (R u20 Z161 20) 36),Z4875,(R u36 (R u20 Z161 20) 36),(R u36 (R u20 Z161 20) 36)⟩,⟨(R u29 Z1051 29),(R (R (R (R Z5833 u39 39) u62 62) u103 103) u126 126),(R u29 Z1051 29),(R u29 Z1051 29)⟩,⟨Z1811,Z6808,Z1811,Z1811⟩,⟨(R Z2839 u103 103),(R Z7604 u128 128),(R Z2839 u103 103),(R Z2839 u103 103)⟩⟩,⟨⟨(R Z352 u103 103),Z5072,(R Z352 u103 103),(R Z352 u103 103)⟩,⟨(R u20 Z1208 20),Z6128,(R u20 Z1208 20),(R u20 Z1208 20)⟩,⟨(R (R Z2079 u100 100) u103 103),(R (R Z6944 u16 16) u80 80),(R (R Z2079 u100 100) u103 103),(R (R Z2079 u100 100) u103 103)⟩,⟨(R u124 Z3029 124),(R Z7762 u128 128),(R u124 Z3029 124),(R u124 Z3029 124)⟩⟩,⟨⟨Z505,(R (R Z5429 u62 62) u126 126),Z505,Z505⟩,⟨Z1369,Z6362,Z1369,Z1369⟩,⟨(R u109 Z2325 109),(R (R Z7301 u16 16) u80 80),(R u109 Z2325 109),(R u109 Z2325 109)⟩,Z3460⟩,⟨⟨Z714,(R (R Z5617 u39 39) u103 103),Z714,Z714⟩,⟨Z1500,Z6624,Z1500,Z1500⟩,⟨(R u113 Z2557 113),(R (R (R Z7460 u16 16) u80 80) u128 128),(R u113 Z2557 113),(R u113 Z2557 113)⟩,Z3866⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4750,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z900,Z5679,Z900,Z900⟩,⟨(R u29 Z1565 29),Z6735,(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u36 (R u20 Z2647 20) 36),Z7495,(R u36 (R u20 Z2647 20) 36),(R u36 (R u20 Z2647 20) 36)⟩⟩,⟨⟨Z263,Z4930,Z263,Z263⟩,⟨Z1128,(R (R Z5972 u16 16) u80 80),Z1128,Z1128⟩,⟨(R u44 (R u36 Z1833 36) 44),Z6831,(R u44 (R u36 Z1833 36) 44),(R u44 (R u36 Z1833 36) 44)⟩,⟨Z2864,Z7648,Z2864,Z2864⟩⟩,⟨⟨Z385,Z5158,Z385,Z385⟩,⟨Z1242,Z6238,Z1242,Z1242⟩,⟨(R Z2183 u108 108),Z7027,(R Z2183 u108 108),(R Z2183 u108 108)⟩,⟨(R (R u124 (R Z3104 u108 108) 124) u128 128),Z7833,(R (R u124 (R Z3104 u108 108) 124) u128 128),(R (R u124 (R Z3104 u108 108) 124) u128 128)⟩⟩,⟨⟨Z546,(R (R Z5487 u39 39) u103 103),Z546,Z546⟩,⟨Z1412,Z6434,Z1412,Z1412⟩,⟨(R u45 Z2386 45),(R (R Z7403 u16 16) u80 80),(R u45 Z2386 45),(R u45 Z2386 45)⟩,Z3566⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4802,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R (R Z983 u81 81) u84 84),(R (R Z5726 u39 39) u103 103),(R (R Z983 u81 81) u84 84),(R (R Z983 u81 81) u84 84)⟩,⟨Z1606,Z6773,Z1606,Z1606⟩,⟨Z2763,Z7522,Z2763,Z2763⟩⟩,⟨⟨Z290,Z4990,Z290,Z290⟩,⟨Z1158,Z6008,Z1158,Z1158⟩,⟨Z1956,Z6851,Z1956,Z1956⟩,⟨(R Z2892 u128 128),Z7674,(R Z2892 u128 128),(R Z2892 u128 128)⟩⟩,⟨⟨(R u65 Z440 65),Z5224,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R Z1304 u81 81),Z6286,(R Z1304 u81 81),(R Z1304 u81 81)⟩,⟨(R Z2236 u108 108),Z7083,(R Z2236 u108 108),(R Z2236 u108 108)⟩,Z3274⟩,⟨⟨(R u44 Z569 44),Z5535,(R u44 Z569 44),(R u44 Z569 44)⟩,⟨(R u124 Z1446 124),(R Z6490 u128 128),(R u124 Z1446 124),(R u124 Z1446 124)⟩,⟨(R (R Z2483 u80 80) u108 108),(R (R Z7424 u16 16) u80 80),(R (R Z2483 u80 80) u108 108),(R (R Z2483 u80 80) u108 108)⟩,Z3639⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4840,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R u20 Z1001 20),(R (R Z5805 u62 62) u126 126),(R u20 Z1001 20),(R u20 Z1001 20)⟩,⟨Z1712,Z6794,Z1712,Z1712⟩,⟨(R Z2810 u39 39),Z7573,(R Z2810 u39 39),(R Z2810 u39 39)⟩⟩,⟨⟨Z328,(R (R Z5035 u39 39) u103 103),Z328,Z328⟩,⟨Z1196,Z6068,Z1196,Z1196⟩,⟨Z2044,(R Z6880 u128 128),Z2044,Z2044⟩,⟨(R u124 Z2976 124),Z7718,(R u124 Z2976 124),(R u124 Z2976 124)⟩⟩,⟨⟨Z489,(R (R Z5286 u39 39) u103 103),Z489,Z489⟩,⟨Z1352,(R (R Z6334 u16 16) u80 80),Z1352,Z1352⟩,⟨(R u109 Z2313 109),(R (R Z7173 u16 16) u80 80),(R u109 Z2313 109),(R u109 Z2313 109)⟩,Z3392⟩,⟨⟨(R (R Z617 u80 80) u108 108),(R (R Z5570 u62 62) u126 126),(R (R Z617 u80 80) u108 108),(R (R Z617 u80 80) u108 108)⟩,⟨(R u93 Z1488 93),Z6570,(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u49 Z2524 49),(R (R Z7444 u16 16) u80 80),(R u49 Z2524 49),(R u49 Z2524 49)⟩,Z3814⟩⟩,⟨⟨⟨(R Z189 u100 100),(R (R (R (R Z4881 u39 39) u62 62) u103 103) u126 126),(R Z189 u100 100),(R Z189 u100 100)⟩,⟨(R u93 Z1082 93),(R (R Z5845 u62 62) u126 126),(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨(R (R Z1815 u97 97) u100 100),Z6813,(R (R Z1815 u97 97) u100 100),(R (R Z1815 u97 97) u100 100)⟩,⟨Z2843,Z7619,Z2843,Z2843⟩⟩,⟨⟨Z357,(R (R Z5100 u62 62) u126 126),Z357,Z357⟩,⟨(R u20 Z1213 20),Z6138,(R u20 Z1213 20),(R u20 Z1213 20)⟩,⟨(R u109 Z2110 109),Z6960,(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨(R u124 Z3033 124),Z7782,(R u124 Z3033 124),(R u124 Z3033 124)⟩⟩,⟨⟨Z509,(R (R Z5452 u62 62) u126 126),Z509,Z509⟩,⟨Z1381,Z6382,Z1381,Z1381⟩,⟨(R u45 Z2330 45),Z7311,(R u45 Z2330 45),(R u45 Z2330 45)⟩,Z3465⟩,⟨⟨(R Z721 u80 80),(R (R Z5625 u39 39) u103 103),(R Z721 u80 80),(R Z721 u80 80)⟩,⟨(R u29 Z1505 29),Z6658,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u49 Z2586 49),(R (R Z7465 u16 16) u80 80),(R u49 Z2586 49),(R u49 Z2586 49)⟩,Z3881⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),(R (R Z4760 u39 39) u103 103),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z927,(R (R Z5686 u39 39) u103 103),Z927,Z927⟩,⟨(R u29 Z1569 29),Z6740,(R u29 Z1569 29),(R u29 Z1569 29)⟩,⟨Z2681,Z7501,Z2681,Z2681⟩⟩,⟨⟨Z270,Z4954,Z270,Z270⟩,⟨Z1135,Z5978,Z1135,Z1135⟩,⟨(R u36 Z1837 36),Z6836,(R u36 Z1837 36),(R u36 Z1837 36)⟩,⟨Z2872,Z7654,Z2872,Z2872⟩⟩,⟨⟨Z392,(R (R Z5165 u39 39) u103 103),Z392,Z392⟩,⟨(R Z1249 u84 84),Z6248,(R Z1249 u84 84),(R Z1249 u84 84)⟩,⟨Z2187,Z7059,Z2187,Z2187⟩,⟨(R u109 (R u93 Z3151 93) 109),(R Z7847 u128 128),(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨Z551,(R (R Z5504 u62 62) u126 126),Z551,Z551⟩,⟨Z1416,Z6444,Z1416,Z1416⟩,⟨(R u109 Z2409 109),(R (R Z7409 u16 16) u80 80),(R u109 Z2409 109),(R u109 Z2409 109)⟩,Z3589⟩⟩,⟨⟨⟨Z88,(R (R Z4811 u62 62) u126 126),Z88,Z88⟩,⟨(R Z988 u81 81),(R (R Z5731 u39 39) u103 103),(R Z988 u81 81),(R Z988 u81 81)⟩,⟨Z1628,(R (R Z6780 u16 16) u80 80),Z1628,Z1628⟩,⟨Z2773,Z7537,Z2773,Z2773⟩⟩,⟨⟨Z294,Z4996,Z294,Z294⟩,⟨Z1170,Z6018,Z1170,Z1170⟩,⟨Z1967,(R Z6855 u128 128),Z1967,Z1967⟩,⟨(R u113 Z2921 113),(R Z7681 u128 128),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨Z455,(R (R Z5239 u39 39) u103 103),Z455,Z455⟩,⟨Z1327,(R (R Z6301 u16 16) u80 80),Z1327,Z1327⟩,⟨(R Z2240 u108 108),Z7096,(R Z2240 u108 108),(R Z2240 u108 108)⟩,Z3319⟩,⟨⟨(R u44 Z581 44),Z5541,(R u44 Z581 44),(R u44 Z581 44)⟩,⟨(R u124 Z1455 124),Z6504,(R u124 Z1455 124),(R u124 Z1455 124)⟩,⟨(R (R (R Z2487 u80 80) u108 108) u128 128),(R (R Z7429 u16 16) u80 80),(R (R (R Z2487 u80 80) u108 108) u128 128),(R (R (R Z2487 u80 80) u108 108) u128 128)⟩,Z3756⟩⟩,⟨⟨⟨(R u65 Z129 65),(R (R Z4851 u39 39) u103 103),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R u20 Z1005 20),(R (R Z5819 u39 39) u103 103),(R u20 Z1005 20),(R u20 Z1005 20)⟩,⟨Z1756,Z6800,Z1756,Z1756⟩,⟨Z2820,Z7582,Z2820,Z2820⟩⟩,⟨⟨Z334,(R (R Z5049 u62 62) u126 126),Z334,Z334⟩,⟨Z1200,Z6106,Z1200,Z1200⟩,⟨(R u36 Z2049 36),(R (R Z6932 u16 16) u80 80),(R u36 Z2049 36),(R u36 Z2049 36)⟩,⟨Z2992,Z7736,Z2992,Z2992⟩⟩,⟨⟨Z497,(R (R Z5296 u62 62) u126 126),Z497,Z497⟩,⟨Z1356,(R (R (R Z6346 u16 16) u80 80) u128 128),Z1356,Z1356⟩,⟨(R u109 Z2317 109),(R (R Z7200 u16 16) u80 80),(R u109 Z2317 109),(R u109 Z2317 109)⟩,Z3417⟩,⟨⟨(R u109 (R u93 Z660 93) 109),(R (R Z5582 u62 62) u126 126),(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u93 Z1492 93),Z6586,(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u113 Z2549 113),(R (R Z7449 u16 16) u80 80),(R u113 Z2549 113),(R u113 Z2549 113)⟩,Z3830⟩⟩,⟨⟨⟨(R (R Z193 u84 84) u100 100),(R (R Z4896 u62 62) u126 126),(R (R Z193 u84 84) u100 100),(R (R Z193 u84 84) u100 100)⟩,⟨Z1095,(R (R Z5858 u62 62) u126 126),Z1095,Z1095⟩,⟨(R u36 Z1821 36),(R Z6817 u128 128),(R u36 Z1821 36),(R u36 Z1821 36)⟩,⟨Z2847,(R Z7629 u128 128),Z2847,Z2847⟩⟩,⟨⟨Z365,(R (R Z5113 u62 62) u126 126),Z365,Z365⟩,⟨Z1217,Z6154,Z1217,Z1217⟩,⟨(R u109 Z2122 109),Z6979,(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨Z3042,Z7787,Z3042,Z3042⟩⟩,⟨⟨Z518,Z5460,Z518,Z518⟩,⟨Z1388,Z6404,Z1388,Z1388⟩,⟨(R u45 Z2336 45),Z7334,(R u45 Z2336 45),(R u45 Z2336 45)⟩,Z3495⟩,⟨⟨(R Z747 u16 16),(R (R Z5631 u39 39) u103 103),(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R u93 Z1528 93),Z6668,(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u113 Z2602 113),(R (R Z7477 u16 16) u80 80),(R u113 Z2602 113),(R u113 Z2602 113)⟩,Z3885⟩⟩⟩,⟨⟨⟨⟨(R u1 Z45 1),Z4770,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R (R Z932 u81 81) u84 84),(R (R Z5700 u62 62) u126 126),(R (R Z932 u81 81) u84 84),(R (R Z932 u81 81) u84 84)⟩,⟨(R u93 Z1583 93),Z6756,(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨(R u113 Z2719 113),Z7507,(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨Z281,(R (R Z4964 u62 62) u126 126),Z281,Z281⟩,⟨Z1143,Z5986,Z1143,Z1143⟩,⟨(R u109 Z1917 109),Z6842,(R u109 Z1917 109),(R u109 Z1917 109)⟩,⟨Z2879,Z7658,Z2879,Z2879⟩⟩,⟨⟨(R Z401 u80 80),(R (R Z5176 u62 62) u126 126),(R Z401 u80 80),(R Z401 u80 80)⟩,⟨(R Z1253 u84 84),Z6258,(R Z1253 u84 84),(R Z1253 u84 84)⟩,⟨(R u44 Z2198 44),(R (R Z7073 u16 16) u80 80),(R u44 Z2198 44),(R u44 Z2198 44)⟩,Z3237⟩,⟨⟨Z559,Z5521,Z559,Z559⟩,⟨(R u20 Z1424 20),Z6460,(R u20 Z1424 20),(R u20 Z1424 20)⟩,⟨(R u109 Z2421 109),(R (R Z7413 u16 16) u80 80),(R u109 Z2421 109),(R u109 Z2421 109)⟩,Z3613⟩⟩,⟨⟨⟨(R u1 Z99 1),Z4822,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨(R u20 Z993 20),(R (R Z5748 u62 62) u126 126),(R u20 Z993 20),(R u20 Z993 20)⟩,⟨(R Z1632 u16 16),(R (R Z6784 u16 16) u80 80),(R Z1632 u16 16),(R Z1632 u16 16)⟩,⟨(R Z2782 u126 126),Z7555,(R Z2782 u126 126),(R Z2782 u126 126)⟩⟩,⟨⟨Z298,(R (R Z5010 u62 62) u126 126),Z298,Z298⟩,⟨Z1175,(R Z6026 u128 128),Z1175,Z1175⟩,⟨Z1973,Z6861,Z1973,Z1973⟩,⟨(R u113 Z2934 113),Z7689,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨Z471,(R (R Z5256 u62 62) u126 126),Z471,Z471⟩,⟨Z1335,(R (R Z6310 u16 16) u80 80),Z1335,Z1335⟩,⟨(R u44 (R u36 Z2247 36) 44),Z7109,(R u44 (R u36 Z2247 36) 44),(R u44 (R u36 Z2247 36) 44)⟩,Z3325⟩,⟨⟨Z594,(R (R Z5557 u62 62) u126 126),Z594,Z594⟩,⟨(R u29 Z1470 29),Z6520,(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R u113 Z2506 113),(R (R (R Z7433 u16 16) u80 80) u128 128),(R u113 Z2506 113),(R u113 Z2506 113)⟩,Z3763⟩⟩,⟨⟨⟨(R u36 (R u20 Z157 20) 36),(R (R Z4868 u39 39) u103 103),(R u36 (R u20 Z157 20) 36),(R u36 (R u20 Z157 20) 36)⟩,⟨(R u20 Z1009 20),(R (R (R (R Z5826 u39 39) u62 62) u103 103) u126 126),(R u20 Z1009 20),(R u20 Z1009 20)⟩,⟨(R (R Z1762 u97 97) u100 100),Z6804,(R (R Z1762 u97 97) u100 100),(R (R Z1762 u97 97) u100 100)⟩,⟨(R Z2834 u103 103),Z7592,(R Z2834 u103 103),(R Z2834 u103 103)⟩⟩,⟨⟨(R Z348 u103 103),Z5060,(R Z348 u103 103),(R Z348 u103 103)⟩,⟨Z1204,Z6118,Z1204,Z1204⟩,⟨Z2072,(R (R Z6937 u16 16) u80 80),Z2072,Z2072⟩,⟨Z3018,(R Z7747 u128 128),Z3018,Z3018⟩⟩,⟨⟨Z501,Z5420,Z501,Z501⟩,⟨Z1360,Z6352,Z1360,Z1360⟩,⟨(R u109 Z2321 109),Z7278,(R u109 Z2321 109),(R u109 Z2321 109)⟩,Z3452⟩,⟨⟨(R Z692 u16 16),(R (R Z5596 u62 62) u126 126),(R Z692 u16 16),(R Z692 u16 16)⟩,⟨(R u93 Z1496 93),Z6606,(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u113 Z2553 113),(R (R Z7455 u16 16) u80 80),(R u113 Z2553 113),(R u113 Z2553 113)⟩,Z3848⟩⟩,⟨⟨⟨(R u65 Z232 65),Z4906,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1111,(R (R Z5871 u62 62) u126 126),Z1111,Z1111⟩,⟨(R u36 Z1825 36),Z6821,(R u36 Z1825 36),(R u36 Z1825 36)⟩,⟨Z2852,Z7637,Z2852,Z2852⟩⟩,⟨⟨(R Z374 u16 16),Z5126,(R Z374 u16 16),(R Z374 u16 16)⟩,⟨Z1221,Z6170,Z1221,Z1221⟩,⟨(R u44 Z2151 44),Z6993,(R u44 Z2151 44),(R u44 Z2151 44)⟩,⟨(R u124 Z3082 124),Z7803,(R u124 Z3082 124),(R u124 Z3082 124)⟩⟩,⟨⟨Z531,Z5475,Z531,Z531⟩,⟨Z1396,Z6412,Z1396,Z1396⟩,⟨(R u109 Z2359 109),(R Z7376 u128 128),(R u109 Z2359 109),(R u109 Z2359 109)⟩,Z3509⟩,⟨⟨(R Z772 u80 80),(R (R Z5648 u62 62) u126 126),(R Z772 u80 80),(R Z772 u80 80)⟩,⟨(R u93 Z1534 93),Z6720,(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R u113 Z2612 113),(R (R (R Z7482 u16 16) u80 80) u128 128),(R u113 Z2612 113),(R u113 Z2612 113)⟩,Z4738⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z20 65),Z4744,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u20 Z894 20),(R (R Z5672 u39 39) u103 103),(R u20 Z894 20),(R u20 Z894 20)⟩,⟨(R u29 Z1556 29),(R Z6730 u128 128),(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u113 Z2617 113),Z7489,(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨Z256,Z4920,Z256,Z256⟩,⟨Z1121,Z5962,Z1121,Z1121⟩,⟨(R u36 Z1830 36),(R Z6828 u128 128),(R u36 Z1830 36),(R u36 Z1830 36)⟩,⟨Z2857,Z7644,Z2857,Z2857⟩⟩,⟨⟨Z380,(R (R Z5146 u62 62) u126 126),Z380,Z380⟩,⟨Z1236,Z6200,Z1236,Z1236⟩,⟨Z2179,Z7014,Z2179,Z2179⟩,⟨(R (R u124 (R Z3101 u108 108) 124) u128 128),(R Z7811 u128 128),(R (R u124 (R Z3101 u108 108) 124) u128 128),(R (R u124 (R Z3101 u108 108) 124) u128 128)⟩⟩,⟨⟨Z543,(R (R Z5482 u39 39) u103 103),Z543,Z543⟩,⟨Z1409,Z6426,Z1409,Z1409⟩,⟨Z2382,(R (R Z7400 u16 16) u80 80),Z2382,Z2382⟩,Z3540⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4783,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R Z962 u17 17),(R (R Z5723 u62 62) u126 126),(R Z962 u17 17),(R Z962 u17 17)⟩,⟨(R u93 Z1594 93),Z6769,(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨Z2757,Z7516,Z2757,Z2757⟩⟩,⟨⟨Z287,(R (R Z4977 u62 62) u126 126),Z287,Z287⟩,⟨Z1148,Z5998,Z1148,Z1148⟩,⟨Z1940,(R Z6847 u128 128),Z1940,Z1940⟩,⟨Z2889,Z7664,Z2889,Z2889⟩⟩,⟨⟨Z406,(R (R Z5214 u39 39) u103 103),Z406,Z406⟩,⟨(R u93 Z1287 93),Z6278,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z2232,(R (R Z7080 u16 16) u80 80),Z2232,Z2232⟩,Z3263⟩,⟨⟨Z564,(R (R Z5530 u62 62) u126 126),Z564,Z564⟩,⟨Z1442,Z6480,Z1442,Z1442⟩,⟨(R u44 Z2452 44),(R (R Z7421 u16 16) u80 80),(R u44 Z2452 44),(R u44 Z2452 44)⟩,Z3618⟩⟩,⟨⟨⟨(R u65 Z116 65),(R (R Z4836 u62 62) u126 126),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u20 Z998 20),(R (R (R (R Z5794 u39 39) u62 62) u103 103) u126 126),(R u20 Z998 20),(R u20 Z998 20)⟩,⟨(R (R Z1656 u80 80) u128 128),(R (R Z6791 u16 16) u80 80),(R (R Z1656 u80 80) u128 128),(R (R Z1656 u80 80) u128 128)⟩,⟨Z2796,Z7568,Z2796,Z2796⟩⟩,⟨⟨Z308,(R (R Z5029 u39 39) u103 103),Z308,Z308⟩,⟨Z1190,Z6058,Z1190,Z1190⟩,⟨(R u36 Z2041 36),Z6872,(R u36 Z2041 36),(R u36 Z2041 36)⟩,⟨(R Z2970 u60 60),(R Z7704 u128 128),(R Z2970 u60 60),(R Z2970 u60 60)⟩⟩,⟨⟨Z483,(R (R Z5283 u62 62) u126 126),Z483,Z483⟩,⟨Z1345,(R (R Z6326 u16 16) u80 80),Z1345,Z1345⟩,⟨(R u44 (R u36 Z2257 36) 44),Z7150,(R u44 (R u36 Z2257 36) 44),(R u44 (R u36 Z2257 36) 44)⟩,Z3372⟩,⟨⟨(R (R Z614 u80 80) u108 108),(R (R (R (R Z5564 u39 39) u62 62) u103 103) u126 126),(R (R Z614 u80 80) u108 108),(R (R Z614 u80 80) u108 108)⟩,⟨(R u93 Z1485 93),Z6546,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u113 Z2515 113),(R (R Z7439 u16 16) u80 80),(R u113 Z2515 113),(R u113 Z2515 113)⟩,Z3773⟩⟩,⟨⟨⟨Z172,(R (R Z4876 u39 39) u103 103),Z172,Z172⟩,⟨(R u93 Z1070 93),(R (R Z5834 u39 39) u103 103),(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨(R (R (R Z1812 u97 97) u100 100) u103 103),Z6809,(R (R (R Z1812 u97 97) u100 100) u103 103),(R (R (R Z1812 u97 97) u100 100) u103 103)⟩,⟨Z2840,Z7606,Z2840,Z2840⟩⟩,⟨⟨Z353,Z5088,Z353,Z353⟩,⟨Z1209,Z6130,Z1209,Z1209⟩,⟨(R Z2080 u103 103),Z6948,(R Z2080 u103 103),(R Z2080 u103 103)⟩,⟨(R u124 Z3030 124),(R Z7765 u128 128),(R u124 Z3030 124),(R u124 Z3030 124)⟩⟩,⟨⟨Z506,(R (R Z5435 u39 39) u103 103),Z506,Z506⟩,⟨Z1370,Z6366,Z1370,Z1370⟩,⟨(R u109 Z2326 109),(R (R Z7305 u16 16) u80 80),(R u109 Z2326 109),(R u109 Z2326 109)⟩,Z3462⟩,⟨⟨(R Z718 u80 80),Z5621,(R Z718 u80 80),(R Z718 u80 80)⟩,⟨(R u29 Z1501 29),(R Z6626 u128 128),(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u113 Z2558 113),(R (R Z7462 u16 16) u80 80),(R u113 Z2558 113),(R u113 Z2558 113)⟩,Z3868⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4754,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z901,(R (R Z5681 u39 39) u103 103),Z901,Z901⟩,⟨(R u29 Z1566 29),Z6736,(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R u124 Z2659 124),Z7496,(R u124 Z2659 124),(R u124 Z2659 124)⟩⟩,⟨⟨Z264,Z4931,Z264,Z264⟩,⟨Z1132,Z5974,Z1132,Z1132⟩,⟨(R u36 Z1834 36),Z6833,(R u36 Z1834 36),(R u36 Z1834 36)⟩,⟨Z2867,Z7650,Z2867,Z2867⟩⟩,⟨⟨Z386,Z5161,Z386,Z386⟩,⟨Z1243,Z6242,Z1243,Z1243⟩,⟨(R Z2184 u108 108),(R Z7030 u128 128),(R Z2184 u108 108),(R Z2184 u108 108)⟩,⟨(R u45 (R u29 Z3121 29) 45),(R Z7836 u128 128),(R u45 (R u29 Z3121 29) 45),(R u45 (R u29 Z3121 29) 45)⟩⟩,⟨⟨Z547,(R (R Z5492 u62 62) u126 126),Z547,Z547⟩,⟨Z1413,Z6436,Z1413,Z1413⟩,⟨(R u45 Z2394 45),(R (R Z7405 u16 16) u80 80),(R u45 Z2394 45),(R u45 Z2394 45)⟩,Z3572⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z4805 u39 39) u103 103),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R (R Z984 u81 81) u84 84),(R (R Z5727 u39 39) u103 103),(R (R Z984 u81 81) u84 84),(R (R Z984 u81 81) u84 84)⟩,⟨Z1619,Z6774,Z1619,Z1619⟩,⟨Z2764,Z7526,Z2764,Z2764⟩⟩,⟨⟨Z291,Z4991,Z291,Z291⟩,⟨Z1164,Z6012,Z1164,Z1164⟩,⟨Z1957,Z6852,Z1957,Z1957⟩,⟨Z2893,Z7676,Z2893,Z2893⟩⟩,⟨⟨(R u65 Z441 65),(R (R Z5227 u39 39) u103 103),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1307,(R (R Z6294 u16 16) u80 80),Z1307,Z1307⟩,⟨(R Z2237 u108 108),Z7084,(R Z2237 u108 108),(R Z2237 u108 108)⟩,Z3284⟩,⟨⟨(R u44 Z574 44),Z5537,(R u44 Z574 44),(R u44 Z574 44)⟩,⟨(R u124 Z1449 124),Z6494,(R u124 Z1449 124),(R u124 Z1449 124)⟩,⟨(R (R (R Z2484 u80 80) u108 108) u128 128),(R (R Z7425 u16 16) u80 80),(R (R (R Z2484 u80 80) u108 108) u128 128),(R (R (R Z2484 u80 80) u108 108) u128 128)⟩,Z3651⟩⟩,⟨⟨⟨(R u65 Z126 65),(R (R Z4841 u39 39) u103 103),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u20 Z1002 20),(R (R Z5809 u62 62) u126 126),(R u20 Z1002 20),(R u20 Z1002 20)⟩,⟨(R u36 Z1723 36),Z6795,(R u36 Z1723 36),(R u36 Z1723 36)⟩,⟨Z2815,(R Z7577 u128 128),Z2815,Z2815⟩⟩,⟨⟨Z329,Z5036,Z329,Z329⟩,⟨Z1197,Z6070,Z1197,Z1197⟩,⟨Z2045,(R Z6882 u128 128),Z2045,Z2045⟩,⟨(R u124 Z2986 124),(R Z7731 u128 128),(R u124 Z2986 124),(R u124 Z2986 124)⟩⟩,⟨⟨Z492,(R (R Z5288 u39 39) u103 103),Z492,Z492⟩,⟨Z1353,(R (R Z6336 u16 16) u80 80),Z1353,Z1353⟩,⟨(R u109 Z2314 109),Z7180,(R u109 Z2314 109),(R u109 Z2314 109)⟩,Z3393⟩,⟨⟨(R u45 (R u29 Z628 29) 45),Z5573,(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨(R u93 Z1489 93),Z6572,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u49 Z2527 49),(R (R Z7445 u16 16) u80 80),(R u49 Z2527 49),(R u49 Z2527 49)⟩,Z3818⟩⟩,⟨⟨⟨(R (R Z190 u84 84) u100 100),(R (R Z4882 u39 39) u103 103),(R (R Z190 u84 84) u100 100),(R (R Z190 u84 84) u100 100)⟩,⟨(R u93 Z1083 93),(R (R Z5848 u62 62) u126 126),(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨(R (R Z1817 u97 97) u103 103),Z6814,(R (R Z1817 u97 97) u103 103),(R (R Z1817 u97 97) u103 103)⟩,⟨Z2844,Z7620,Z2844,Z2844⟩⟩,⟨⟨Z359,Z5101,Z359,Z359⟩,⟨(R u20 Z1214 20),Z6140,(R u20 Z1214 20),(R u20 Z1214 20)⟩,⟨(R u109 Z2115 109),Z6965,(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨(R u124 Z3034 124),Z7783,(R u124 Z3034 124),(R u124 Z3034 124)⟩⟩,⟨⟨Z510,Z5455,Z510,Z510⟩,⟨Z1382,Z6386,Z1382,Z1382⟩,⟨(R u45 Z2331 45),Z7314,(R u45 Z2331 45),(R u45 Z2331 45)⟩,Z3467⟩,⟨⟨Z722,(R (R Z5626 u39 39) u103 103),Z722,Z722⟩,⟨(R u29 Z1506 29),Z6660,(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u49 Z2587 49),(R (R Z7466 u16 16) u80 80),(R u49 Z2587 49),(R u49 Z2587 49)⟩,Z3882⟩⟩⟩,⟨⟨⟨⟨(R u1 Z40 1),Z4761,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z928,Z5689,Z928,Z928⟩,⟨(R u93 Z1580 93),Z6742,(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u49 Z2682 49),Z7502,(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨Z275,Z4955,Z275,Z275⟩,⟨Z1139,Z5980,Z1139,Z1139⟩,⟨(R u44 (R u36 Z1838 36) 44),(R Z6838 u128 128),(R u44 (R u36 Z1838 36) 44),(R u44 (R u36 Z1838 36) 44)⟩,⟨Z2873,Z7655,Z2873,Z2873⟩⟩,⟨⟨Z395,(R (R Z5168 u39 39) u103 103),Z395,Z395⟩,⟨(R Z1250 u84 84),Z6252,(R Z1250 u84 84),(R Z1250 u84 84)⟩,⟨(R Z2188 u108 108),(R (R Z7069 u16 16) u80 80),(R Z2188 u108 108),(R Z2188 u108 108)⟩,Z3216⟩,⟨⟨Z555,(R (R Z5508 u62 62) u126 126),Z555,Z555⟩,⟨(R u20 Z1418 20),Z6450,(R u20 Z1418 20),(R u20 Z1418 20)⟩,⟨(R u109 Z2411 109),(R (R (R Z7410 u16 16) u80 80) u128 128),(R u109 Z2411 109),(R u109 Z2411 109)⟩,Z3591⟩⟩,⟨⟨⟨(R u1 Z89 1),Z4812,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R u20 Z990 20),(R (R Z5736 u62 62) u126 126),(R u20 Z990 20),(R u20 Z990 20)⟩,⟨(R Z1629 u16 16),(R (R Z6781 u16 16) u80 80),(R Z1629 u16 16),(R Z1629 u16 16)⟩,⟨Z2776,(R Z7538 u128 128),Z2776,Z2776⟩⟩,⟨⟨Z295,(R (R Z5000 u62 62) u126 126),Z295,Z295⟩,⟨Z1171,Z6020,Z1171,Z1171⟩,⟨Z1969,Z6857,Z1969,Z1969⟩,⟨(R u113 Z2927 113),(R Z7684 u128 128),(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨Z459,(R (R Z5245 u62 62) u126 126),Z459,Z459⟩,⟨Z1328,(R (R Z6302 u16 16) u80 80),Z1328,Z1328⟩,⟨Z2241,Z7101,Z2241,Z2241⟩,Z3320⟩,⟨⟨(R u44 Z585 44),(R (R Z5551 u39 39) u103 103),(R u44 Z585 44),(R u44 Z585 44)⟩,⟨(R u124 Z1458 124),Z6510,(R u124 Z1458 124),(R u124 Z1458 124)⟩,⟨(R u49 Z2491 49),(R (R Z7430 u16 16) u80 80),(R u49 Z2491 49),(R u49 Z2491 49)⟩,Z3758⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4852,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u20 Z1006 20),(R (R (R (R Z5821 u39 39) u62 62) u103 103) u126 126),(R u20 Z1006 20),(R u20 Z1006 20)⟩,⟨(R (R Z1759 u97 97) u100 100),Z6801,(R (R Z1759 u97 97) u100 100),(R (R Z1759 u97 97) u100 100)⟩,⟨Z2822,Z7583,Z2822,Z2822⟩⟩,⟨⟨Z340,(R (R Z5052 u62 62) u126 126),Z340,Z340⟩,⟨Z1201,Z6108,Z1201,Z1201⟩,⟨Z2050,(R (R Z6933 u16 16) u80 80),Z2050,Z2050⟩,⟨(R Z2997 u126 126),Z7737,(R Z2997 u126 126),(R Z2997 u126 126)⟩⟩,⟨⟨Z498,(R (R Z5308 u62 62) u126 126),Z498,Z498⟩,⟨Z1357,(R (R (R Z6348 u16 16) u80 80) u128 128),Z1357,Z1357⟩,⟨(R u109 Z2318 109),Z7238,(R u109 Z2318 109),(R u109 Z2318 109)⟩,Z3427⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z5583,(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u93 Z1493 93),Z6588,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u113 Z2550 113),(R (R Z7451 u16 16) u80 80),(R u113 Z2550 113),(R u113 Z2550 113)⟩,Z3842⟩⟩,⟨⟨⟨(R u1 Z195 1),(R (R Z4899 u62 62) u126 126),(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1098,(R (R Z5862 u62 62) u126 126),Z1098,Z1098⟩,⟨(R u36 Z1822 36),Z6818,(R u36 Z1822 36),(R u36 Z1822 36)⟩,⟨Z2849,Z7633,Z2849,Z2849⟩⟩,⟨⟨Z366,Z5114,Z366,Z366⟩,⟨(R u20 Z1218 20),Z6156,(R u20 Z1218 20),(R u20 Z1218 20)⟩,⟨(R Z2133 u97 97),Z6982,(R Z2133 u97 97),(R Z2133 u97 97)⟩,⟨Z3044,(R Z7790 u128 128),Z3044,Z3044⟩⟩,⟨⟨Z519,(R (R Z5462 u62 62) u126 126),Z519,Z519⟩,⟨Z1391,Z6406,Z1391,Z1391⟩,⟨(R u45 Z2338 45),Z7341,(R u45 Z2338 45),(R u45 Z2338 45)⟩,Z3500⟩,⟨⟨(R Z748 u16 16),(R (R Z5636 u62 62) u126 126),(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R u93 Z1529 93),Z6714,(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨(R u113 Z2603 113),(R (R (R Z7478 u16 16) u80 80) u128 128),(R u113 Z2603 113),(R u113 Z2603 113)⟩,Z3886⟩⟩⟩,⟨⟨⟨⟨(R u65 Z62 65),Z4771,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R (R Z933 u81 81) u84 84),(R (R Z5703 u62 62) u126 126),(R (R Z933 u81 81) u84 84),(R (R Z933 u81 81) u84 84)⟩,⟨(R u93 Z1590 93),Z6758,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u113 Z2720 113),Z7509,(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨Z282,Z4967,Z282,Z282⟩,⟨Z1144,Z5988,Z1144,Z1144⟩,⟨(R (R Z1920 u97 97) u103 103),Z6843,(R (R Z1920 u97 97) u103 103),(R (R Z1920 u97 97) u103 103)⟩,⟨Z2882,(R Z7659 u128 128),Z2882,Z2882⟩⟩,⟨⟨Z402,(R (R Z5181 u62 62) u126 126),Z402,Z402⟩,⟨(R u29 Z1255 29),Z6260,(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨(R u44 Z2199 44),(R (R Z7074 u16 16) u80 80),(R u44 Z2199 44),(R u44 Z2199 44)⟩,(R Z3258 u128 128)⟩,⟨⟨Z560,Z5523,Z560,Z560⟩,⟨Z1425,Z6464,Z1425,Z1425⟩,⟨(R u109 Z2424 109),(R (R Z7414 u16 16) u80 80),(R u109 Z2424 109),(R u109 Z2424 109)⟩,Z3614⟩⟩,⟨⟨⟨(R u1 Z100 1),(R (R Z4824 u62 62) u126 126),(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R u20 Z994 20),(R (R Z5752 u62 62) u126 126),(R u20 Z994 20),(R u20 Z994 20)⟩,⟨Z1643,(R (R Z6785 u16 16) u80 80),Z1643,Z1643⟩,⟨Z2783,Z7558,Z2783,Z2783⟩⟩,⟨⟨Z299,Z5011,Z299,Z299⟩,⟨Z1179,Z6030,Z1179,Z1179⟩,⟨Z1974,(R Z6862 u128 128),Z1974,Z1974⟩,⟨(R u113 Z2939 113),Z7692,(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩,⟨⟨Z472,Z5257,Z472,Z472⟩,⟨Z1336,(R (R Z6312 u16 16) u80 80),Z1336,Z1336⟩,⟨(R u44 Z2249 44),Z7112,(R u44 Z2249 44),(R u44 Z2249 44)⟩,Z3326⟩,⟨⟨Z599,Z5558,Z599,Z599⟩,⟨(R u29 Z1474 29),Z6534,(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R u113 Z2507 113),(R (R Z7434 u16 16) u80 80),(R u113 Z2507 113),(R u113 Z2507 113)⟩,Z3764⟩⟩,⟨⟨⟨(R u20 Z158 20),Z4869,(R u20 Z158 20),(R u20 Z158 20)⟩,⟨(R u20 Z1010 20),(R (R Z5827 u39 39) u103 103),(R u20 Z1010 20),(R u20 Z1010 20)⟩,⟨(R Z1763 u97 97),(R Z6805 u128 128),(R Z1763 u97 97),(R Z1763 u97 97)⟩,⟨(R Z2836 u103 103),Z7593,(R Z2836 u103 103),(R Z2836 u103 103)⟩⟩,⟨⟨(R Z349 u103 103),Z5064,(R Z349 u103 103),(R Z349 u103 103)⟩,⟨Z1205,Z6120,Z1205,Z1205⟩,⟨Z2076,(R (R Z6938 u16 16) u80 80),Z2076,Z2076⟩,⟨(R Z3020 u60 60),Z7754,(R Z3020 u60 60),(R Z3020 u60 60)⟩⟩,⟨⟨Z502,Z5422,Z502,Z502⟩,⟨Z1362,Z6354,Z1362,Z1362⟩,⟨(R u109 Z2322 109),(R (R Z7296 u16 16) u80 80),(R u109 Z2322 109),(R u109 Z2322 109)⟩,Z3454⟩,⟨⟨(R Z694 u16 16),Z5597,(R Z694 u16 16),(R Z694 u16 16)⟩,⟨(R u93 Z1497 93),Z6608,(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u113 Z2554 113),(R (R Z7456 u16 16) u80 80),(R u113 Z2554 113),(R u113 Z2554 113)⟩,Z3852⟩⟩,⟨⟨⟨(R u65 Z233 65),Z4907,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1114,Z5954,Z1114,Z1114⟩,⟨(R u44 (R u36 Z1826 36) 44),Z6823,(R u44 (R u36 Z1826 36) 44),(R u44 (R u36 Z1826 36) 44)⟩,⟨Z2853,Z7638,Z2853,Z2853⟩⟩,⟨⟨(R Z375 u16 16),(R (R Z5130 u39 39) u103 103),(R Z375 u16 16),(R Z375 u16 16)⟩,⟨Z1229,(R (R Z6174 u16 16) u80 80),Z1229,Z1229⟩,⟨(R u44 Z2152 44),Z6995,(R u44 Z2152 44),(R u44 Z2152 44)⟩,⟨(R u124 Z3087 124),Z7804,(R u124 Z3087 124),(R u124 Z3087 124)⟩⟩,⟨⟨Z536,Z5477,Z536,Z536⟩,⟨Z1402,Z6414,Z1402,Z1402⟩,⟨(R u109 Z2360 109),Z7383,(R u109 Z2360 109),(R u109 Z2360 109)⟩,Z3512⟩,⟨⟨(R Z773 u80 80),(R (R Z5652 u62 62) u126 126),(R Z773 u80 80),(R Z773 u80 80)⟩,⟨(R Z1552 u126 126),Z6721,(R Z1552 u126 126),(R Z1552 u126 126)⟩,⟨(R u113 Z2613 113),(R (R Z7484 u16 16) u80 80),(R u113 Z2613 113),(R u113 Z2613 113)⟩,Z4739⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z4745,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u20 Z895 20),Z5673,(R u20 Z895 20),(R u20 Z895 20)⟩,⟨(R u29 Z1557 29),(R (R Z6733 u16 16) u80 80),(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨Z2628,Z7490,Z2628,Z2628⟩⟩,⟨⟨Z261,Z4926,Z261,Z261⟩,⟨Z1122,Z5966,Z1122,Z1122⟩,⟨(R u36 Z1831 36),Z6829,(R u36 Z1831 36),(R u36 Z1831 36)⟩,⟨Z2858,Z7646,Z2858,Z2858⟩⟩,⟨⟨Z382,Z5147,Z382,Z382⟩,⟨Z1237,Z6210,Z1237,Z1237⟩,⟨Z2180,(R Z7015 u128 128),Z2180,Z2180⟩,⟨(R u124 (R Z3102 u108 108) 124),(R Z7814 u128 128),(R u124 (R Z3102 u108 108) 124),(R u124 (R Z3102 u108 108) 124)⟩⟩,⟨⟨Z544,(R (R Z5484 u39 39) u103 103),Z544,Z544⟩,⟨Z1410,Z6428,Z1410,Z1410⟩,⟨(R u45 Z2383 45),(R (R Z7401 u16 16) u80 80),(R u45 Z2383 45),(R u45 Z2383 45)⟩,Z3559⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4799,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z979,Z5724,Z979,Z979⟩,⟨(R u93 Z1595 93),Z6770,(R u93 Z1595 93),(R u93 Z1595 93)⟩,⟨(R Z2758 u62 62),Z7517,(R Z2758 u62 62),(R Z2758 u62 62)⟩⟩,⟨⟨Z288,Z4978,Z288,Z288⟩,⟨Z1154,Z6000,Z1154,Z1154⟩,⟨Z1943,Z6848,Z1943,Z1943⟩,⟨(R Z2890 u128 128),(R Z7666 u128 128),(R Z2890 u128 128),(R Z2890 u128 128)⟩⟩,⟨⟨(R u1 Z408 1),(R (R Z5220 u62 62) u126 126),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R u93 Z1292 93),Z6280,(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨Z2233,(R (R (R Z7081 u16 16) u80 80) u128 128),Z2233,Z2233⟩,Z3272⟩,⟨⟨Z565,Z5531,Z565,Z565⟩,⟨(R u124 Z1443 124),Z6482,(R u124 Z1443 124),(R u124 Z1443 124)⟩,⟨(R Z2459 u16 16),(R (R (R Z7422 u16 16) u80 80) u128 128),(R Z2459 u16 16),(R Z2459 u16 16)⟩,Z3619⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4837,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u20 Z999 20),(R (R Z5795 u39 39) u103 103),(R u20 Z999 20),(R u20 Z999 20)⟩,⟨(R (R Z1657 u80 80) u128 128),(R (R (R Z6792 u16 16) u80 80) u128 128),(R (R Z1657 u80 80) u128 128),(R (R Z1657 u80 80) u128 128)⟩,⟨Z2802,Z7569,Z2802,Z2802⟩⟩,⟨⟨Z317,(R (R Z5032 u39 39) u103 103),Z317,Z317⟩,⟨Z1193,Z6062,Z1193,Z1193⟩,⟨(R u36 Z2042 36),(R Z6873 u128 128),(R u36 Z2042 36),(R u36 Z2042 36)⟩,⟨(R (R Z2972 u60 60) u62 62),Z7709,(R (R Z2972 u60 60) u62 62),(R (R Z2972 u60 60) u62 62)⟩⟩,⟨⟨Z486,Z5284,Z486,Z486⟩,⟨Z1347,(R (R Z6328 u16 16) u80 80),Z1347,Z1347⟩,⟨(R u44 (R u36 Z2260 36) 44),(R Z7151 u128 128),(R u44 (R u36 Z2260 36) 44),(R u44 (R u36 Z2260 36) 44)⟩,Z3382⟩,⟨⟨(R Z615 u108 108),(R (R Z5565 u39 39) u103 103),(R Z615 u108 108),(R Z615 u108 108)⟩,⟨(R u93 Z1486 93),Z6548,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u113 (R (R Z2521 u81 81) u97 97) 113),(R (R Z7442 u16 16) u80 80),(R u113 (R (R Z2521 u81 81) u97 97) 113),(R u113 (R (R Z2521 u81 81) u97 97) 113)⟩,Z3810⟩⟩,⟨⟨⟨Z178,(R (R Z4877 u39 39) u103 103),Z178,Z178⟩,⟨(R u93 Z1076 93),(R (R (R (R Z5837 u39 39) u62 62) u103 103) u126 126),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨(R (R (R Z1813 u97 97) u100 100) u103 103),Z6810,(R (R (R Z1813 u97 97) u100 100) u103 103),(R (R (R Z1813 u97 97) u100 100) u103 103)⟩,⟨Z2841,(R Z7611 u128 128),Z2841,Z2841⟩⟩,⟨⟨Z354,(R (R Z5094 u39 39) u103 103),Z354,Z354⟩,⟨Z1210,Z6134,Z1210,Z1210⟩,⟨(R (R Z2081 u100 100) u103 103),Z6953,(R (R Z2081 u100 100) u103 103),(R (R Z2081 u100 100) u103 103)⟩,⟨(R u124 Z3031 124),Z7770,(R u124 Z3031 124),(R u124 Z3031 124)⟩⟩,⟨⟨Z507,(R (R Z5441 u62 62) u126 126),Z507,Z507⟩,⟨Z1376,Z6368,Z1376,Z1376⟩,⟨(R u109 Z2328 109),(R (R (R Z7306 u16 16) u80 80) u128 128),(R u109 Z2328 109),(R u109 Z2328 109)⟩,Z3463⟩,⟨⟨(R Z719 u80 80),(R (R Z5623 u62 62) u126 126),(R Z719 u80 80),(R Z719 u80 80)⟩,⟨(R u29 Z1502 29),(R Z6628 u128 128),(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨Z2574,(R (R Z7463 u16 16) u80 80),Z2574,Z2574⟩,Z3875⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u81 81) u97 97),Z4755,(R (R (R u65 Z34 65) u81 81) u97 97),(R (R (R u65 Z34 65) u81 81) u97 97)⟩,⟨(R Z908 u17 17),(R (R Z5683 u39 39) u103 103),(R Z908 u17 17),(R Z908 u17 17)⟩,⟨(R u29 Z1567 29),Z6738,(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u124 Z2665 124),Z7498,(R u124 Z2665 124),(R u124 Z2665 124)⟩⟩,⟨⟨Z265,(R (R Z4935 u62 62) u126 126),Z265,Z265⟩,⟨Z1133,Z5976,Z1133,Z1133⟩,⟨(R u44 (R u36 Z1835 36) 44),Z6834,(R u44 (R u36 Z1835 36) 44),(R u44 (R u36 Z1835 36) 44)⟩,⟨Z2869,(R Z7651 u128 128),Z2869,Z2869⟩⟩,⟨⟨Z389,(R (R Z5163 u62 62) u126 126),Z389,Z389⟩,⟨Z1247,Z6244,Z1247,Z1247⟩,⟨(R Z2185 u108 108),(R (R Z7053 u16 16) u80 80),(R Z2185 u108 108),(R Z2185 u108 108)⟩,⟨(R u109 (R u93 Z3147 93) 109),(R Z7839 u128 128),(R u109 (R u93 Z3147 93) 109),(R u109 (R u93 Z3147 93) 109)⟩⟩,⟨⟨Z548,(R (R Z5497 u62 62) u126 126),Z548,Z548⟩,⟨Z1414,Z6438,Z1414,Z1414⟩,⟨(R u45 Z2395 45),(R (R Z7406 u16 16) u80 80),(R u45 Z2395 45),(R u45 Z2395 45)⟩,Z3575⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4806,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R (R Z985 u81 81) u84 84),(R (R Z5728 u39 39) u103 103),(R (R Z985 u81 81) u84 84),(R (R Z985 u81 81) u84 84)⟩,⟨Z1624,(R Z6778 u128 128),Z1624,Z1624⟩,⟨Z2770,(R Z7530 u128 128),Z2770,Z2770⟩⟩,⟨⟨Z292,(R (R Z4994 u39 39) u103 103),Z292,Z292⟩,⟨Z1167,Z6014,Z1167,Z1167⟩,⟨Z1962,Z6853,Z1962,Z1962⟩,⟨(R u49 Z2895 49),(R Z7677 u128 128),(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨(R u65 Z446 65),Z5231,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1310,(R (R Z6298 u16 16) u80 80),Z1310,Z1310⟩,⟨(R Z2238 u108 108),Z7089,(R Z2238 u108 108),(R Z2238 u108 108)⟩,Z3317⟩,⟨⟨(R u44 Z575 44),Z5538,(R u44 Z575 44),(R u44 Z575 44)⟩,⟨Z1451,Z6496,Z1451,Z1451⟩,⟨(R (R Z2485 u80 80) u128 128),(R (R Z7426 u16 16) u80 80),(R (R Z2485 u80 80) u128 128),(R (R Z2485 u80 80) u128 128)⟩,Z3726⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4842,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u20 Z1003 20),(R (R Z5812 u62 62) u126 126),(R u20 Z1003 20),(R u20 Z1003 20)⟩,⟨(R Z1737 u33 33),Z6796,(R Z1737 u33 33),(R Z1737 u33 33)⟩,⟨Z2817,Z7578,Z2817,Z2817⟩⟩,⟨⟨Z331,(R (R Z5040 u62 62) u126 126),Z331,Z331⟩,⟨Z1198,Z6078,Z1198,Z1198⟩,⟨(R u36 Z2047 36),(R (R Z6886 u16 16) u80 80),(R u36 Z2047 36),(R u36 Z2047 36)⟩,⟨(R u124 Z2987 124),Z7733,(R u124 Z2987 124),(R u124 Z2987 124)⟩⟩,⟨⟨Z495,(R (R (R (R Z5290 u39 39) u62 62) u103 103) u126 126),Z495,Z495⟩,⟨Z1354,(R (R Z6342 u16 16) u80 80),Z1354,Z1354⟩,⟨(R u109 Z2315 109),(R (R Z7191 u16 16) u80 80),(R u109 Z2315 109),(R u109 Z2315 109)⟩,Z3395⟩,⟨⟨(R u45 (R u29 Z634 29) 45),(R (R Z5575 u62 62) u126 126),(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨(R u93 Z1490 93),Z6578,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u49 Z2528 49),(R (R Z7447 u16 16) u80 80),(R u49 Z2528 49),(R u49 Z2528 49)⟩,Z3823⟩⟩,⟨⟨⟨(R (R Z191 u84 84) u100 100),(R (R Z4887 u62 62) u126 126),(R (R Z191 u84 84) u100 100),(R (R Z191 u84 84) u100 100)⟩,⟨(R u93 Z1088 93),(R (R Z5852 u62 62) u126 126),(R u93 Z1088 93),(R u93 Z1088 93)⟩,⟨(R u36 Z1819 36),Z6815,(R u36 Z1819 36),(R u36 Z1819 36)⟩,⟨Z2845,Z7621,Z2845,Z2845⟩⟩,⟨⟨Z360,Z5106,Z360,Z360⟩,⟨Z1215,Z6146,Z1215,Z1215⟩,⟨(R u109 Z2116 109),Z6972,(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨(R u124 Z3035 124),Z7785,(R u124 Z3035 124),(R u124 Z3035 124)⟩⟩,⟨⟨Z511,(R (R Z5456 u39 39) u103 103),Z511,Z511⟩,⟨Z1383,Z6394,Z1383,Z1383⟩,⟨(R u45 Z2333 45),Z7318,(R u45 Z2333 45),(R u45 Z2333 45)⟩,Z3489⟩,⟨⟨Z724,(R (R Z5628 u39 39) u103 103),Z724,Z724⟩,⟨(R u29 Z1508 29),Z6664,(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u49 Z2588 49),(R (R (R Z7467 u16 16) u80 80) u128 128),(R u49 Z2588 49),(R u49 Z2588 49)⟩,Z3883⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),(R (R Z4766 u62 62) u126 126),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R (R Z930 u81 81) u84 84),(R (R Z5691 u62 62) u126 126),(R (R Z930 u81 81) u84 84),(R (R Z930 u81 81) u84 84)⟩,⟨(R u93 Z1581 93),(R (R Z6749 u16 16) u80 80),(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u113 Z2708 113),Z7503,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨Z276,(R (R Z4958 u39 39) u103 103),Z276,Z276⟩,⟨Z1140,Z5982,Z1140,Z1140⟩,⟨(R u109 Z1905 109),Z6839,(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨Z2876,Z7656,Z2876,Z2876⟩⟩,⟨⟨Z398,(R (R (R (R Z5170 u39 39) u62 62) u103 103) u126 126),Z398,Z398⟩,⟨Z1251,Z6254,Z1251,Z1251⟩,⟨Z2189,(R (R Z7070 u16 16) u80 80),Z2189,Z2189⟩,Z3234⟩,⟨⟨Z556,(R (R Z5519 u62 62) u126 126),Z556,Z556⟩,⟨Z1419,Z6456,Z1419,Z1419⟩,⟨(R u109 Z2412 109),(R (R Z7411 u16 16) u80 80),(R u109 Z2412 109),(R u109 Z2412 109)⟩,Z3594⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4815,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u20 Z991 20),(R (R Z5741 u62 62) u126 126),(R u20 Z991 20),(R u20 Z991 20)⟩,⟨(R Z1630 u16 16),(R (R Z6782 u16 16) u80 80),(R Z1630 u16 16),(R Z1630 u16 16)⟩,⟨Z2779,Z7552,Z2779,Z2779⟩⟩,⟨⟨Z296,Z5001,Z296,Z296⟩,⟨Z1172,Z6022,Z1172,Z1172⟩,⟨Z1971,Z6858,Z1971,Z1971⟩,⟨(R u113 Z2928 113),(R Z7686 u128 128),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨Z465,(R (R Z5250 u39 39) u103 103),Z465,Z465⟩,⟨Z1329,(R (R Z6303 u16 16) u80 80),Z1329,Z1329⟩,⟨(R u44 Z2243 44),(R Z7106 u128 128),(R u44 Z2243 44),(R u44 Z2243 44)⟩,Z3321⟩,⟨⟨(R Z586 u16 16),Z5553,(R Z586 u16 16),(R Z586 u16 16)⟩,⟨(R Z1460 u84 84),Z6512,(R Z1460 u84 84),(R Z1460 u84 84)⟩,⟨(R u49 Z2492 49),(R (R Z7431 u16 16) u80 80),(R u49 Z2492 49),(R u49 Z2492 49)⟩,Z3759⟩⟩,⟨⟨⟨Z139,Z4855,Z139,Z139⟩,⟨(R u20 Z1007 20),(R (R Z5822 u39 39) u103 103),(R u20 Z1007 20),(R u20 Z1007 20)⟩,⟨(R (R Z1760 u97 97) u100 100),Z6802,(R (R Z1760 u97 97) u100 100),(R (R Z1760 u97 97) u100 100)⟩,⟨Z2828,Z7585,Z2828,Z2828⟩⟩,⟨⟨Z343,(R (R Z5056 u62 62) u126 126),Z343,Z343⟩,⟨(R u20 Z1202 20),(R (R Z6110 u16 16) u80 80),(R u20 Z1202 20),(R u20 Z1202 20)⟩,⟨Z2070,(R (R Z6934 u16 16) u80 80),Z2070,Z2070⟩,⟨Z2999,(R Z7740 u128 128),Z2999,Z2999⟩⟩,⟨⟨Z499,Z5309,Z499,Z499⟩,⟨Z1358,Z6349,Z1358,Z1358⟩,⟨(R u109 Z2319 109),Z7239,(R u109 Z2319 109),(R u109 Z2319 109)⟩,Z3434⟩,⟨⟨(R u109 (R u93 Z664 93) 109),(R (R Z5586 u62 62) u126 126),(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u93 Z1494 93),Z6594,(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u113 Z2551 113),(R (R (R Z7452 u16 16) u80 80) u128 128),(R u113 Z2551 113),(R u113 Z2551 113)⟩,Z3845⟩⟩,⟨⟨⟨(R u65 Z221 65),(R (R Z4903 u62 62) u126 126),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1107,(R (R Z5864 u62 62) u126 126),Z1107,Z1107⟩,⟨(R u44 (R u36 Z1823 36) 44),Z6819,(R u44 (R u36 Z1823 36) 44),(R u44 (R u36 Z1823 36) 44)⟩,⟨Z2850,Z7634,Z2850,Z2850⟩⟩,⟨⟨Z369,(R (R Z5119 u39 39) u103 103),Z369,Z369⟩,⟨(R u20 Z1219 20),Z6162,(R u20 Z1219 20),(R u20 Z1219 20)⟩,⟨Z2136,Z6984,Z2136,Z2136⟩,⟨Z3051,(R Z7793 u128 128),Z3051,Z3051⟩⟩,⟨⟨Z522,(R (R Z5473 u39 39) u103 103),Z522,Z522⟩,⟨Z1394,Z6408,Z1394,Z1394⟩,⟨(R u109 Z2356 109),Z7364,(R u109 Z2356 109),(R u109 Z2356 109)⟩,Z3501⟩,⟨⟨Z750,(R (R Z5641 u62 62) u126 126),Z750,Z750⟩,⟨(R u93 Z1531 93),(R (R Z6716 u16 16) u80 80),(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u113 Z2604 113),(R (R Z7479 u16 16) u80 80),(R u113 Z2604 113),(R u113 Z2604 113)⟩,Z4733⟩⟩⟩,⟨⟨⟨⟨(R u65 Z63 65),Z4773,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R Z934 u81 81),Z5704,(R Z934 u81 81),(R Z934 u81 81)⟩,⟨(R u93 Z1591 93),(R (R Z6764 u16 16) u80 80),(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨Z2731,(R Z7511 u128 128),Z2731,Z2731⟩⟩,⟨⟨Z284,Z4968,Z284,Z284⟩,⟨Z1145,Z5990,Z1145,Z1145⟩,⟨Z1924,Z6844,Z1924,Z1924⟩,⟨Z2885,Z7661,Z2885,Z2885⟩⟩,⟨⟨(R Z403 u80 80),(R (R Z5188 u62 62) u126 126),(R Z403 u80 80),(R Z403 u80 80)⟩,⟨(R Z1278 u17 17),Z6264,(R Z1278 u17 17),(R Z1278 u17 17)⟩,⟨Z2209,(R (R Z7076 u16 16) u80 80),Z2209,Z2209⟩,(R Z3259 u128 128)⟩,⟨⟨Z561,(R (R Z5524 u39 39) u103 103),Z561,Z561⟩,⟨(R u20 Z1427 20),Z6470,(R u20 Z1427 20),(R u20 Z1427 20)⟩,⟨(R Z2433 u103 103),(R (R Z7415 u16 16) u80 80),(R Z2433 u103 103),(R Z2433 u103 103)⟩,Z3615⟩⟩,⟨⟨⟨(R u1 Z101 1),Z4826,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R u20 Z995 20),(R (R Z5789 u39 39) u103 103),(R u20 Z995 20),(R u20 Z995 20)⟩,⟨(R Z1653 u80 80),(R (R Z6787 u16 16) u80 80),(R Z1653 u80 80),(R Z1653 u80 80)⟩,⟨(R Z2784 u126 126),(R Z7560 u128 128),(R Z2784 u126 126),(R Z2784 u126 126)⟩⟩,⟨⟨Z300,(R (R Z5021 u39 39) u103 103),Z300,Z300⟩,⟨Z1180,(R (R Z6042 u16 16) u80 80),Z1180,Z1180⟩,⟨Z1975,Z6869,Z1975,Z1975⟩,⟨Z2942,Z7694,Z2942,Z2942⟩⟩,⟨⟨Z475,(R (R Z5260 u39 39) u103 103),Z475,Z475⟩,⟨Z1341,(R (R Z6314 u16 16) u80 80),Z1341,Z1341⟩,⟨(R u44 (R u36 Z2251 36) 44),(R Z7117 u128 128),(R u44 (R u36 Z2251 36) 44),(R u44 (R u36 Z2251 36) 44)⟩,Z3327⟩,⟨⟨Z605,(R (R Z5559 u39 39) u103 103),Z605,Z605⟩,⟨(R u29 Z1477 29),Z6536,(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u113 Z2508 113),(R (R Z7435 u16 16) u80 80),(R u113 Z2508 113),(R u113 Z2508 113)⟩,Z3765⟩⟩,⟨⟨⟨(R u36 Z159 36),Z4872,(R u36 Z159 36),(R u36 Z159 36)⟩,⟨(R u20 Z1011 20),(R (R Z5828 u39 39) u103 103),(R u20 Z1011 20),(R u20 Z1011 20)⟩,⟨Z1765,Z6806,Z1765,Z1765⟩,⟨(R Z2837 u103 103),(R Z7596 u128 128),(R Z2837 u103 103),(R Z2837 u103 103)⟩⟩,⟨⟨(R Z350 u103 103),(R (R Z5065 u39 39) u103 103),(R Z350 u103 103),(R Z350 u103 103)⟩,⟨(R u20 Z1206 20),Z6122,(R u20 Z1206 20),(R u20 Z1206 20)⟩,⟨(R (R Z2077 u100 100) u103 103),(R (R Z6940 u16 16) u80 80),(R (R Z2077 u100 100) u103 103),(R (R Z2077 u100 100) u103 103)⟩,⟨(R u124 Z3026 124),(R Z7758 u128 128),(R u124 Z3026 124),(R u124 Z3026 124)⟩⟩,⟨⟨Z503,(R (R Z5423 u39 39) u103 103),Z503,Z503⟩,⟨Z1364,Z6356,Z1364,Z1364⟩,⟨(R u109 Z2323 109),(R (R Z7297 u16 16) u80 80),(R u109 Z2323 109),(R u109 Z2323 109)⟩,Z3455⟩,⟨⟨(R Z695 u16 16),(R (R Z5600 u39 39) u103 103),(R Z695 u16 16),(R Z695 u16 16)⟩,⟨(R u93 Z1498 93),Z6614,(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u113 Z2555 113),(R (R Z7457 u16 16) u80 80),(R u113 Z2555 113),(R u113 Z2555 113)⟩,Z3854⟩⟩,⟨⟨⟨Z244,Z4909,Z244,Z244⟩,⟨Z1116,Z5956,Z1116,Z1116⟩,⟨(R u44 (R u36 Z1827 36) 44),Z6824,(R u44 (R u36 Z1827 36) 44),(R u44 (R u36 Z1827 36) 44)⟩,⟨Z2854,Z7640,Z2854,Z2854⟩⟩,⟨⟨(R Z377 u16 16),(R (R Z5136 u62 62) u126 126),(R Z377 u16 16),(R Z377 u16 16)⟩,⟨Z1230,Z6178,Z1230,Z1230⟩,⟨Z2156,Z7003,Z2156,Z2156⟩,⟨(R u124 Z3093 124),Z7806,(R u124 Z3093 124),(R u124 Z3093 124)⟩⟩,⟨⟨Z539,(R (R Z5479 u62 62) u126 126),Z539,Z539⟩,⟨Z1406,Z6416,Z1406,Z1406⟩,⟨(R u109 Z2362 109),Z7386,(R u109 Z2362 109),(R u109 Z2362 109)⟩,Z3531⟩,⟨⟨(R Z774 u80 80),(R (R Z5655 u39 39) u103 103),(R Z774 u80 80),(R Z774 u80 80)⟩,⟨Z1553,Z6722,Z1553,Z1553⟩,⟨(R u113 Z2614 113),(R (R (R Z7485 u16 16) u80 80) u128 128),(R u113 Z2614 113),(R u113 Z2614 113)⟩,Z4740⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p26594 ok26594)
