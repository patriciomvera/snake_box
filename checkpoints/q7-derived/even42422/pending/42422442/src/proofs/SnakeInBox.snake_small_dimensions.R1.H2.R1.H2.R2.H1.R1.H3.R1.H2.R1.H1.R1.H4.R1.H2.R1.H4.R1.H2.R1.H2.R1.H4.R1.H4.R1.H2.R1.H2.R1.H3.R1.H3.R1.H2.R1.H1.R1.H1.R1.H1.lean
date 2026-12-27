import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1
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
private def s30939 : Store4 := (node (node (node (node (node (node (lf 1106053) (lf 3391835) (lf 1106053) (lf 1106053)) (node (lf 61026049777679) (lf 8265096207105371308084) (lf 61026049777679) (lf 61026049777679)) (node (lf 44535388872717) (lf 81372987424776) (lf 44535388872717) (lf 44535388872717)) (lf 132507057873101)) (node (node (lf 3020136461) (lf 7084360458003596869660) (lf 3020136461) (lf 3020136461)) (node (lf 134702859493557) (lf 138555109113976) (lf 134702859493557) (lf 134702859493557)) (node (lf 14430150867) (lf 7305658327697637818380) (lf 14430150867) (lf 14430150867)) (lf 1085498367919390896)) (node (node (lf 810733704834072708) (lf 131951999451166) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 94905178124558540946620442) (lf 1071941932995690510) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 6510321749) (lf 7305739396888977145876) (lf 6510321749) (lf 6510321749)) (lf 8121147449)) (node (node (lf 15033958556) (lf 123159530176596) (lf 15033958556) (lf 15033958556)) (node (lf 11953940565910847266820) (lf 1130531062973005892) (lf 11953940565910847266820) (lf 11953940565910847266820)) (node (lf 16443547845) (lf 135251742343216) (lf 16443547845) (lf 16443547845)) (lf 3490077))) (node (node (node (lf 9463472261) (lf 3195245) (lf 9463472261) (lf 9463472261)) (node (lf 131403384938639) (lf 8855401025763917086774) (lf 131403384938639) (lf 131403384938639)) (node (lf 130305886822541) (lf 7231952413996934955016) (lf 130305886822541) (lf 130305886822541)) (lf 9298240007368016167084)) (node (node (lf 918828892453707908) (lf 9298077833243826683932) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 93696104730989123407855638) (lf 882790748243132424) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 134704470319253) (lf 8707754992490189996044) (lf 134704470319253) (lf 134704470319253)) (lf 112434676557187077582389300)) (node (node (lf 118209782145159) (lf 100067235512366) (lf 118209782145159) (lf 118209782145159)) (node (lf 9224227824150015983770) (lf 1044920335768289302) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 14832803997) (lf 6789149499130388987926) (lf 14832803997) (lf 14832803997)) (lf 2056315)) (node (node (lf 10847144912193109417990) (lf 9297942734051098345516) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 12027736550504451858438) (lf 13959299099) (lf 12027736550504451858438) (lf 12027736550504451858438)) (node (lf 16577798375) (lf 127555697705016) (lf 16577798375) (lf 16577798375)) (lf 3309863))) (node (node (node (lf 2617368583) (lf 3383707) (lf 2617368583) (lf 2617368583)) (node (lf 7583834161) (lf 131954281152576) (lf 7583834161) (lf 7583834161)) (node (lf 12322848423588385046542) (lf 8781587002582412951560) (lf 12322848423588385046542) (lf 12322848423588385046542)) (lf 1974385)) (node (node (lf 5435940877) (lf 112160789856286) (lf 5435940877) (lf 5435940877)) (node (lf 135801968320663) (lf 698136016963354636) (lf 135801968320663) (lf 135801968320663)) (node (lf 118211661586583) (lf 82472901722126) (lf 118211661586583) (lf 118211661586583)) (lf 139104664461525)) (node (node (lf 253979) (lf 138550545711156) (lf 253979) (lf 253979)) (node (lf 12685058221) (lf 1130531060959739942) (lf 12685058221) (lf 12685058221)) (node (lf 1585320401457348688) (lf 114359276273686) (lf 1585320401457348688) (lf 1585320401457348688)) (lf 8389599345)) (node (node (lf 15771984011) (lf 112161729380396) (lf 15771984011) (lf 15771984011)) (node (lf 57729259986953) (lf 1130534363923857512) (lf 57729259986953) (lf 57729259986953)) (node (lf 13282196222757368004680) (lf 127556503011396) (lf 13282196222757368004680) (lf 13282196222757368004680)) (lf 3350935))) (node (node (node (lf 1122313) (lf 117658213859356) (lf 1122313) (lf 1122313)) (node (lf 12282388627) (lf 138552156323916) (lf 12282388627) (lf 12282388627)) (node (lf 62128917192777) (lf 8559928838321111941132) (lf 62128917192777) (lf 62128917192777)) (lf 7584161841)) (node (node (lf 12013723795) (lf 7527091324072197799966) (lf 12013723795) (lf 12013723795)) (node (lf 106115288719541) (lf 698139315632504846) (lf 106115288719541) (lf 106115288719541)) (node (lf 1827037) (lf 8781587005880947834894) (lf 1827037) (lf 1827037)) (lf 136905775440087)) (node (node (lf 10551816850382935736334) (lf 131954281152576) (lf 10551816850382935736334) (lf 10551816850382935736334)) (node (lf 12819292335) (lf 1130538758212337712) (lf 12819292335) (lf 12819292335)) (node (lf 1876069) (lf 9076626837863919976486) (lf 1876069) (lf 1876069)) (lf 3514795)) (node (node (lf 130304007577765) (lf 117659421818926) (lf 130304007577765) (lf 130304007577765)) (node (lf 1044949476249747652) (lf 8559919828922833928200) (lf 1044949476249747652) (lf 1044949476249747652)) (node (lf 7449976939) (lf 134154378182736) (lf 7449976939) (lf 7449976939)) (lf 3424585)))) (node (node (node (node (lf 1204359) (lf 3375457) (lf 1204359) (lf 1204359)) (node (lf 97318524510351) (lf 117659824472116) (lf 97318524510351) (lf 97318524510351)) (node (lf 100344827939109294114947140) (lf 6789077433839769534472) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (lf 130307900154029)) (node (node (lf 95118293049483) (lf 8264952078723155656732) (lf 95118293049483) (lf 95118293049483)) (node (lf 103915996881045) (lf 2056219) (lf 103915996881045) (lf 103915996881045)) (node (lf 14430134419) (lf 7674638245168773726220) (lf 14430134419) (lf 14430134419)) (lf 16577896691)) (node (node (lf 954862087519248516) (lf 95669054717996) (lf 954862087519248516) (lf 954862087519248516)) (node (lf 1548443) (lf 1130494775867523092) (lf 1548443) (lf 1548443)) (node (lf 6241820749) (lf 107762072190996) (lf 6241820749) (lf 6241820749)) (lf 66528306077753)) (node (node (lf 10773348927599370608644) (lf 1736788) (lf 10773348927599370608644) (lf 10773348927599370608644)) (node (lf 125908377215173) (lf 1130537660042870852) (lf 125908377215173) (lf 125908377215173)) (node (lf 1892455) (lf 7674728341350577111096) (lf 1892455) (lf 1892455)) (lf 3440927))) (node (node (node (lf 10000375941) (lf 3285391) (lf 10000375941) (lf 10000375941)) (node (lf 8781442908838841073806) (lf 109964048269376) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 8707800064226900869260) (lf 8560117987306438590472) (lf 8707800064226900869260) (lf 8707800064226900869260)) (lf 9298240007367613317292)) (node (node (lf 385039) (lf 8855392004271011168284) (lf 385039) (lf 385039)) (node (lf 105015777091751) (lf 936833943771676680) (lf 105015777091751) (lf 105015777091751)) (node (lf 1098999269653364932) (lf 129751768203276) (lf 1098999269653364932) (lf 1098999269653364932)) (lf 139104933028083)) (node (node (lf 963870385950048390) (lf 131953073193006) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 4362575901) (lf 792723704772952100) (lf 4362575901) (lf 4362575901)) (node (lf 9298167940976408625308) (lf 7674638250666331865110) (lf 9298167940976408625308) (lf 9298167940976408625308)) (lf 2072827)) (node (node (lf 100067236438150) (lf 9297969755648862617644) (lf 100067236438150) (lf 100067236438150)) (node (lf 127008023044231) (lf 1130533262801600592) (lf 127008023044231) (lf 127008023044231)) (node (lf 16040911047) (lf 135252279214136) (lf 16040911047) (lf 16040911047)) (lf 3457325))) (node (node (node (lf 4765048839) (lf 6346391615862070296604) (lf 4765048839) (lf 4765048839)) (node (lf 132504104607919) (lf 8855355999663247949896) (lf 132504104607919) (lf 132504104607919)) (node (lf 6510223437) (lf 129751499767816) (lf 6510223437) (lf 6510223437)) (lf 62129856946225)) (node (node (lf 3288440841) (lf 1294366) (lf 3288440841) (lf 3288440841)) (node (lf 9076626847213796245654) (lf 1130500272888872972) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 1108007568553951430) (lf 6789194530728616263694) (lf 1108007568553951430) (lf 1108007568553951430)) (lf 9298276040563618513108)) (node (node (lf 1269899) (lf 116560447045686) (lf 1269899) (lf 1269899)) (node (lf 16980091053) (lf 882802294390292528) (lf 16980091053) (lf 16980091053)) (node (lf 843877) (lf 130851950936086) (lf 843877) (lf 843877)) (lf 8389533761)) (node (node (lf 59926672416805) (lf 123156845821996) (lf 59926672416805) (lf 59926672416805)) (node (lf 57729796874249) (lf 1130537662727225452) (lf 57729796874249) (lf 57729796874249)) (node (lf 132506789404873) (lf 114362497499206) (lf 132506789404873) (lf 132506789404873)) (lf 3473729))) (node (node (node (lf 109960357789828) (lf 1277980) (lf 109960357789828) (lf 109960357789828)) (node (lf 1482805) (lf 131955757547606) (lf 1482805) (lf 1482805)) (node (lf 123709085556937) (lf 6789068428839538032652) (lf 123709085556937) (lf 123709085556937)) (lf 132507192107217)) (node (node (lf 1220629) (lf 9150449838557864919070) (lf 1220629) (lf 1220629)) (node (lf 105565532897460) (lf 792718756098211854) (lf 105565532897460) (lf 105565532897460)) (node (lf 1810587) (lf 135249460641806) (lf 1810587) (lf 1810587)) (lf 135805189939383)) (node (node (lf 10671546511) (lf 112163608428616) (lf 10671546511) (lf 10671546511)) (node (lf 4362543153) (lf 1044936279022436408) (lf 4362543153) (lf 4362543153)) (node (lf 7047258149) (lf 127554489745446) (lf 7047258149) (lf 7047258149)) (lf 3440913)) (node (node (lf 130304812884133) (lf 7084369478396991160372) (lf 130304812884133) (lf 130304812884133)) (node (lf 1044949476249747592) (lf 6493893499862860808200) (lf 1044949476249747592) (lf 1044949476249747592)) (node (lf 16040943819) (lf 134155988795496) (lf 16040943819) (lf 16040943819)) (lf 3490125)))) (node (node (node (node (lf 872488965) (lf 3490145) (lf 872488965) (lf 872488965)) (node (lf 131403519221927) (lf 138550545711156) (lf 131403519221927) (lf 131403519221927)) (node (lf 130306155323595) (lf 8559964864919107715080) (lf 130306155323595) (lf 130306155323595)) (lf 139104396091597)) (node (node (lf 112710479093893) (lf 100066027552796) (lf 112710479093893) (lf 112710479093893)) (node (lf 9002857885867424759956) (lf 1130481580922486792) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 64327135158341) (lf 101164465455116) (lf 64327135158341) (lf 64327135158341)) (lf 16577880243)) (node (node (lf 5838921751) (lf 109962706092076) (lf 5838921751) (lf 5838921751)) (node (lf 1564827) (lf 1130512368053829652) (lf 1564827) (lf 1564827)) (node (lf 6241755165) (lf 9002947938064399990804) (lf 6241755165) (lf 6241755165)) (lf 136905775456441)) (node (node (lf 98967590576260) (lf 138553498501216) (lf 98967590576260) (lf 98967590576260)) (node (lf 117111747289221) (lf 13288824902) (lf 117111747289221) (lf 117111747289221)) (node (lf 7047274535) (lf 108863999754296) (lf 7047274535) (lf 7047274535)) (lf 3195173))) (node (node (node (lf 13221666949) (lf 3252619) (lf 13221666949) (lf 13221666949)) (node (lf 1450033) (lf 116561118134336) (lf 1450033) (lf 1450033)) (node (lf 7449747527) (lf 9002893888271801679880) (lf 7449747527) (lf 7449747527)) (lf 132507192090799)) (node (node (lf 783713206178758790) (lf 131951865233436) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 135802102669479) (lf 1044920334828765192) (lf 135802102669479) (lf 135802102669479)) (node (lf 9003002017000365523092) (lf 5534689832924518449166) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 139104664576181)) (node (node (lf 3825393673) (lf 100067638165556) (lf 3825393673) (lf 3825393673)) (node (lf 8389107765) (lf 1130500274633703462) (lf 8389107765) (lf 8389107765)) (node (lf 6510338079) (lf 7305739397988488773654) (lf 6510338079) (lf 6510338079)) (lf 8389566573)) (node (node (lf 1035927981531652230) (lf 7379562415175108132908) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 1035945575462789254) (lf 15570526312) (lf 1035945575462789254) (lf 1035945575462789254)) (node (lf 15503777959) (lf 9076870042139403075640) (lf 15503777959) (lf 15503777959)) (lf 3506479))) (node (node (node (lf 13355786375) (lf 94568469331996) (lf 13355786375) (lf 13355786375)) (node (lf 1080969475564880044) (lf 138551887888456) (lf 1080969475564880044) (lf 1080969475564880044)) (node (lf 7584096337) (lf 8781695088973470040072) (lf 7584096337) (lf 7584096337)) (lf 7584211025)) (node (node (lf 1225005487863463944) (lf 94568603549726) (lf 1225005487863463944) (lf 1225005487863463944)) (node (lf 35737953558581) (lf 936833944040112140) (lf 35737953558581) (lf 35737953558581)) (node (lf 1108007568553853078) (lf 7674674275065304383502) (lf 1108007568553853078) (lf 1108007568553853078)) (lf 9298262528114529304756)) (node (node (lf 10478164998020038606868) (lf 136351656640566) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 4362592303) (lf 936845489918836784) (lf 4362592303) (lf 4362592303)) (node (lf 1594336947366314084) (lf 96768029491236) (lf 1594336947366314084) (lf 1594336947366314084)) (lf 8120967233)) (node (node (lf 97318390292645) (lf 98967723868206) (lf 97318390292645) (lf 97318390292645)) (node (lf 110514274869385) (lf 5239505895649074839560) (lf 110514274869385) (lf 110514274869385)) (node (lf 136904835899593) (lf 127556637229126) (lf 136904835899593) (lf 136904835899593)) (lf 3178821))) (node (node (node (lf 9597722763) (lf 7379472334386467536924) (lf 9597722763) (lf 9597722763)) (node (lf 93091568025198314593337364) (lf 9298240000213807661152) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 123159329734856) (lf 6124994649384040972300) (lf 123159329734856) (lf 123159329734856)) (lf 132507191877809)) (node (node (lf 46732801187861) (lf 7896125284738862252062) (lf 46732801187861) (lf 46732801187861)) (node (lf 136352328261812) (lf 891797947900542990) (lf 136352328261812) (lf 136352328261812)) (node (lf 1826971) (lf 8781325800401094754324) (lf 1826971) (lf 1826971)) (lf 9150697582724241866934)) (node (node (lf 12953313437) (lf 136352864600136) (lf 12953313437) (lf 12953313437)) (node (lf 12953559225) (lf 1130534360702631992) (lf 12953559225) (lf 12953559225)) (node (lf 6778560549) (lf 7674728336952530599984) (lf 6778560549) (lf 6778560549)) (lf 3408153)) (node (node (lf 8707655931444491223180) (lf 7822284277342989189172) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 15772262603) (lf 78074452492296) (lf 15772262603) (lf 15772262603)) (lf 1941613) (lf 3457359)))) (node (node (node (node (lf 4630618117) (lf 3178857) (lf 4630618117) (lf 4630618117)) (node (lf 96218744414351) (lf 109963377180726) (lf 96218744414351) (lf 96218744414351)) (node (lf 130306155323589) (lf 91268592222216) (lf 130306155323589) (lf 130306155323589)) (lf 139104127590573)) (node (node (lf 918820095354028164) (lf 105563585773596) (lf 918820095354028164) (lf 918820095354028164)) (node (lf 1499191) (lf 1130493675550572552) (lf 1499191) (lf 1499191)) (node (lf 12544308434414017740820) (lf 107761535320076) (lf 12544308434414017740820) (lf 12544308434414017740820)) (lf 68727597867093)) (node (node (lf 118209782145171) (lf 131952938975276) (lf 118209782145171) (lf 118209782145171)) (node (lf 2056371) (lf 1130500273559961622) (lf 2056371) (lf 2056371)) (node (lf 16980386013) (lf 134150351650836) (lf 16980386013) (lf 16980386013)) (lf 136905708437688)) (node (node (lf 1026919682631049348) (lf 1966192) (lf 1026919682631049348) (lf 1026919682631049348)) (node (lf 1026937276696404100) (lf 1071965573368102982) (lf 1026937276696404100) (lf 1026937276696404100)) (node (lf 7986798663) (lf 8560226100085774745656) (lf 7986798663) (lf 7986798663)) (lf 3326245))) (node (node (node (lf 1006706695) (lf 3219847) (lf 1006706695) (lf 1006706695)) (node (lf 4362477615) (lf 9298167925027583557696) (lf 4362477615) (lf 4362477615)) (node (lf 5033746447) (lf 9002902895471056437256) (lf 5033746447) (lf 5033746447)) (lf 1080995317913796782)) (node (node (lf 95668115988614) (lf 95668115193886) (lf 95668115988614) (lf 95668115988614)) (node (lf 135801968418967) (lf 1130534357481406472) (lf 135801968418967) (lf 135801968418967)) (node (lf 12618104422856248672278) (lf 6124994650483552600078) (lf 12618104422856248672278) (lf 12618104422856248672278)) (lf 139104933028021)) (node (node (lf 153935386165256) (lf 116560312827956) (lf 153935386165256) (lf 153935386165256)) (node (lf 12953559221) (lf 1130512369261789222) (lf 12953559221) (lf 12953559221)) (node (lf 15101321431) (lf 8781478923887937257494) (lf 15101321431) (lf 15101321431)) (lf 1139548161054703804)) (node (node (lf 11611234443) (lf 105564659515436) (lf 11611234443) (lf 11611234443)) (node (lf 57729259987013) (lf 16846274670) (lf 57729259987013) (lf 57729259987013)) (node (lf 66528037642313) (lf 114362363281476) (lf 66528037642313) (lf 66528037642313)) (lf 3522869))) (node (node (node (lf 11208417415) (lf 105563585773596) (lf 11208417415) (lf 11208417415)) (node (lf 3691421747) (lf 123158993305676) (lf 3691421747) (lf 3691421747)) (node (lf 5436448841) (lf 6789041407241773760524) (lf 5436448841) (lf 5436448841)) (lf 62129722695729)) (node (node (lf 1225023082331209736) (lf 95668115193886) (lf 1225023082331209736) (lf 1225023082331209736)) (node (lf 4362543157) (lf 1062926485121359884) (lf 4362543157) (lf 4362543157)) (node (lf 778323) (lf 7674728318260832927758) (lf 778323) (lf 778323)) (lf 13798705064518622036022)) (node (node (lf 12684861589) (lf 112163071557696) (lf 12684861589) (lf 12684861589)) (node (lf 4228243487) (lf 1130531061630828592) (lf 4228243487) (lf 4228243487)) (node (lf 1925351) (lf 114360215797796) (lf 1925351) (lf 1925351)) (lf 3187075)) (node (node (lf 130303739125925) (lf 105564793733166) (lf 130303739125925) (lf 130303739125925)) (node (lf 128107132035269) (lf 6493884492663606050824) (lf 128107132035269) (lf 128107132035269)) (node (lf 1080992019110461640) (lf 135253218738246) (lf 1080992019110461640) (lf 1080992019110461640)) (lf 3162439))) (node (node (node (lf 13624270987) (lf 7084333436405832597532) (lf 13624270987) (lf 13624270987)) (node (lf 99517816152213) (lf 138553498501216) (lf 99517816152213) (lf 99517816152213)) (node (lf 1080987069898653896) (lf 7305649320498383061004) (lf 1080987069898653896) (lf 1080987069898653896)) (lf 132506789224625)) (node (node (lf 99516339626117) (lf 116558836432926) (lf 99516339626117) (lf 99516339626117)) (node (lf 516147) (lf 10403037198) (lf 516147) (lf 516147)) (node (lf 2056395) (lf 96766955749396) (lf 2056395) (lf 2056395)) (lf 8121147509)) (node (node (lf 12886196380) (lf 131955086458956) (lf 12886196380) (lf 12886196380)) (node (lf 1613893) (lf 936856485035114564) (lf 1613893) (lf 1613893)) (node (lf 15638241445) (lf 108863462883376) (lf 15638241445) (lf 15638241445)) (lf 3375389)) (node (node (lf 1433647) (lf 7822320306140008218676) (lf 1433647) (lf 1433647)) (node (lf 1679437) (lf 9002650693891923230728) (lf 1679437) (lf 1679437)) (lf 68726792233005) (lf 3539285))))) (node (node (node (node (node (lf 1138821) (lf 3440987) (lf 1138821) (lf 1138821)) (node (lf 91276186993368266130636814) (lf 8855392017465150701620) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 59928820162573) (lf 9002677715489687502856) (lf 59928820162573) (lf 59928820162573)) (lf 132507057873069)) (node (node (lf 5167620109) (lf 7379508363183486566428) (lf 5167620109) (lf 5167620109)) (node (lf 101716973625493) (lf 85221681618958) (lf 101716973625493) (lf 101716973625493)) (node (lf 16309199059) (lf 91268860657676) (lf 16309199059) (lf 16309199059)) (lf 1085498367650955440)) (node (node (lf 954848892909928580) (lf 9298275992726942973982) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 1564861) (lf 1130534357884059662) (lf 1564861) (lf 1564861)) (node (lf 6510321741) (lf 7674674278363839266836) (lf 6510321741) (lf 6510321741)) (lf 66528440295481)) (node (node (lf 1315106070263595045) (lf 131955623329876) (lf 1315106070263595045) (lf 1315106070263595045)) (node (lf 117111747322053) (lf 1130533261996294212) (lf 117111747322053) (lf 117111747322053)) (node (lf 16443547813) (lf 8707908134668730171440) (lf 16443547813) (lf 16443547813)) (lf 3522845))) (node (node (node (lf 10000343173) (lf 3244397) (lf 10000343173) (lf 10000343173)) (node (lf 131404458745999) (lf 117659958689846) (lf 131404458745999) (lf 131404458745999)) (node (lf 130306960629901) (lf 7305739390291907379208) (lf 130306960629901) (lf 130306960629901)) (lf 8855504637150434525356)) (node (node (lf 1171471) (lf 112160655638556) (lf 1171471) (lf 1171471)) (node (lf 101717107957927) (lf 1130511267736879112) (lf 101717107957927) (lf 101717107957927)) (node (lf 134705007206597) (lf 114358605185036) (lf 134705007206597) (lf 134705007206597)) (lf 112434676557187077582258228)) (node (node (lf 819742003734659206) (lf 105564793733166) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 1548349) (lf 1130533258909286422) (lf 1548349) (lf 1548349)) (node (lf 16980353229) (lf 7305658333195195957270) (lf 16980353229) (lf 16980353229)) (lf 1024123)) (node (node (lf 100617059360903) (lf 95669054717996) (lf 100617059360903) (lf 100617059360903)) (node (lf 127008023060679) (lf 13959913552) (lf 127008023060679) (lf 127008023060679)) (node (lf 15638257863) (lf 129754720993336) (lf 15638257863) (lf 15638257863)) (lf 3326247))) (node (node (node (lf 4764852231) (lf 3244417) (lf 4764852231) (lf 4764852231)) (node (lf 11216124835161333678124) (lf 9298276011418640646208) (lf 11216124835161333678124) (lf 11216124835161333678124)) (node (lf 12322920488879407054862) (lf 9002947931467330224136) (lf 12322920488879407054862) (lf 12322920488879407054862)) (lf 62129856946281)) (node (node (lf 3288457225) (lf 116558836432926) (lf 3288457225) (lf 3288457225)) (node (lf 7010591510958326464662) (lf 1130481581190922252) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 135804116164759) (lf 8781325797102559870990) (lf 135804116164759) (lf 135804116164759)) (lf 139104664461493)) (node (node (lf 1286299) (lf 1474612) (lf 1286299) (lf 1286299)) (node (lf 12685058205) (lf 1130533259983028262) (lf 12685058205) (lf 12685058205)) (node (lf 15101321425) (lf 8560226081394077073430) (lf 15101321425) (lf 15101321425)) (lf 8389599329)) (node (node (lf 1053937981860438154) (lf 8855392013067104190508) (lf 1053937981860438154) (lf 1053937981860438154)) (node (lf 57729796874309) (lf 1130537662458789992) (lf 57729796874309) (lf 57729796874309)) (node (lf 13282196226605860044872) (lf 129755526299716) (lf 13282196226605860044872) (lf 13282196226605860044872)) (lf 3375425))) (node (node (node (lf 73733) (lf 131951865233436) (lf 73733) (lf 73733)) (node (lf 16308953267) (lf 117661971955796) (lf 16308953267) (lf 16308953267)) (node (lf 6510223433) (lf 8707502790911056789516) (lf 6510223433) (lf 6510223433)) (lf 62129454063665)) (node (node (lf 14161207443) (lf 8855256897381701435422) (lf 14161207443) (lf 14161207443)) (node (lf 136901614297269) (lf 698140415144149006) (lf 136901614297269) (lf 136901614297269)) (node (lf 1810643) (lf 127552879132686) (lf 1810643) (lf 1810643)) (lf 136905775440055)) (node (node (lf 10551960965571011592206) (lf 136352327729216) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 12819292319) (lf 882806692436803640) (lf 12819292319) (lf 12819292319)) (node (lf 7315726437) (lf 107763280150566) (lf 7315726437) (lf 7315726437)) (lf 3547567)) (node (node (lf 103915728511117) (lf 131953073193006) (lf 103915728511117) (lf 103915728511117)) (node (lf 936859236700815496) (lf 8781280757807751200776) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 16040960235) (lf 135253889826896) (lf 16040960235) (lf 16040960235)) (lf 3375437)))) (node (node (node (node (lf 1204363) (lf 3408225) (lf 1204363) (lf 1204363)) (node (lf 131403519221931) (lf 9150666023434607001652) (lf 131403519221931) (lf 131403519221931)) (node (lf 100344237589254090412032012) (lf 7305586267904576503816) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (lf 139104396091621)) (node (node (lf 112710479093899) (lf 9297969746852769595420) (lf 112710479093899) (lf 112710479093899)) (node (lf 134702322458773) (lf 698134917183275016) (lf 134702322458773) (lf 134702322458773)) (node (lf 16309182611) (lf 96766418878476) (lf 16309182611) (lf 16309182611)) (lf 16443662547)) (node (node (lf 1237015) (lf 98967589650476) (lf 1237015) (lf 1237015)) (node (lf 2056381) (lf 792718756500865044) (lf 2056381) (lf 2056381)) (node (lf 8389369941) (lf 108861583835156) (lf 8389369941) (lf 8389369941)) (lf 8121032761)) (node (node (lf 99517413499013) (lf 138552827412566) (lf 99517413499013) (lf 99517413499013)) (node (lf 117111478853765) (lf 1130538759554515012) (lf 117111478853765) (lf 117111478853765)) (node (lf 7449944167) (lf 107764488110136) (lf 7449944167) (lf 7449944167)) (lf 3473695))) (node (node (node (lf 11074117765) (lf 3482023) (lf 11074117765) (lf 11074117765)) (node (lf 8781505959783715651726) (lf 9150503900445091135552) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 8707854109071898132620) (lf 9076626821371245559816) (lf 8707854109071898132620) (lf 8707854109071898132620)) (lf 1957999)) (node (node (lf 3154370575) (lf 9298113862040845713436) (lf 3154370575) (lf 3154370575)) (node (lf 105015777091735) (lf 1130517864806744072) (lf 105015777091735) (lf 105015777091735)) (node (lf 990909030104334484) (lf 134149814779916) (lf 990909030104334484) (lf 990909030104334484)) (lf 136905641320661)) (node (node (lf 963870386419851398) (lf 136351119769646) (lf 963870386419851398) (lf 963870386419851398)) (node (lf 8389140541) (lf 882795697320525860) (lf 8389140541) (lf 8389140541)) (node (lf 1826911) (lf 96767089967126) (lf 1826911) (lf 1826911)) (lf 2056435)) (node (node (lf 126456052433063) (lf 98967589650476) (lf 126456052433063) (lf 126456052433063)) (node (lf 126458200129735) (lf 1071971070926241872) (lf 126458200129735) (lf 126458200129735)) (node (lf 16040911015) (lf 8707908139066776682552) (lf 16040911015) (lf 16040911015)) (lf 3506477))) (node (node (node (lf 9597689991) (lf 6715326497336932417564) (lf 9597689991) (lf 9597689991)) (node (lf 132504104607917) (lf 123158724870216) (lf 132504104607917) (lf 132504104607917)) (node (lf 7583965261) (lf 130851011411976) (lf 7583965261) (lf 7583965261)) (lf 7584211049)) (node (node (lf 5435924489) (lf 7527046288075924013086) (lf 5435924489) (lf 5435924489)) (node (lf 9076653869361651826838) (lf 1130504670935449612) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 999917328870719638) (lf 7674638246268285353998) (lf 999917328870719638) (lf 999917328870719638)) (lf 9298276040563618513076)) (node (node (lf 1286173) (lf 117659958689846) (lf 1286173) (lf 1286173)) (node (lf 16980091037) (lf 1130511270421233712) (lf 16980091037) (lf 16980091037)) (node (lf 942181) (lf 134150485868566) (lf 942181) (lf 942181)) (lf 8389402689)) (node (node (lf 59926672416781) (lf 131952938975276) (lf 59926672416781) (lf 59926672416781)) (node (lf 12101532530700077006856) (lf 1130537662861443182) (lf 12101532530700077006856) (lf 12101532530700077006856)) (node (lf 136904835915977) (lf 8560226107782356140102) (lf 136904835915977) (lf 136904835915977)) (lf 3506497))) (node (node (node (lf 109960357789828) (lf 6420241642551826022428) (lf 109960357789828) (lf 109960357789828)) (node (lf 31339638464533) (lf 136353804124246) (lf 31339638464533) (lf 31339638464533)) (node (lf 132505178579145) (lf 7305577262904345001996) (lf 132505178579145) (lf 132505178579145)) (lf 132507192107185)) (node (node (lf 3557007381) (lf 105563719991326) (lf 3557007381) (lf 3557007381)) (node (lf 1116998273120780468) (lf 1130500273023090702) (lf 1116998273120780468) (lf 1116998273120780468)) (node (lf 1827027) (lf 6493929535256949604372) (lf 1827027) (lf 1827027)) (lf 1117028513516142806)) (node (node (lf 12819095703) (lf 116561655005256) (lf 12819095703) (lf 12819095703)) (node (lf 11806208975238779568176) (lf 1130531062167699512) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 7315693637) (lf 130853024677926) (lf 7315693637) (lf 7315693637)) (lf 3457297)) (node (node (lf 130303739076749) (lf 7527091336166825705524) (lf 130303739076749) (lf 130303739076749)) (node (lf 1044949476249731208) (lf 6789041405042750504968) (lf 1044949476249731208) (lf 1044949476249731208)) (node (lf 16040943787) (lf 135255500439656) (lf 16040943787) (lf 16040943787)) (lf 3539277)))) (node (node (node (node (lf 2483101701) (lf 3514795) (lf 2483101701) (lf 2483101701)) (node (lf 105015240155279) (lf 9150449851752004452406) (lf 105015240155279) (lf 105015240155279)) (node (lf 114912724082829) (lf 90169080578056) (lf 114912724082829) (lf 114912724082829)) (lf 139104396091565)) (node (node (lf 112711552835717) (lf 7822284264148849655836) (lf 112711552835717) (lf 112711552835717)) (node (lf 9002839869819446395028) (lf 698139315229851656) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 64327135043605) (lf 9076626823570268815372) (lf 64327135043605) (lf 64327135043605)) (lf 16309182643)) (node (node (lf 47832447049751) (lf 112161729380396) (lf 47832447049751) (lf 47832447049751)) (node (lf 2056383) (lf 10403086356) (lf 2056383) (lf 2056383)) (node (lf 8389369885) (lf 127553281785876) (lf 8389369885) (lf 8389369885)) (lf 136905641238713)) (node (node (lf 125356406571173) (lf 1835104) (lf 125356406571173) (lf 125356406571173)) (node (lf 1026937276964864197) (lf 16845946950) (lf 1026937276964864197) (lf 1026937276964864197)) (node (lf 7986864231) (lf 8781541992974418231352) (lf 7986864231) (lf 7986864231)) (lf 3227941))) (node (node (node (lf 13221798021) (lf 3277175) (lf 13221798021) (lf 13221798021)) (node (lf 35737416622125) (lf 117660629778496) (lf 35737416622125) (lf 35737416622125)) (node (lf 5436399631) (lf 9076680864566774104072) (lf 5436399631) (lf 5436399631)) (lf 132507192058031)) (node (node (lf 86871016292486) (lf 136349911810076) (lf 86871016292486) (lf 86871016292486)) (node (lf 135802102669463) (lf 1130531058946473992) (lf 135802102669463) (lf 135802102669463)) (node (lf 1098999269653250196) (lf 7674512145478718750734) (lf 1098999269653250196) (lf 1098999269653250196)) (lf 134706483601589)) (node (node (lf 3825377289) (lf 105565196386356) (lf 3825377289) (lf 3825377289)) (node (lf 4094009373) (lf 1130504672680280102) (lf 4094009373) (lf 4094009373)) (node (lf 778327) (lf 7674674279463350894614) (lf 778327) (lf 778327)) (lf 114852565098911132447113276)) (node (node (lf 1400875) (lf 7822284272944942678060) (lf 1400875) (lf 1400875)) (node (lf 126458200121478) (lf 16846225512) (lf 126458200121478) (lf 126458200121478)) (node (lf 9076870068535266164902) (lf 7674737355146901635140) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 3244337))) (node (node (node (lf 10134610055) (lf 95667980976156) (lf 10134610055) (lf 10134610055)) (node (lf 131954281685166) (lf 9298113888429124780108) (lf 131954281685166) (lf 131954281685166)) (node (lf 794705) (lf 5460875833932270125068) (lf 794705) (lf 794705)) (lf 7584210993)) (node (node (lf 1225023080049508360) (lf 7084333437505344225310) (lf 1225023080049508360) (lf 1225023080049508360)) (node (lf 3825655861) (lf 10403020812) (lf 3825655861) (lf 3825655861)) (node (lf 9076798001593970114710) (lf 101164599672846) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 9298276040562678857908)) (node (node (lf 10478164998020038606860) (lf 138550679928886) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 4362592287) (lf 1130517867491098672) (lf 4362592287) (lf 4362592287)) (node (lf 1892581) (lf 101166076067876) (lf 1892581) (lf 1892581)) (lf 7584096321)) (node (node (lf 97318390292621) (lf 7527091332868290822190) (lf 97318390292621) (lf 97318390292621)) (node (lf 128107132035271) (lf 5460866824533992112136) (lf 128107132035271) (lf 128107132035271)) (node (lf 136905372803273) (lf 129755660517446) (lf 136905372803273) (lf 136905372803273)) (lf 3195205))) (node (node (node (lf 11476770955) (lf 7527046286976412385308) (lf 11476770955) (lf 11476770955)) (node (lf 101716973740197) (lf 131956428636256) (lf 101716973740197) (lf 101716973740197)) (node (lf 131955422757064) (lf 82472767504396) (lf 131955422757064) (lf 131955422757064)) (lf 132507057856721)) (node (node (lf 99516339626131) (lf 8855355976573503766558) (lf 99516339626131) (lf 99516339626131)) (node (lf 516157) (lf 1130512367651176462) (lf 516157) (lf 516157)) (node (lf 1728715) (lf 6789194534027151147028) (lf 1728715) (lf 1728715)) (lf 1117028512710705334)) (node (node (lf 15100797085) (lf 138551887888456) (lf 15100797085) (lf 15100797085)) (node (lf 12953559217) (lf 1130538758749208632) (lf 12953559217) (lf 12953559217)) (node (lf 15906709733) (lf 107763951239216) (lf 15906709733) (lf 15906709733)) (lf 3424537)) (node (node (lf 8707709976289488486540) (lf 8855301945472603127860) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 13758980235) (lf 8559928836122088685576) (lf 13758980235) (lf 13758980235)) (lf 68727060930637) (lf 3375445)))) (node (node (node (node (lf 2483200005) (lf 3211625) (lf 2483200005) (lf 2483200005)) (node (lf 131403384971431) (lf 7896125297933001785398) (lf 131403384971431) (lf 131403384971431)) (node (lf 114912724033677) (lf 6789194527430081380360) (lf 114912724033677) (lf 114912724033677)) (lf 130307497500845)) (node (node (lf 918828891447050372) (lf 7822320292945868685340) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 31339772698647) (lf 1130494775062216712) (lf 31339772698647) (lf 31339772698647)) (node (lf 12544308438262509764628) (lf 8707745985290935238668) (lf 12544308438262509764628) (lf 12544308438262509764628)) (lf 68727597867061)) (node (node (lf 100615985488007) (lf 136350985551916) (lf 100615985488007) (lf 100615985488007)) (node (lf 1400987) (lf 828747553654112278) (lf 1400987) (lf 1400987)) (node (lf 15101304989) (lf 6789140491931134230550) (lf 15101304989) (lf 15101304989)) (lf 1121531563521933496)) (node (node (lf 1368103) (lf 138555109113976) (lf 1368103) (lf 1368103)) (node (lf 1026937276964839556) (lf 1130534361642156102) (lf 1026937276964839556) (lf 1026937276964839556)) (node (lf 7986798631) (lf 8707800052675719594040) (lf 7986798631) (lf 7986798631)) (lf 3162407))) (node (node (node (lf 1543577607) (lf 3416479) (lf 1543577607) (lf 1543577607)) (node (lf 7583703087) (lf 123158187999296) (lf 7583703087) (lf 7583703087)) (node (lf 7449862215) (lf 9076689871766028861448) (lf 7449862215) (lf 7449862215)) (lf 131957436268718)) (node (node (lf 783713206178758790) (lf 98966650126366) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 105015642742935) (lf 1098963530357309448) (lf 105015642742935) (lf 105015642742935)) (node (lf 12618104419007622332438) (lf 6493929531958414721038) (lf 12618104419007622332438) (lf 12618104419007622332438)) (lf 136905641205973)) (node (node (lf 153935386148872) (lf 123157382692916) (lf 153935386148872) (lf 153935386148872)) (node (lf 12953559213) (lf 936839992360697894) (lf 12953559213) (lf 12953559213)) (node (lf 15101321375) (lf 9076626829067826954262) (lf 15101321375) (lf 15101321375)) (lf 1139548161054572732)) (node (node (lf 15772000427) (lf 7527172396562072010796) (lf 15772000427) (lf 15772000427)) (node (lf 40136939708425) (lf 16846323828) (lf 40136939708425) (lf 40136939708425)) (node (lf 108807751488355205487820872) (lf 8560226106682844512324) (lf 108807751488355205487820872) (lf 108807751488355205487820872)) (lf 3424567))) (node (node (node (lf 13355901063) (lf 109961632350236) (lf 13355901063) (lf 13355901063)) (node (lf 12282405043) (lf 9150666036628746534988) (lf 12282405043) (lf 12282405043)) (node (lf 62128917192781) (lf 7305550241306580729868) (lf 62128917192781) (lf 62128917192781)) (lf 7584194641)) (node (node (lf 10134659219) (lf 6715425577628246376478) (lf 10134659219) (lf 10134659219)) (node (lf 66524816023605) (lf 1130534357749841932) (lf 66524816023605) (lf 66524816023605)) (node (lf 778315) (lf 107761669537806) (lf 778315) (lf 778315)) (lf 13798705064517816729654)) (node (node (lf 12684861581) (lf 116561118134336) (lf 12684861581) (lf 12684861581)) (node (lf 12953575607) (lf 1130533260654116912) (lf 12953575607) (lf 12953575607)) (node (lf 1990887) (lf 127554355527716) (lf 1990887) (lf 1990887)) (lf 3350935)) (node (node (lf 130303739125901) (lf 109962840309806) (lf 130303739125901) (lf 130303739125901)) (node (lf 114912455598217) (lf 6789032397843495747592) (lf 114912455598217) (lf 114912455598217)) (node (lf 1117020816129425608) (lf 127557308317776) (lf 1117020816129425608) (lf 1117020816129425608)) (lf 3211591))) (node (node (node (lf 13624500363) (lf 9297942725255005323292) (lf 13624500363) (lf 13624500363)) (node (lf 134702322573477) (lf 9298276037806919712880) (lf 134702322573477) (lf 134702322573477)) (node (lf 1728595) (lf 90169349013516) (lf 1728595) (lf 1728595)) (lf 1085498367919587536)) (node (node (lf 117108525670533) (lf 8855401012569777553438) (lf 117108525670533) (lf 117108525670533)) (node (lf 516139) (lf 16845488142) (lf 516139) (lf 516139)) (node (lf 1663131) (lf 8560081965106489327636) (lf 1663131) (lf 1663131)) (lf 66528440393833)) (node (node (lf 15033680028) (lf 138552156323916) (lf 15033680028) (lf 15033680028)) (node (lf 46734412161093) (lf 1130517868833275972) (lf 46734412161093) (lf 46734412161093)) (node (lf 16443613413) (lf 114361021104176) (lf 16443613413) (lf 16443613413)) (lf 3391773)) (node (node (lf 26941189316623) (lf 7822338320538517733428) (lf 26941189316623) (lf 26941189316623)) (node (lf 59928551710789) (lf 6493920521460625080328) (lf 59928551710789) (lf 59928551710789)) (lf 110016382146554406048989228) (lf 3359063))))) (node (node (node (node (node (lf 1204357) (lf 3473755) (lf 1204357) (lf 1204357)) (node (lf 91277957943850287122169870) (lf 9298113875234985246772) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 59929625468997) (lf 6124994647185017716744) (lf 59929625468997) (lf 59929625468997)) (lf 139104127639757)) (node (node (lf 5167751181) (lf 7527082315773431414812) (lf 5167751181) (lf 5167751181)) (node (lf 134702591025317) (lf 137999849668635) (lf 134702591025317) (lf 134702591025317)) (node (lf 14295916691) (lf 8707610877302113878028) (lf 14295916691) (lf 14295916691)) (lf 1085497268139327664)) (node (node (lf 954862087519248530) (lf 136350046027806) (lf 954862087519248530) (lf 954862087519248530)) (node (lf 1548467) (lf 1130537656418992142) (lf 1548467) (lf 1548467)) (node (lf 8389402717) (lf 101165002326036) (lf 8389402717) (lf 8389402717)) (lf 8121131113)) (node (node (lf 1315106069726666756) (lf 136353669906516) (lf 1315106069726666756) (lf 1315106069726666756)) (node (lf 125907840344261) (lf 1071964473856475204) (lf 125907840344261) (lf 125907840344261)) (node (lf 15369543845) (lf 8781695110963702595632) (lf 15369543845) (lf 15369543845)) (lf 3359007))) (node (node (node (lf 11074084997) (lf 3162479) (lf 11074084997) (lf 11074084997)) (node (lf 7010555477762724118670) (lf 131953610063926) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 8707854109071898132676) (lf 7674674271766769500168) (lf 8707854109071898132676) (lf 8707854109071898132676)) (lf 9298240007368015970476)) (node (node (lf 3154370575) (lf 7896161312436369653788) (lf 3154370575) (lf 3154370575)) (node (lf 101717107957911) (lf 891797947497889800) (lf 101717107957911) (lf 101717107957911)) (node (lf 121510330671253) (lf 9002947933666353479692) (lf 121510330671253) (lf 121510330671253)) (lf 112434528969722038816768052)) (node (node (lf 963857191810515078) (lf 109962840309806) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 4362575925) (lf 1071941933532561430) (lf 4362575925) (lf 4362575925)) (node (lf 14832738461) (lf 8781397859094644441110) (lf 14832738461) (lf 14832738461)) (lf 1007731)) (node (node (lf 127005875364007) (lf 7084360466799689891884) (lf 127005875364007) (lf 127005875364007)) (node (lf 118210990497927) (lf 13959651408) (lf 118210990497927) (lf 118210990497927)) (node (lf 15638257831) (lf 130854232637496) (lf 15638257831) (lf 15638257831)) (lf 3391789))) (node (node (node (lf 2617434119) (lf 3277185) (lf 2617434119) (lf 2617434119)) (node (lf 106114751783085) (lf 136352327729216) (lf 106114751783085) (lf 106114751783085)) (node (lf 12322920488879407022094) (lf 9076734907762302648328) (lf 12322920488879407022094) (lf 12322920488879407022094)) (lf 7584211053)) (node (node (lf 5435940873) (lf 131951999451166) (lf 5435940873) (lf 5435940873)) (node (lf 9076653869361651925158) (lf 698140415009931276) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 135804653068487) (lf 90169483231246) (lf 135804653068487) (lf 135804653068487)) (lf 139104664330421)) (node (node (lf 1302683) (lf 105565330604086) (lf 1302683) (lf 1302683)) (node (lf 16980091061) (lf 1130534359494672422) (lf 16980091061) (lf 16980091061)) (node (lf 15101305041) (lf 127553416003606) (lf 15101305041) (lf 15101305041)) (lf 8389599297)) (node (node (lf 1417261) (lf 116559775957036) (lf 1417261) (lf 1417261)) (node (lf 44535120437257) (lf 1130538761970434152) (lf 44535120437257) (lf 44535120437257)) (node (lf 13282196226605860028488) (lf 130855037943876) (lf 13282196226605860028488) (lf 13282196226605860028488)) (lf 3408193))) (node (node (node (lf 598025) (lf 136349911810076) (lf 598025) (lf 598025)) (node (lf 16308920467) (lf 131955623329876) (lf 16308920467) (lf 16308920467)) (node (lf 7583965257) (lf 5534689831825006821388) (lf 7583965257) (lf 7583965257)) (lf 7583965233)) (node (node (lf 14161436819) (lf 100066161770526) (lf 14161436819) (lf 14161436819)) (node (lf 136902151184567) (lf 738675560569667598) (lf 136902151184567) (lf 136902151184567)) (node (lf 1810635) (lf 130851414065166) (lf 1810635) (lf 1810635)) (lf 136905775308983)) (node (node (lf 10551960982613777399830) (lf 138551351017536) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 12819226783) (lf 1130511270958104632) (lf 12819226783) (lf 12819226783)) (node (lf 7852597349) (lf 108862791794726) (lf 7852597349) (lf 7852597349)) (lf 3375377)) (node (node (lf 130304812916909) (lf 136351119769646) (lf 130304812916909) (lf 130304812916909)) (node (lf 8560226109437932765320) (lf 5534662808028219293704) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 15906726091) (lf 129757942218856) (lf 15906726091) (lf 15906726091)) (lf 3391821)))) (node (node (node (node (lf 80273610948740) (lf 3440993) (lf 80273610948740) (lf 80273610948740)) (node (lf 105015240155303) (lf 131953475846196) (lf 105015240155303) (lf 105015240155303)) (node (lf 100344827939109294114947084) (lf 7674521149379438624776) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (lf 132507057823949)) (node (node (lf 112711552835723) (lf 98966515908636) (lf 112711552835723) (lf 112711552835723)) (node (lf 6936804533563976614036) (lf 1130480481410842632) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 1089988771796639890) (lf 8560081960708442816524) (lf 1089988771796639890) (lf 1089988771796639890)) (lf 16443662515)) (node (node (lf 3691241495) (lf 100067101294636) (lf 3691241495) (lf 3691241495)) (node (lf 1564851) (lf 882790749048438804) (lf 1564851) (lf 1564851)) (node (lf 6241820701) (lf 114359142055956) (lf 6241820701) (lf 6241820701)) (lf 136905775554793)) (node (node (lf 125906229502117) (lf 1753174) (lf 125906229502117) (lf 125906229502117)) (node (lf 125907571875973) (lf 936857584546742342) (lf 125907571875973) (lf 125907571875973)) (node (lf 7986815079) (lf 8560172056890246201400) (lf 7986815079) (lf 7986815079)) (lf 3490079))) (node (node (node (lf 13221601413) (lf 3277173) (lf 13221601413) (lf 13221601413)) (node (lf 8781505959783715618958) (lf 112163071557696) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 8707854107422429315212) (lf 7674728314962298044424) (lf 8707854107422429315212) (lf 8707854107422429315212)) (lf 7584210991)) (node (node (lf 96217938911371) (lf 116558702215196) (lf 96217938911371) (lf 96217938911371)) (node (lf 135802505339063) (lf 10402988040) (lf 135802505339063) (lf 135802505339063)) (node (lf 1098999269653364884) (lf 135249326424076) (lf 1098999269653364884) (lf 1098999269653364884)) (lf 136905641320629)) (node (node (lf 1543675913) (lf 138550143057966) (lf 1543675913) (lf 1543675913)) (node (lf 4094074925) (lf 891802896575283236) (lf 4094074925) (lf 4094074925)) (node (lf 6510338135) (lf 8560081966206000955414) (lf 6510338135) (lf 6510338135)) (lf 2056427)) (node (node (lf 126455515504774) (lf 7527091331768779194412) (lf 126455515504774) (lf 126455515504774)) (node (lf 117661167575174) (lf 1130534362313244752) (lf 117661167575174) (lf 117661167575174)) (node (lf 16577781959) (lf 8781695115361749106744) (lf 16577781959) (lf 16577781959)) (lf 3522861))) (node (node (node (lf 10134560903) (lf 7526983236581629083676) (lf 10134560903) (lf 10134560903)) (node (lf 105564995961004) (lf 9298239987019668127816) (lf 105564995961004) (lf 105564995961004)) (node (lf 663629) (lf 134149546344456) (lf 663629) (lf 663629)) (lf 62129856913489)) (node (node (lf 5436219405) (lf 8855211861385427648542) (lf 5436219405) (lf 5436219405)) (node (lf 9076653868811560468630) (lf 1130511268005314572) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1108007568553951382) (lf 96766553096206) (lf 1108007568553951382) (lf 1108007568553951382)) (lf 9298276040563618382004)) (node (node (lf 10478020865789331144716) (lf 123157516910646) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 1564735) (lf 891809493645049904) (lf 1564735) (lf 1564735)) (node (lf 942183) (lf 135249997512726) (lf 942183) (lf 942183)) (lf 8121098337)) (node (node (lf 59926403915789) (lf 136350985551916) (lf 59926403915789) (lf 59926403915789)) (node (lf 114912455614661) (lf 1130538762373087342) (lf 114912455614661) (lf 114912455614661)) (node (lf 136905372803301) (lf 9002947965552190685254) (lf 136905372803301) (lf 136905372803301)) (lf 3522881))) (node (node (node (lf 13422895238) (lf 6715389547731715719196) (lf 13422895238) (lf 13422895238)) (node (lf 64325255864357) (lf 138552827412566) (lf 64325255864357) (lf 64325255864357)) (node (lf 132506252353741) (lf 7674512144379207122956) (lf 132506252353741) (lf 132506252353741)) (lf 132507192074449)) (node (node (lf 5704491029) (lf 7896107270340352737310) (lf 5704491029) (lf 5704491029)) (node (lf 136351858475188) (lf 882790748645785614) (lf 136351858475188) (lf 136351858475188)) (node (lf 1827019) (lf 7674521155976508391444) (lf 1827019) (lf 1827019)) (lf 1117028513516142774)) (node (node (lf 105014031999119) (lf 123158724870216) (lf 105014031999119) (lf 105014031999119)) (node (lf 12953575609) (lf 1130533261190987832) (lf 12953575609) (lf 12953575609)) (node (lf 7852564549) (lf 7674674293757002055728) (lf 7852564549) (lf 7852564549)) (lf 3490065)) (node (node (lf 6936768500368374268044) (lf 7822239241346715402292) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 1663051) (lf 7231763262812585050120) (lf 1663051) (lf 1663051)) (node (lf 15772246187) (lf 135256305746036) (lf 15772246187) (lf 15772246187)) (lf 3359055)))) (node (node (node (node (lf 4630585349) (lf 3539297) (lf 4630585349) (lf 4630585349)) (node (lf 131404458762415) (lf 105565330604086) (lf 131404458762415) (lf 131404458762415)) (node (lf 130305886871693) (lf 7305658325498614562824) (lf 130305886871693) (lf 130305886871693)) (lf 132507057627309)) (node (node (lf 112711552966797) (lf 8855301932278463594524) (lf 112711552966797) (lf 112711552966797)) (node (lf 9002857884217955877012) (lf 1130484879457419272) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 12544200348022960848916) (lf 7305793435686459179020) (lf 12544200348022960848916) (lf 12544200348022960848916)) (lf 9224480056519836713138)) (node (node (lf 100615985488019) (lf 116559775957036) (lf 100615985488019) (lf 100615985488019)) (node (lf 1466539) (lf 16845537300) (lf 1466539) (lf 1466539)) (node (lf 15101305045) (lf 129752305074196) (lf 15101305045) (lf 15101305045)) (lf 136905708437736)) (node (node (lf 125355869642884) (lf 136355548954736) (lf 125355869642884) (lf 125355869642884)) (node (lf 954875284611965060) (lf 1130531063107223622) (lf 954875284611965060) (lf 954875284611965060)) (node (lf 7449927751) (lf 9076689898154307928120) (lf 7449927751) (lf 7449927751)) (lf 3260709))) (node (node (node (lf 7231862348606289805445) (lf 3449251) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 3288719405) (lf 8855446067257749012544) (lf 3288719405) (lf 3288719405)) (node (lf 7449747471) (lf 7674737322161552801800) (lf 7449747471) (lf 7449747471)) (lf 131957436268774)) (node (node (lf 95667109314694) (lf 138548935098396) (lf 95667109314694) (lf 95667109314694)) (node (lf 100617327796375) (lf 1130533257969762312) (lf 100617327796375) (lf 100617327796375)) (node (lf 1761367) (lf 81373390077966) (lf 1761367) (lf 1761367)) (lf 139104933028069)) (node (node (lf 153933104447496) (lf 109963242962996) (lf 153933104447496) (lf 153933104447496)) (node (lf 8389107757) (lf 1130511269750145062) (lf 8389107757) (lf 8389107757)) (node (lf 6376054815) (lf 101165136543766) (lf 6376054815) (lf 6376054815)) (lf 139104664527037)) (node (node (lf 3154485291) (lf 8855301941074556616748) (lf 3154485291) (lf 3154485291)) (node (lf 1646665) (lf 15838961772) (lf 1646665) (lf 1646665)) (node (lf 1908841) (lf 108864805060676) (lf 1908841) (lf 1908841)) (lf 3391797))) (node (node (node (lf 11208351879) (lf 98966515908636) (lf 11208351879) (lf 11208351879)) (node (lf 131954281685164) (lf 116561923440716) (lf 131954281685164) (lf 131954281685164)) (node (lf 925777) (lf 5534662810227242549260) (lf 925777) (lf 925777)) (lf 7584194665)) (node (node (lf 1225023082331226124) (lf 8855220868584682405918) (lf 1225023082331226124) (lf 1225023082331226124)) (node (lf 4362543159) (lf 16845471756) (lf 4362543159) (lf 4362543159)) (node (lf 761939) (lf 8781478919489890746382) (lf 761939) (lf 761939)) (lf 2023543)) (node (node (lf 85837127663780156267462668) (lf 1490998) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 4228309039) (lf 11812429872) (lf 4228309039) (lf 4228309039)) (node (lf 1925349) (lf 108862657576996) (lf 1925349) (lf 1925349)) (lf 1729450434685042752)) (node (node (lf 130304007577771) (lf 100067235512366) (lf 130304007577771) (lf 130304007577771)) (node (lf 114912455614601) (lf 6051162634893771505672) (lf 114912455614601) (lf 114912455614601)) (node (lf 9150666052579048063176) (lf 130855172161606) (lf 9150666052579048063176) (lf 9150666052579048063176)) (lf 3293509))) (node (node (node (lf 13624254603) (lf 8855211860285916020764) (lf 13624254603) (lf 13624254603)) (node (lf 101716973740181) (lf 9298276029010826690656) (lf 101716973740181) (lf 101716973740181)) (node (lf 131956429430988) (lf 8781325796003048243212) (lf 131956429430988) (lf 131956429430988)) (lf 132507057856689)) (node (node (lf 117108525670547) (lf 9298077834343338311710) (lf 117108525670547) (lf 117108525670547)) (node (lf 499755) (lf 936833944174329870) (lf 499755) (lf 499755)) (node (lf 2056403) (lf 7231916391796985692180) (lf 2056403) (lf 2056403)) (lf 1112522164304265398)) (node (node (lf 15101075615) (lf 1638472) (lf 15101075615) (lf 15101075615)) (node (lf 12953526449) (lf 891820488761327684) (lf 12953526449) (lf 12953526449)) (node (lf 16443580645) (lf 9002893910262034235440) (lf 16443580645) (lf 16443580645)) (lf 3473689)) (node (node (lf 8707709974640019669132) (lf 9150449850652492824628) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 15772246155) (lf 8707502788712033533960) (lf 15772246155) (lf 15772246155)) (lf 68727060930605) (lf 3391829)))) (node (node (node (node (lf 4630683653) (lf 3228009) (lf 4630683653) (lf 4630683653)) (node (lf 131403384971407) (lf 112162400469046) (lf 131403384971407) (lf 131403384971407)) (node (lf 130306155323533) (lf 7674638242969750470664) (lf 130306155323533) (lf 130306155323533)) (lf 139104127393965)) (node (node (lf 918828892453707914) (lf 7822338307344378200092) (lf 918828892453707914) (lf 918828892453707914)) (node (lf 65424767508519) (lf 1130500272620437512) (lf 65424767508519) (lf 65424767508519)) (node (lf 134704470319301) (lf 108861046964236) (lf 134704470319301) (lf 134704470319301)) (lf 66528305913909)) (node (node (lf 118208171532423) (lf 138550008840236) (lf 118208171532423) (lf 118208171532423)) (node (lf 2056363) (lf 882790749182656534) (lf 2056363) (lf 2056363)) (node (lf 14832804045) (lf 90170020102166) (lf 14832804045) (lf 14832804045)) (lf 136905708339384)) (node (node (lf 1324114368627269638) (lf 2031736) (lf 1324114368627269638) (lf 1324114368627269638)) (node (lf 1630279) (lf 1130537660177088582) (lf 1630279) (lf 1630279)) (node (lf 6912794663) (lf 8781587028970692018232) (lf 6912794663) (lf 6912794663)) (lf 3211559))) (node (node (node (lf 2617319431) (lf 3441021) (lf 2617319431) (lf 2617319431)) (node (lf 4362477613) (lf 9150666030031676768320) (lf 4362477613) (lf 4362477613)) (node (lf 6375923727) (lf 114358336749576) (lf 6375923727) (lf 6375923727)) (lf 131957436235950)) (node (node (lf 1006739465) (lf 100066161770526) (lf 1006739465) (lf 1006739465)) (node (lf 135802505322663) (lf 1130537656016338952) (lf 135802505322663) (lf 135802505322663)) (node (lf 12618104422856248573974) (lf 6789077437138304417806) (lf 12618104422856248573974) (lf 12618104422856248573974)) (lf 136905641205941)) (node (node (lf 1269787) (lf 131953475846196) (lf 1269787) (lf 1269787)) (node (lf 12953559197) (lf 1130517866820010022) (lf 12953559197) (lf 12953559197)) (node (lf 14967038111) (lf 107762206408726) (lf 14967038111) (lf 14967038111)) (lf 1139548160517701820)) (node (node (lf 11745452171) (lf 7822338316140471222316) (lf 11745452171) (lf 11745452171)) (node (lf 57729796874311) (lf 16846340214) (lf 57729796874311) (lf 57729796874311)) (node (lf 13282196226605860044900) (lf 9002947964452679057476) (lf 13282196226605860044900) (lf 13282196226605860044900)) (lf 3391803))) (node (node (node (lf 13356032135) (lf 112160655638556) (lf 13356032135) (lf 13356032135)) (node (lf 12148170899) (lf 131955086458956) (lf 12148170899) (lf 12148170899)) (node (lf 6510223437) (lf 7674485122781442850828) (lf 6510223437) (lf 6510223437)) (lf 7584194609)) (node (node (lf 12013707411) (lf 98966650126366) (lf 12013707411) (lf 12013707411)) (node (lf 8120639541) (lf 1130537656284774412) (lf 8120639541) (lf 8120639541)) (node (lf 680011) (lf 108861181181966) (lf 680011) (lf 680011)) (lf 136905775538391)) (node (node (lf 8117414155484147122316) (lf 117660629778496) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 12953575599) (lf 1071953478740197424) (lf 12953575599) (lf 12953575599)) (node (lf 1990891) (lf 129753378816036) (lf 1990891) (lf 1990891)) (lf 3449251)) (node (node (lf 103915728511141) (lf 112161863598126) (lf 103915728511141) (lf 103915728511141)) (node (lf 128106595131529) (lf 7674476113383164837896) (lf 128106595131529) (lf 128106595131529)) (node (lf 1117024664621465800) (lf 129756331606096) (lf 1117024664621465800) (lf 1117024664621465800)) (lf 3293511))) (node (node (node (lf 7453250302387237781643) (lf 95667980976156) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 103916265447589) (lf 136355548954736) (lf 103916265447589) (lf 103916265447589)) (node (lf 5839167571) (lf 8707601870102859120652) (lf 5839167571) (lf 5839167571)) (lf 1085498367919587504)) (node (node (lf 117110136348821) (lf 117658348077086) (lf 117110136348821) (lf 117110136348821)) (node (lf 417835) (lf 1044920335231418382) (lf 417835) (lf 417835)) (node (lf 9224371956932425629850) (lf 9002803822876323872788) (lf 9224371956932425629850) (lf 9224371956932425629850)) (lf 66528440393785)) (node (node (lf 123158188507292) (lf 1671244) (lf 123158188507292) (lf 123158188507292)) (node (lf 46734412128261) (lf 13154607172) (lf 46734412128261) (lf 46734412128261)) (node (lf 15906676933) (lf 127555160834096) (lf 15906676933) (lf 15906676933)) (lf 3440925)) (node (node (lf 61026184060967) (lf 112162266251316) (lf 61026184060967) (lf 61026184060967)) (node (lf 42336231399437) (lf 6789068426640514777096) (lf 42336231399437) (lf 42336231399437)) (lf 110016824868412175078228012) (lf 3424599))))) (node (node (node (node (node (lf 1138823) (lf 3318163) (lf 1138823) (lf 1138823)) (node (lf 97318524510375) (lf 116560312827956) (lf 97318524510375) (lf 97318524510375)) (node (lf 59928551661581) (lf 6493929528659879837704) (lf 59928551661581) (lf 59928551661581)) (lf 139104127639725)) (node (node (lf 42334217805837) (lf 7896017197248293535772) (lf 42334217805837) (lf 42334217805837)) (node (lf 134702591025301) (lf 96767426125872) (lf 134702591025301) (lf 134702591025301)) (node (lf 16309215443) (lf 6789194529629104635916) (lf 16309215443) (lf 16309215443)) (lf 7986913395)) (node (node (lf 954862087049461892) (lf 138549069316126) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 1548459) (lf 747682760227078164) (lf 1548459) (lf 1548459)) (node (lf 6510321693) (lf 8560117993903508357140) (lf 6510321693) (lf 6510321693)) (lf 8121131065)) (node (node (lf 1315106070263537668) (lf 138552693194836) (lf 1315106070263537668) (lf 1315106070263537668)) (node (lf 112713432342661) (lf 1130534361507938372) (lf 112713432342661) (lf 112713432342661)) (node (lf 9003074085041038983332) (lf 8781713125362212110384) (lf 9003074085041038983332) (lf 9003074085041038983332)) (lf 3408159))) (node (node (node (lf 13221568645) (lf 3260783) (lf 13221568645) (lf 13221568645)) (node (lf 8781505959783715651750) (lf 138550679928886) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 8117504253868195217548) (lf 101164197019656) (lf 8117504253868195217548) (lf 8117504253868195217548)) (lf 9298226494919463764140)) (node (node (lf 253967) (lf 8265096193911231774748) (lf 253967) (lf 253967)) (node (lf 135802102669491) (lf 1130512367248523272) (lf 135802102669491) (lf 135802102669491)) (node (lf 134704470204565) (lf 127552744914956) (lf 134704470204565) (lf 134704470204565)) (lf 112434676557187076642734132)) (node (node (lf 963870386419851410) (lf 123156980039726) (lf 963870386419851410) (lf 963870386419851410)) (node (lf 4362575917) (lf 1098963531296833558) (lf 4362575917) (lf 4362575917)) (node (lf 16980353181) (lf 6789194535126662774806) (lf 16980353181) (lf 16980353181)) (lf 1007723)) (node (node (lf 127005338427527) (lf 8264952087519248678956) (lf 127005338427527) (lf 127005338427527)) (node (lf 127007083520135) (lf 16846028880) (lf 127007083520135) (lf 127007083520135)) (node (lf 16577847527) (lf 134152767569976) (lf 16577847527) (lf 16577847527)) (lf 3440941))) (node (node (node (lf 4764917767) (lf 86871887822876) (lf 4764917767) (lf 4764917767)) (node (lf 132503030849709) (lf 138551351017536) (lf 132503030849709) (lf 132503030849709)) (node (lf 1712209) (lf 127552476479496) (lf 1712209) (lf 1712209)) (lf 62129856946257)) (node (node (lf 5436219407) (lf 138549069316126) (lf 5436219407) (lf 5436219407)) (node (lf 9076653869361651925142) (lf 1130494775330652172) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 135804116066455) (lf 7674593210272011567118) (lf 135804116066455) (lf 135804116066455)) (lf 134705544077493)) (node (node (lf 1269907) (lf 112162400469046) (lf 1269907) (lf 1269907)) (node (lf 12684992669) (lf 1130537658029604902) (lf 12684992669) (lf 12684992669)) (node (lf 123709958095056) (lf 129752439291926) (lf 123709958095056) (lf 123709958095056)) (lf 8389533793)) (node (node (lf 26941055082509) (lf 117659287601196) (lf 26941055082509) (lf 26941055082509)) (node (lf 57729259970569) (lf 1130534364192292972) (lf 57729259970569) (lf 57729259970569)) (node (lf 136905372803303) (lf 135253084520516) (lf 136905372803303) (lf 136905372803303)) (lf 3440961))) (node (node (node (lf 9195012228) (lf 138548935098396) (lf 9195012228) (lf 9195012228)) (node (lf 1089971177462849682) (lf 138552693194836) (lf 1089971177462849682) (lf 1089971177462849682)) (node (lf 7584096337) (lf 6493920523659648335884) (lf 7584096337) (lf 7584096337)) (lf 132507192107241)) (node (node (lf 7748434236364146507923) (lf 8855301933377975222302) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 136902151184565) (lf 747682759824424974) (lf 136902151184565) (lf 136902151184565)) (node (lf 2056413) (lf 134149948997646) (lf 2056413) (lf 2056413)) (lf 135805995245751)) (node (node (lf 10551960982613777399822) (lf 1572928) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 1581121) (lf 16845832248) (lf 1581121) (lf 1581121)) (node (lf 7047258181) (lf 8781541983078813581350) (lf 7047258181) (lf 7047258181)) (lf 3408145)) (node (node (lf 130304007577741) (lf 138550143057966) (lf 130304007577741) (lf 130304007577741)) (node (lf 1044945627757707400) (lf 6124958618387998687240) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 15906726059) (lf 130857453863016) (lf 15906726059) (lf 15906726059)) (lf 3457357)))) (node (node (node (node (lf 1089541) (lf 3473761) (lf 1089541) (lf 1089541)) (node (lf 97318524477583) (lf 136351522422836) (lf 97318524477583) (lf 97318524477583)) (node (lf 114912724082885) (lf 82472499068936) (lf 114912724082885) (lf 114912724082885)) (lf 132507057823917)) (node (node (lf 95118293049477) (lf 7527091322972686172188) (lf 95118293049477) (lf 95118293049477)) (node (lf 9002857885867424759972) (lf 698136016694919176) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 1744981) (lf 7674674273965792755724) (lf 1744981) (lf 1744981)) (lf 16577880275)) (node (node (lf 5838725143) (lf 105564659515436) (lf 5838725143) (lf 5838725143)) (node (lf 1564843) (lf 891797948303196180) (lf 1564843) (lf 1564843)) (node (lf 8389369933) (lf 8560226080294565445652) (lf 8389369933) (lf 8389369933)) (lf 136905775554745)) (node (node (lf 125905692565637) (lf 131956428636256) (lf 125905692565637) (lf 125905692565637)) (node (lf 125908377247941) (lf 1130517868967493702) (lf 125908377247941) (lf 125908377247941)) (node (lf 7047274567) (lf 7674737348549831868472) (lf 7047274567) (lf 7047274567)) (lf 3178789))) (node (node (node (lf 11074183301) (lf 3228023) (lf 11074183301) (lf 11074183301)) (node (lf 8781505959233624260750) (lf 8855392024062220468288) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 8707854109071898083468) (lf 107761266884616) (lf 8707854109071898083468) (lf 8707854109071898083468)) (lf 13503521126143666995246)) (node (node (lf 96217938911367) (lf 117658213859356) (lf 96217938911367) (lf 96217938911367)) (node (lf 101717107859607) (lf 16845438984) (lf 101717107859607) (lf 101717107859607)) (node (lf 1098995421161226388) (lf 9003074034455920082956) (lf 1098995421161226388) (lf 1098995421161226388)) (lf 139104664576213)) (node (node (lf 3825393685) (lf 1425454) (lf 3825393685) (lf 3825393685)) (node (lf 4094074909) (lf 11007123492) (lf 4094074909) (lf 4094074909)) (node (lf 794719) (lf 8781442895090918227990) (lf 794719) (lf 794719)) (lf 2072701)) (node (node (lf 126456052375686) (lf 100067101294636) (lf 126456052375686) (lf 126456052375686)) (node (lf 126457260597382) (lf 1130537660848177232) (lf 126457260597382) (lf 126457260597382)) (node (lf 16577781927) (lf 8781713129760258621496) (lf 16577781927) (lf 16577781927)) (lf 3457327))) (node (node (node (lf 11208302727) (lf 86871887822876) (lf 11208302727) (lf 11208302727)) (node (lf 131953275027628) (lf 136352864600136) (lf 131953275027628) (lf 131953275027628)) (node (lf 663625) (lf 135249057988616) (lf 663625) (lf 663625)) (lf 62129856913457)) (node (node (lf 5436219401) (lf 9297933719155262193694) (lf 5436219401) (lf 5436219401)) (node (lf 1515577) (lf 1130512367516958732) (lf 1515577) (lf 1515577)) (node (lf 1108003719927611542) (lf 7305739393590442262542) (lf 1108003719927611542) (lf 1108003719927611542)) (lf 9150688575524852891828)) (node (node (lf 10478164980977407000588) (lf 131953610063926) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 4362592311) (lf 1130512369932877872) (lf 4362592311) (lf 4362592311)) (node (lf 942187) (lf 8781695096670051434518) (lf 942187) (lf 942187)) (lf 8121098305)) (node (node (lf 90673421238059478307651596) (lf 138550008840236) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 128106595147973) (lf 1130538762775740532) (lf 128106595147973) (lf 128106595147973)) (node (lf 132506789388489) (lf 9076734941847163109446) (lf 132506789388489) (lf 132506789388489)) (lf 3547567))) (node (node (node (lf 13422895236) (lf 7084324429206577840156) (lf 13422895236) (lf 13422895236)) (node (lf 64324987297813) (lf 9150666047623862812768) (lf 64324987297813) (lf 64324987297813)) (node (lf 132506252353737) (lf 81373255860236) (lf 132506252353737) (lf 132506252353737)) (lf 132507192074417)) (node (node (lf 5704687637) (lf 109961766567966) (lf 5704687637) (lf 5704687637)) (node (lf 136352328261814) (lf 1130511268139532302) (lf 136352328261814) (lf 136352328261814)) (node (lf 2056415) (lf 82473304375316) (lf 2056415) (lf 2056415)) (lf 1117028513516011702)) (node (node (lf 8191210140077751713934) (lf 131954818023496) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 12953575601) (lf 1071957876786708536) (lf 12953575601) (lf 12953575601)) (node (lf 7852564517) (lf 101166881374256) (lf 7852564517) (lf 7852564517)) (lf 3522833)) (node (node (lf 8707709976289488486564) (lf 9150404814656219037748) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 630859) (lf 7674485120582419595272) (lf 630859) (lf 630859)) (node (lf 9224444023324234301610) (lf 8781713156148537688168) (lf 9224444023324234301610) (lf 9224444023324234301610)) (lf 3408207)))) (node (node (node (node (lf 2483134469) (lf 3162467) (lf 2483134469) (lf 2483134469)) (node (lf 131403519221903) (lf 7896107283534492270646) (lf 131403519221903) (lf 131403519221903)) (node (lf 121510062301381) (lf 7674593206973476683784) (lf 121510062301381) (lf 121510062301381)) (lf 139104127590605)) (node (node (lf 774704907278172292) (lf 9150449837458353291292) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 9002857885867424645268) (lf 1130485978969063432) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 12544308438262509879316) (lf 7674728317161321299980) (lf 12544308438262509879316) (lf 12544308438262509879316)) (lf 2007157)) (node (node (lf 118208171532435) (lf 123156845821996) (lf 118208171532435) (lf 118208171532435)) (node (lf 1466523) (lf 1044920335634071572) (lf 1466523) (lf 1466523)) (node (lf 15101305037) (lf 130851816718356) (lf 15101305037) (lf 15101305037)) (lf 1121531563521933496)) (node (node (lf 125356406513796) (lf 138554572243056) (lf 125356406513796) (lf 125356406513796)) (node (lf 1026932878649892996) (lf 1130533262130511942) (lf 1026932878649892996) (lf 1026932878649892996)) (node (lf 7449927719) (lf 114361557975096) (lf 7449927719) (lf 7449927719)) (lf 3309861))) (node (node (node (lf 1105927) (lf 3187075) (lf 1105927) (lf 1105927)) (node (lf 62125695688749) (lf 9150593972437638709312) (lf 62125695688749) (lf 62125695688749)) (node (lf 7449698375) (lf 108860778528776) (lf 7449698375) (lf 7449698375)) (lf 1080995317913796782)) (node (node (lf 95668115988618) (lf 94568603549726) (lf 95668115988618) (lf 95668115988618)) (node (lf 135801968418983) (lf 1071941932593037320) (lf 135801968418983) (lf 135801968418983)) (node (lf 65426780905495) (lf 9002677718788222386190) (lf 65426780905495) (lf 65426780905495)) (lf 139104933028053)) (node (node (lf 153935386165268) (lf 112162266251316) (lf 153935386165268) (lf 153935386165268)) (node (lf 8389107741) (lf 891803996086911014) (lf 8389107741) (lf 8389107741)) (node (lf 778271) (lf 8560117995003019984918) (lf 778271) (lf 778271)) (lf 1139548161054703836)) (node (node (lf 11745468587) (lf 9298023798844391161900) (lf 11745468587) (lf 11745468587)) (node (lf 44535120453701) (lf 16846258284) (lf 44535120453701) (lf 44535120453701)) (node (lf 66527500738633) (lf 9076689904751377694788) (lf 66527500738633) (lf 66527500738633)) (lf 3424565))) (node (node (node (lf 13355835527) (lf 100066027552796) (lf 13355835527) (lf 13355835527)) (node (lf 1466419) (lf 9150593979034708475980) (lf 1466419) (lf 1466419)) (node (lf 53331750395977) (lf 6493893502061884063756) (lf 53331750395977) (lf 53331750395977)) (lf 62129722695761)) (node (node (lf 1225023082331226120) (lf 9297942726354516951070) (lf 1225023082331226120) (lf 1225023082331226120)) (node (lf 8120639543) (lf 1130531059214909452) (lf 8120639543) (lf 8120639543)) (node (lf 761931) (lf 9076626824669780443150) (lf 761931) (lf 761931)) (lf 66528440148023)) (node (node (lf 10537312397) (lf 109964048269376) (lf 10537312397) (lf 10537312397)) (node (lf 4228309023) (lf 16845766704) (lf 4228309023) (lf 4228309023)) (node (lf 1990885) (lf 8560181053094384680996) (lf 1990885) (lf 1990885)) (lf 1729448235124916288)) (node (node (lf 95119232770189) (lf 7379562416274619760686) (lf 95119232770189) (lf 95119232770189)) (node (lf 128106595147913) (lf 6124949611188743929864) (lf 128106595147913) (lf 128106595147913)) (node (lf 1117024664621465828) (lf 134153707094086) (lf 1117024664621465828) (lf 1117024664621465828)) (lf 3342661))) (node (node (node (lf 11476787339) (lf 94568469331996) (lf 11476787339) (lf 11476787339)) (node (lf 134702591025331) (lf 136354475212896) (lf 134702591025331) (lf 134702591025331)) (node (lf 131956429430984) (lf 6125057699778824273932) (lf 131956429430984) (lf 131956429430984)) (lf 132507057660081)) (node (node (lf 117110136283283) (lf 112160789856286) (lf 117110136283283) (lf 117110136283283)) (node (lf 1007677) (lf 1130517865209397262) (lf 1007677) (lf 1007677)) (node (lf 1728667) (lf 7674638249566820237332) (lf 1728667) (lf 1728667)) (lf 2039929)) (node (node (lf 15101075613) (lf 116561923440716) (lf 15101075613) (lf 15101075613)) (node (lf 869299194305118384) (lf 1130512371275055172) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 15638241477) (lf 7674737344151785357360) (lf 15638241477) (lf 15638241477)) (lf 3522841)) (node (node (lf 8707709976289488437388) (lf 105565196386356) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 128656552321162) (lf 8781289765007005958152) (lf 128656552321162) (lf 128656552321162)) (lf 62129722466349) (lf 3424597)))) (node (node (node (node (lf 4630814725) (lf 3342697) (lf 4630814725) (lf 4630814725)) (node (lf 105015105872015) (lf 116560447045686) (lf 105015105872015) (lf 105015105872015)) (node (lf 130306960629957) (lf 96766150443016) (lf 130306960629957) (lf 130306960629957)) (lf 9298240007368016167116)) (node (node (lf 7527046286980775231620) (lf 8265060165114212745244) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 65424633159703) (lf 1130504670667014152) (lf 65424633159703) (lf 65424633159703)) (node (lf 117112149942421) (lf 8560181039900245147660) (lf 117112149942421) (lf 117112149942421)) (lf 68727329169461)) (node (node (lf 118209782210711) (lf 1409068) (lf 118209782210711) (lf 118209782210711)) (node (lf 2056347) (lf 16845553686) (lf 2056347) (lf 2056347)) (node (lf 16980353237) (lf 6494001593950499291158) (lf 16980353237) (lf 16980353237)) (lf 136905574121656)) (node (node (lf 1324114369164140550) (lf 2064508) (lf 1324114369164140550) (lf 1324114369164140550)) (node (lf 5839069255) (lf 1130538759688732742) (lf 5839069255) (lf 5839069255)) (node (lf 16040927463) (lf 9076734934150581715000) (lf 16040927463) (lf 16040927463)) (lf 3227943))) (node (node (node (lf 4764803079) (lf 3506557) (lf 4764803079) (lf 4764803079)) (node (lf 7583703085) (lf 9298239982621621616704) (lf 7583703085) (lf 7583703085)) (node (lf 7449665551) (lf 8560226073697495678984) (lf 7449665551) (lf 7449665551)) (lf 131407344877742)) (node (node (lf 3288457229) (lf 105563719991326) (lf 3288457229) (lf 3288457229)) (node (lf 135802505322647) (lf 1130538755527983112) (lf 135802505322647) (lf 135802505322647)) (node (lf 135804116164807) (lf 7674521152677973508110) (lf 135804116164807) (lf 135804116164807)) (lf 136905641074869)) (node (node (lf 237595) (lf 136351522422836) (lf 237595) (lf 237595)) (node (lf 16980123837) (lf 16845684774) (lf 16980123837) (lf 16980123837)) (node (lf 1843297) (lf 108861718052886) (lf 1843297) (lf 1843297)) (lf 9335178535360133824700)) (node (node (lf 15772016811) (lf 8265060173910305767468) (lf 15772016811) (lf 15772016811)) (node (lf 44535120453641) (lf 1130533264412213352) (lf 44535120453641) (lf 44535120453641)) (node (lf 13282160193960349040712) (lf 9076734940747651481668) (lf 13282160193960349040712) (lf 13282160193960349040712)) (lf 3506491))) (node (node (node (lf 7305658333200028598407) (lf 116558702215196) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 16308936883) (lf 136353133035596) (lf 16308936883) (lf 16308936883)) (node (lf 7583965261) (lf 78074720927756) (lf 7583965261) (lf 7583965261)) (lf 7584161873)) (node (node (lf 14161191059) (lf 7379517371482252951582) (lf 14161191059) (lf 14161191059)) (node (lf 8120705081) (lf 1130538755796418572) (lf 8120705081) (lf 8120705081)) (node (lf 104576584825608356753915930) (lf 114358739402766) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (lf 136905775538359)) (node (node (lf 1302559) (lf 123158187999296) (lf 1302559) (lf 1302559)) (node (lf 12953575583) (lf 1130534360165761072) (lf 12953575583) (lf 12953575583)) (node (lf 133056612319460) (lf 130852890460196) (lf 133056612319460) (lf 133056612319460)) (lf 3482023)) (node (node (lf 97318390243469) (lf 116559910174766) (lf 97318390243469) (lf 97318390243469)) (node (lf 128107132035209) (lf 76974940848136) (lf 128107132035209) (lf 128107132035209)) (node (lf 1117024664621449416) (lf 130855843250256) (lf 1117024664621449416) (lf 1117024664621449416)) (lf 3342663))) (node (node (node (lf 1155085) (lf 6715425576528734748700) (lf 1155085) (lf 1155085)) (node (lf 103916265447573) (lf 138554572243056) (lf 103916265447573) (lf 103916265447573)) (node (lf 7718215763) (lf 9002749775282748817420) (lf 7718215763) (lf 7718215763)) (lf 8892402629997261095088)) (node (node (lf 117110136283269) (lf 9298239963929923944478) (lf 117110136283269) (lf 117110136283269)) (node (lf 1007659) (lf 1130531059349127182) (lf 1007659) (lf 1007659)) (node (lf 1810525) (lf 7231952420594004721684) (lf 1810525) (lf 1810525)) (lf 8121147497)) (node (node (lf 15033958558) (lf 117661971955796) (lf 15033958558) (lf 15033958558)) (node (lf 11953940561512800755716) (lf 16845930564) (lf 11953940561512800755716) (lf 11953940561512800755716)) (node (lf 15906676901) (lf 129754184122416) (lf 15906676901) (lf 15906676901)) (lf 3473693)) (node (node (lf 61026184060943) (lf 7896161325630509187124) (lf 61026184060943) (lf 61026184060943)) (node (lf 59928820162629) (lf 7674512142180183867400) (lf 59928820162629) (lf 59928820162629)) (lf 139104396091627) (lf 3359067))))))
set_option maxRecDepth 524288 in
private def p30939 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x3dc601080669edf0c1c1124f6d804201a27b5c29b033d3d6e0168f5a9ed30acc0934f67850e0bc27b2c27f04ea0c827b1c1fd125d3d862f085fa9ebf055c0bc4f5d82d202ca3eec29f05963cf43d0c7a10fb93d6e21083969e9b15dc7a64f59897e13f27abc1f901693d560ab802901310af63468320856f0adc15e83209ea70f3c2ec42a5854a0aac1904ecb8c3e188c39a8eca9ea301c405a4ef38ae6175a2cdc03d0b363bca7a7c5e30c453d361e785d49e970ac40d74f49802a0e027a3c6670b3e18e27a2c4b5053204a27a1c6671ca53d063b687868db706fc19046d98db6153436c4f3f8b360a7c0cf4f3d8b3a067a79dc83b1016150279cc1fb03393cde0ab80290141207e40f87a2900f078c0e983208f43201c3d04f3589da1092799c5a70dea3cc62ae863e89a307f40ce44cf899e13ac2684e5180ba3942797c48109993cb634485810abd3cae01481571df93c8614f8f20903f1f0440f85bc9e530dd40bc42cb8b3212dc1d042c985920c341654f27853a067c76e85c29e4b001400081229e4700040924f218b2201140cf46f18d121c3c378429780ae0eba149c297060a0a4a718c05d1c6126a61958325064e26a278fc9931e3b1d2c4cf412b8042019c003809a824f04ac0048126832300ac0c84f1b814e1b4e05488b88d9b036c08046298da6155c36646258c52155431247a990561ea23d6c7cf0f593c662c785c09e2f06d4102449f893e13f231bc5e30c6d3c5603880969e271a242c086ca9e230d841614ce799ce334a786cf0d1bb53c3e06d812499cf338c3848ce69b3736646ce86431b353c366f087091b2d3c2e06d81069e13178c31346f380e2026a377c6ef0ab61bca0d8c5af03613ade1ae8eb69e0f02d40dc807103e93c1628a851707351eee41a87ba9e0707bc0fb81b901313c0637686eb0582132a77fc2b309953bf603880989df705240a180989df3120c34a4ef780e202ca77ac1b900193bce14e819e9de337b43848da89ddf01241d04eed8f2a20b6414882c9dd7096c1904ee98dfa3682773c03102053b962d5855e9dc70c2427e48318b56013c0d647b390621eca770c5bf1dbf067476ec63b10313a460048e909db706dc112483d907a1fde41a87f69db3009c1cc4ed78abe1cac34784fc9dab005c2b481889da7167c2eb4837906e1f62768c04d00d13b3e11286389d931cac7644ecd8ace0f0c1bf4ecb83aa0c82764c68b09f93b1e13585690036061a762c6c50e75028606d8102813b027400180a09d87117406a4ec18a3a0e0c2134ebf82820d5c08681649d7b05041ac80ab02cd3aee2e9846b0d093ae636086af0abd3ade0db824504553ad629a8141021e058c25c875d0f1129ce539874114ed3ace51d8a730e9229e239ec5230e790426394873b0e7a1a242bd855e820b041400281089d630094757c58300df0a140cb406d80de00040364ead80620e52755c48900123aa626684cb1d4f16b41d74ea58016002429e80b29d4717a41fb4ea180b63a823b9c8350ee53a862638e409d3f15dc1c94e9d8c9e162c2e14e9b8ad2061274cc2af035d128e1e985dc893b127425184fc9d2f16940d64e958102247a10cc077043202c2749c33d02f53a4600580b29d1f05fc28d81789d1b098c1904e8b8d7e1c6a744c25b05893a160b48e8501613a1e01881069d0b002c0924e83906e2062731c1431cc53a0606d81289cff00cc0064e7d890213f220fc57d083e0e4a73dc57d083e0e6a412c837104939e626084fc9cef2c0c58084fc9ceb1e4440d4e738b0a00cc1cb47d5900e1f52738c1690246002c058479190721e42737c169016d39b61e98e6b8b460eba72bc0dd06411e660b48e568eb71d6c3cc407d829201f2734c20d040e0c82733c083010a21d2732c0790165398e27e830b02b939861d983e69cbf16a42d882269cbb389c5744e5b939a1d0c4e74e4986ba0dda3c2ce490f093966220875f0f15395e0598e558016048a729c5e30c6939462d883ae9c9f16bc0d74e4d81c2048a725c0db0245392642088089c8f03ec07a800c9c8b06dc1154e438a3a12aa720c5ad076538fe2d883b29c7b16c40d84e3b8a2e11a421347ed90821fb2411c831104538e634486c88f73145c21347638ec61ee2421c831108538de28c8e35868a38ce394873c8fa720e43e94e318b6206ba3fdc8410ff51fc63b6880a8ebf1d7c3f847a590761e923aec75d0ff938be3ea88070f2d38b619d8e189c571edc41a877c9c531f4c41c881a9c4f05140a480b29c4b169c31a4e23836e089a2efc5530dd917762ee85530bbd38862ad855d0c6937e62a985550c6920fe6fc883e9c3f169c3764e1d859a386e18a822e9c3306dc0f94e178f3620dc3e84e15860e08ba709c7290692187439f4e11800602ca707c05301650a861a782a09c1b1d7c3b580d48ef71f143b6c83b0ef51d863b0876c8f6b20ec3da4e0b88fa12e2704c2731c09381e12d8e05836e0d041904817827e144c0a842a184b20a823e6c581073118f63c7863b906e1e6a05cc63b0ab218f205bc0b7000e02e23acc7630f9915463ac88170aa11ebe41587ae9c07036c0064e01890212b26ffc04b016537f63e18dfb90821e123c6c8130f1937e63b087809bef04fc04081531beb03546f9c77b10761d9a52dc55d0aaa1274246800507351146228844914b537c62f7831b09f9) (ReplayFast.packedGroup 6 0x30163b5878a807700ec6058049008e3012605c03b182a0114605403b807600f401f8d229ea715dc7a94e0380a6380a84fc59d0339427606e8266a137015c7df456d892615b2400c75f10013c9e02a8f26a13300ac0ca50838b0a420a839c02f20e5425e19090958d1a099a849c1ad1c0e06ba848c02d0729423e2c280330735423603a8ea2a11717ac0e1508981be1232843c55d0aaa1b3a842c0db0506041a145c02f0516414a841c033073142061ba8180a0ff08047ed4fcf879a3f3a83dc56720f53d760298f5ca0fb15dc1ec8fce9fd300c47f44fcf805a3f3a83dc38106fe41e6284847d20ef10343f3880089a3165c268507582ae3c52839c57920e30a0c0cb506b84da41aa837c05b1cd541b62b8837ea0bb168c82e506b8ade061a834c3f10bdd419e2d185d8a0cb096c16347d980a61f62831c16900a63bda830c0571cd5417e33c8254a0bb0f4c14b505b80b240e282cc5b10359415e29f81809f5b3eb40345055804a065226fc4970fee137a829c583032d414600f83b9030e39d478c504fa05e206a826c04f085d412e27084cca0930d0470c50478af20652822c7912087206c2df5041804a3ee281fc021105140f60128068a07700940f850398b4a15e40d781ad032e381c0ca50378b0a065a81ac30f03e501ae01383db00d540ce2c28194a063077c0ca4f7d80a23df2817c791030d40b602883d700d540ae025842ea053002c083502787aa01a2331c5910cc510be0128066885310a4272842e9eaf1674024863b1eae06727c7c5671f1e23b2793c2211e4d3f867f088eca04b206c3e9844d1d99408e354855ea01f076c2f3900ea0430d6c1bb501f8f7e202a80ec25b0519406e2d781aca03306fc2af50178af61c7a80ac6bf0d7a0e6a809c4a7073540462ac861ea01f01cc0e14fab8b4e3eaa806c6bf0951402e2cf85730cce175a6afcd5f198940260bc8e8f02b93ede1778fb705e1357e6af84331ab1401e0f3867a9abf35646aa80511abd40161ff8ecca00715d42d0870d0bad400629f817a9fff388437a4ffd8a321cda7fdc5a907653dae0228f6a9abf10d41d985a91abd3f7e28a84aa9fb3145427e46639f36198c7ef4a178aca1c242e048ed80323f622b6c56d0701237e46f88ed021a285a46fc111021e237a7fcc36302dd3fde18182cc9feb009c7f9c577072d355e2c8859d1aad3fc62d087110bb53fbe0138fca9fdb09740734feb89d6151a2e2c5a10e1a3dfa2e1c26101cd15262e285490b853fa625387cc9fcf01441d64e718e0639c27f2c3f300f938761b08e1c9fc7199c2ec4fe19c523cf27efcedd1e793f7679e8567003a206c3e983809f3701047cd4fdb8b22067279ec5670b7d1e863d08f3c9fb310047664fd78e3e1a2438e4fc78aca1c242e24fb38afa0e5a7d5ce210dd53e561088f278b5606b2780c5b107613ba62d183b09d9715ec7654ec58b5e3c02742c5a70ff939c62c88f269bef0ccc6fb4df180523f1a422c5911f5521062c88fb2907716447ca483580a639c2419c0531d091e66029879890571cb46f848298096019a3eec0490fb9204e37d8ee88f9f1ca47624151827e05420b0c14102c1059e0a081668e671c8c3994153827e054a0aac13f02a9053609f814c829f04fc0a742a185a20a820b2c14102c9058e0a081628f071f3c3c147778f9e1dda3b7c7cf0edd204640988108fd3204c3f447e790561f9a3b5c82b0ed51f8641a87e08f6f20d43db47bf90761efa3dec83b0f791f9641d87e48fff21043ff480590522112401c8291065137e40184de9003201426f47ff8ffe137a3dfc80109bd0c063df83008f7b1ef41804fd58b520eaa7e9c04d1ee13cf60248f3c9df31cac77c473d8e521cf27e8c5371d793a6602c8e988433015410c40e7828e039a34ac72b0d2905760a1815c8bdf1cb42f7473b8e521cea39cc7290e711cde394873682df05140b7473f8e521cfa727c0591c9d3e262d68f889c7b017471e4e138a46384a7e7c41b072d3e9e24084c883ef16447d3819e83e307c418381f69f9b01440334fcb80a201a27e4c051075d3f1e0ab8fc582023f0e00580969f8301447dfc5a9075d3ef62f1861e9f770afc0b581229d07008c7dc479b8b1e1e6c7418f189eb715f47ad4fb9809a019a7dbc25304aa381e1b08e068f031e0418088130f7d3d1602780668fb305a405847c1809e3d2a3d1c7c10f451e6e3cd87d9033e3d141d04fb585460c827d9ce9d03fa3b7a7d8c04b00d13ebe02580671f5b000c05a4fab83fa193c7704fa9809a04a400280668ffb1a2437a44b989be1ff425c4fa79dba1702727c2c11c9d384670880669f4b0ac40d5c5af03553e8e32585bc8feb20ec3fa477b8ef60daa7d0c1e704a9129606f84fc893f129424f4f6b8b223daa0d8c059058206c27cfc15702011ff63fe883510053e761578e309f37164479c4f9980ae0eca7cbc5670b16193c2df4f958cc2170a79dcf3b0fe93d2e2d78f4a9f27179427e4e3f80ba38fa7c8c73114f53e3e7148f189f1b158c32c85be9eb313147ac4f8b80ae3bda7c4c05b098e0ec27c3c51d095920e61da806c904320e44104f8582d204927c1c02700d13e061ba82549e9b168c7a64f7f8d121baa7bec5a307ae0eba259c6e5059112be25784e309653dee01180689ef31b942674f778b42175a7bac4f309da13227b9c02300cd)) (q (ReplayFast.packedGroup 6 0x3c00a80cf23522ed201ccbb50286052401c80cf0132463c04b87d5038a07ac3eb843b1ab11f561fc919d234d02ee0f5809680732ed4000802901761f541fc80390fa6467406791a6817700ac0148001038a00e43c88e9b0186456201cc039028e05143ed80c30176163c1d084b51c4e0494570812d15c502ee7138af0807305240a2803f007a00e405d47d58286027209ec13d16991e5e1fc841d08422d447668b488eb72ed40e281eb1d362ca209ec03f176a050c0a491a5176a050c0a4813d0132463c04b83f908422d440e281eb16923b3459487d708771d6c74d413d8b1e2a1c03f813d028600b4015914b16922ca421d809d038a3a6c3c78797106e1f541d0837f07de14cc226907a887700b45a4858f176a10745a8902508aa3cf221bc915176a2a0c5a68b5d007e10ec007843688772d748c78ad0886f163c543807f176a04f40a1802d00562d24594843116a2107404e81c51d361e3c3cb88370faa0e8421d843720f52a0e5da84fb09e213a427b80c3019e2cb45418e771756468c8c74a838b1e2ed40a1864f1506469c77d809d001e00b401581c5165615a489a4a838b1e00fc03f813d028a00547cb8567103620643e9883706fe0e841fc843b086e3bec83d80011dee2a0a596cbb502862e645c6841d231e45f404e800f00562dd40e28b2d1f2e39d474d51a99df6469e20e842116f14696007801500262d24594842103d6027a8d1c0011c4d468642d8911010e25a28cfc3f9233b159c1bf514d879a45328cdc3cd232d46662f185a90cd218e28cbc4191ce546460159190a32b00cc8c6519383ce107404e4b6996d204cc58b51918afe07ac0ca518f883a3bea7bbc7111eed2ba633a85730c452b065a88ac115d146360f090f0a317008c081518980a6389a8c3c39d07cd46160a281431e51460e31e8184a303007c8bfd06d0fae1d6c0c2517d805a106c77d517b86360c240a181490132027401581eea2f3051c0a4805d00193e767ce805d0b623d2c26683b280df01bc0cb8283095945d62b185bea0b32d445d584d116752b465a8843116992b0621a843317312aa602e9058951f1f141b54a8b951e2a2c05e80c115512a2e54580c515a12a3e5478ac101962bd28afc143028a05e28aac4f109d2151a7f1c143028a05ea3ffc59f1fc50ff61fe87fe95432a8455851498ae6176248acad3122a2d540648aac922b2d54439804b22be2b4a439c87322aa45d48a48914958b04340408ac4a2ef2df45d883b9172145262be802707b6452248ac309063645548bb802503da2d548bc8023162613dc2748023095624540e38ad2922b050c48a80ed10a145e60128b2ea2ef019c8aa483d81de20f27a3c5e31e8d45d6278814309d205142a3817aa2730c6c1889138a2e709b448551718bc6167c3338634a2df389c73b516d8d521a528b5cb7d078a2e8a8b4c6a90e7544e61139138a2ab4554556516786120c441bb51559c4e45545aa5165845606b28b1c2e3052145862cf86691ca52a968ae8aa1954a0ee4550515f817e2be28aec3c716f9456e2d48634a2b3389c57251578aba189a8aac0c301922b028a9c0310d99454601f83a0a29f178c772514d8afa45228a5c5670ad22d240198b28a29310641cb51478d6e1cea8a2c2e502f1450e2ac8626966f16942ec49bd8ce61762439cb55176a44cc184831b03e62cdc27b84e9004e008c25584fb085a2b4c0e59143080e26f4589814301da21ca8a1c02716f945063368472966f2ab40648ad281772bc405d8b36a27f05240a280bb844202ea89ec2af1e4944ee01e84d0a27305240a280baa26f389c1125135a08a3a6a899c14702920032898c10f02c51f3e28f83450f9d44be07e82e8a25b0a140c9512b810e054a894c6010c1a157a893c57d0af612a2892c53d0dca047c26651238696149c8808e330d5244523ddc7bb0f8d448639685e909f9447e28390b4a23b045c08e800ca23712042555119837a08aa88bc50321c9445630585ff0abd444e35886c30abd44462968a32a21f0fac1f185a3076544362838dca8edf1dbc40a510b8b023fa41cc910981220572883c4f309da13326e5c3330102054a6ddcdbb187e0eec6e54f4f8cd23d3a882c5210d6e440241ec50b0d3e1ccc41e90fea20717941fb510186961cea87fc47d092d438e29390e2a1fb15ec31090fb8aba1b42116c05709a508a6116830f045106662bc8198a1f3146471950f78912039a87ac33f1c6543ce27184cc9e033e2478082c4a1e315fc0ca50ef8d224272102c7b1040943b602c81a8a1d715fc0c947b18f1a1ec2874c1b5046e073a871c34b1c651e963d287b521c5439e17c8270a1cb0fbc20650e3839e0bf413850e18d721cea86fc4d9092d43760d18f10a1b7183c301855ea1b3178c2bd861ea19f0d2486750d789da10aa86ac57d0731434e1a490d18a321cea867c519217d43362c08396a1971e0c3fc50c983e6431e0f690c58afe065a861c4810995430602a800ca17f184c71950bd80b6392a7ffc5a71ffd42ee2d386eaa17316b41d550b78be2103285ac0eb02a142ce18a81eea163120425450af861e07ba0aad0ab02a942b66fc859f0bb142ae3f3877e9f9316b47e450a98b06064a853c3f709f942963b68770a14715f4850c1ed0376187a761c4ad0952348e0188fb2982b016c1d64c0b810a029411a81671d86) (ReplayFast.packedGroup 6 0xfaa8bad019064145be0159046a2d701540d751658ba61a0a0b0c25f0641044e0898160a06740cc14a5163864206ec2af5133868244ca8b0cfb9059945761f4915987c2009c7dc4dfd9bfa0daa8a5c02d073544fe0058128924f08e4493513d87d60f8402883b2a273013c0d44e09836e0d040088e0903d944de04a8180a26b029c29b8166a26707bc898c273064129be3a2874914dd44b607e815ca257021488bc44d21c9442e24184a89fc317e47f05101837641a287cc53502cd43063b68ac0a16b0d1c04a81f2a16704340b0509f837617ba53bc74514ed40c60159030a0ff13cc212507b868203f404a815ca0db144c6e55059870a161a828c55f1fea06941625033862a07d2809c1f103ea06dc1294ff58dbe1b8c2af4fe1810a073a3f4c7e90f553f6e1a08247031a3f3e0db81ee9f1f18c4319855e98170d646054b798a462de27c2c59122e93d4e28084969e8715c48284f39877a3e3a77dc3c31fc1198e1e1866296ab1afc5aa4b2f8b022cba594c52116511e3e2b2878e907b0cc441e4ef18892445a771c53522613b3e19790b49d9b014c7c24ec7807a41fa740c0411e7139fe1998b7495db0d145764ae3866e2b8a73bc01f20d93976024909e9cb3160c8964e178b463d4a2b6c01d0ad90b2e2bc8196808f011c1654bab9de21bec3818da6950716045414ba3806640ca5ccc33f21f12e362939100970b0f747fa4b798e5210642078ee31c652dd6288912a96c739cc7ad81ec96bb03ec0ae4b5584b603f48b14b518a1603b419b8150969b1b7c37191289693145c236854696770c9c11e836a965f0e4c292910a965b14346e54ac18a222b02595c5ad097e0ec2594c0fd163b1afc2564b0d809608a2580cad515a613f257cc167180a035a57ac535021e0592578c23f1bed2bb635c873895cf089c115807121812b961a090b3051d2b8e289815295c3187439e4ad18a7e05fa560c08302a518be2f0862e8e4f14dc72c81628e4b1c943938550950f00f47ed4a838062404a4dec04d1d011ffe495823912c51f5e0a38149086d1e5e2f1915a8f1f163437d85c0887700041d7431187060faa01cc64b1e7900460088039155902ee01683e6813f15cc2d189bc807300e443981451dee00e44398a83176a02ec04f83b51df6108421d81490286025c0e283f9231e1f5c18887968073027c1da8a83176a13c427b805100960134265891500723bec05d84210ffe357a04fc91515062ed40a184f109ee05248c7809701763d6c0e2809f226600dc028804f009601342658d5f0ffe45dc2cf878f15811ffe0a48143012e071477d83f906221ffa04fcbb515063d6c543809f00d10c462b89180813f2a0c77d8bb50292050c04b8609038a02ec188918f006e0144027804b22ee027c3c7843a950f2ed454183111df605240a180970c361762541c001004221ca3ffcb7516f210cc576443b96522d2400f843a8f1f1ffc5da81430292025c0f5878e8fff13ec27884e909ee2eac5cc84331ced1e3e3cb87d70eb61e3c31d84d120b2031c57347d796f2031c57647979ab2031c572475b803e15c40c243118286052404b8615013100460088914827b015c713401180220ed45da8f5b22d62ed409e918e8073463c48a4011827a00443eb8914802300445aa8039019e2e3204fc31b06223b3a01cc13d0292051c0068b5500ae1e5a008c03900222b4c5da813d0072004c00a875b013e2caa3adcbb5027a02ee0a18149017500e609e8bb5122a463c01c891516aa1d6c3cb81450fb7015477b475b86360c440a28227016e1e5a01cc91516aa2ed401c85730bc6199c3ad861f0c4210740f587db176a10742cf86670bc618e40fc87ff04421e5e06787968fff2ed420e83f9007e033c59d91a7213e385c83647db819e35623adcbb5122a04f40a181490132187404b443b976a050c0a48099012e0fe40e281eb165215c48bf413d96aa000401c831b062210ec2d2875b22ca000409e88728eb700e421d85a51e862ed221dc43b176a00e48b880012272030c573443b800200e45da819b0876458489c80c315f110ee0008873005a10ec5da80390ae601843ad83e30ffd1d6e0cd80012272030c5788af508622c0221dc039176a10ec0678ba28877168c33983d3229100e65da891500720ed47ad915d176110de015800c807300e45d8409f88423bea01cc09f0072245421d875b086e1f6c8bc802d16f910de48a803908762a0c8bc802d005200ac5a48b850c9e10da541c9150072027c21d875b176a051c0a48a871cfe2a0c6ac8bab16a22cec2b487d4950f389c5a480c315d92a0e2be8fce8eb72ed48d380011df510ee04f8039122a2ed421d800100ae463c3cb8b5088771d6c04f803908761f6e54187db1c4e1e5a3edcbb506360c443ed4a83976a0c6c1888b510fb744dc8cc443b8eb6159c21d8b548faf463c5da443b9c4e030c573843b0fab00f4422475b80721d6c02e831b0622389c1158aa88eb7017489f875a8f2f030c57a475b95f2030c5aa443b89f613c427484f722dd10de0a28b2b161a15a45c2858b0b7e206c3c88ec7025a2d8c89e8b1c827b051477b409f813e000406780c51cb9027e04f8915027a2ed40a18149019e025c3ad8e2f0f2d04f677d8914813f24545da81430292003c00a8013027a108404f81eb165d04f68c88b2a8073245421b813d0072))) (q (q (ReplayFast.packedGroup 6 0x73a972c2d304e140a60019028a5c7023c0ae52e18dca1c6291ec7870f161ef43d78257247a080a96fcec90da129d653a9134a2d30d248b452dd86920c82150c2d105414b6e0f685e325b315fc30f5287865e4a1c0a852d79e8243e217ec07907ed066e17e82570336080a96ac00b001202d2715ce2b1d9d4b4e0968c1aa5a300a408052cf8d26122413352cd84c60b12965c3611c45122e24586948ffb1c743fe871ea59339d42de52c78016001404c52c580160262453c0ef114d2b861a48ae0903b20742fd52c38dca1c72960c1f3037618fa95fc35f05da0dda95ec2e506ed451e28f9146a5770fbc2268442a50f03c494352b98942041295bc6110e6d4abe29192aea56b0c1c3ed52b38a22445a958c33f0e754abe30b86b50e6d408e291873d0e76181430b9022a55b168c2af52338d6e1cda8ddc001016943a61b1923296eb43a48dd8b74a55718ac2f8867ca553029c771524ba4961df27e2c0291f8929e610e8a788f030cd4391813f0f0241b209ac06502694a9e0f692978afe4a5a952c1a304494a8e15a8224a54306dc70c929f83de4a7601582caa537098c3558ef8a5331c642ba871ca52f00940cb47bba4ce13cc76042a18f760a8294ac5131d9d45ae2d2916a8f771eec1b552938d761c7a0a8c32f0a1a03c40a8529180460402947c5530d954a360708266a51700cc81b4e4984923922944c5750d954a1e7158270a50b00140048066a5071aec2af528183e607bc353c02b20a51a8e01580290519152e353854b0d4549fe6478c25017a334290dcc872436332293ec001020549ee66f8ca3017a30f2923c157248d489e00380010135390e076850d244d0e461c880ff1c8549e61da8e76a4ef3c9403452759e4a3b424a6c94d12bd45e62d39179001949ce55e8731156949c61d183e8a4df06f40458fe4a4db0d3c1b5526b81360572934c57b0c4d488e29b80a708aa488a6ffc227045206f46ff52678706390a932c0590451498e2e6871ea4c3089c0de80b28fb708ac3ed822697af0a345eb8194a4bf012c77b46218afe188292ec25b0d7a1ab482846db8e5a1b6a92dc4810a3a0e0c2545259814e11543d591f6823715643104115823604540065257a11601641125255867239228fbc357226905863958160a11708ac1128a6f8b5606ba51cc34521c128d65378a35147139f628e8e7c94f301dc8454a3b947629e2644cf710042001c04b4be9a3ee2fa405e80c5191103e6292834301f1494e7b98f7102b9494634485df0d91493e24484fc8337066c161524d8f12492e3b98136a3bf0d8c8ef52498d7e1e36290878ca48f2f5c84c828c97af0a342c1829094ef0a6c5eb4a3b94ee28ea918c1b524611e3607e8e0086031e341805245851e15fc8d252438ba61c72920c37706be05ea91fd1bb039d46c68d8877ea47b066c162523b80a6048a91cc02d1e2948de29e816ea46b174c38f45eb8bd60c82919c53d023e05ba918c62d040948be27a84e7095548b60658beaa45713643fa8496a453113405480d49be737cc06c5227a40e4296852813aa43f143490f51e59ee200848f25225a1c60602911c35715f12076411881ca4431434194921f81da054290ec04b009e089213dc31504f607ba90dc0bd1835249e493895e98af0d041398c56a43303b487f52178736423c01681eca42b0d741228376a3c30d040c591e0a3db0d040c591eca4273dcc01180090205484635c8b8d02f5483e29e811d02dd1b0e1a086c30c321ce2906c5a50bad482e2d08718a413184c33e4bf98b422fe437652078106053a902c3371581480e8fd8788902f0cdc40b5201890e1b7435691a6a357029c8d551ff877230d28fec25b058547ee3b98138a3f319b41f14c5783b20c825f4cbe918ae032c66551f797d22f640608c1ca0f7148483d47758ed61dd28fac04b00ce000c05851f39e4a3ee28f8d0cb21fd2fe62ab85d684f309e41904bf597f21cc45fa51ef809a04a28f6c02103d92b960c68ae4a3d708ac11285ab23d3013c0d751e79916307c05e8ccca3cb001c04c51e38eda053a702c3651c093f6e3078fdaa3c3023c0f651df8dca047c163512d8a4244b20d5c1ab1c7a06a402c84cea3af096c8d48e070e56475a538c0a70a6e2be2537ca6f14e1253616a894c84bb097414751dd868a47228edc61315d947663bd814ca3af096c70383610e5a41428eac6b91719474e30a81f0a3a3115489a80a70f55473e30990e294eb3d045604a7194ea1d3c53851cd88aa03528e5c30f03e94726308873ca38f18540f751c586522b028e1c3532269470672884cea37f138c279842ca1af138486b51bd8e5a06ec19051a98682063435e828ea31f02548c74e0d8cd207ba3d5ce0d0f151d863b087aaa213051c12e8e04946f02bc8d44a35946a1d0451b40f981f2442287cc0a506b243e28ddc7a90efd46e623586150cf506b602c81aca36f03cc07c800ca36b13840ae51b38efe020c8d8c7e7222d44ae28785f9225546be2498fdca0b3186c82c51ad870a44f28d5c45501ad46a6056800ca34f097c34a51a5851e0a440178194a34744f48c0839aa333097400647178d7a1c5a7e8ce0504be157a102cfd106b20812586c04f1619463e292815ca30344f4000802707660fa248bc23d122d45fe3b087caa2fb089c8b5822a83870fc41f981c2a2f306f41175177805a) (ReplayFast.packedGroup 6 0x1fbc3b687e50f7e481c205847d1fb931866468f2701863182835c46d013a2f7a82fc2e71c913bbe2b383b91e313b862c885c09baf0a0c0c84da38b223b826aac31525452e96076924b243d25b630a8680904702ac9184793868a146487046a7821a3afc169924c8ad700542b583808d430a1435344c5898a42e22fec3f10855153e0ef8ba28a971674777426d8ba201b40c3cba50aee15cc2e685550b42061c6e186450c6a37120c3c5a10e2215542e885cd0ae62e944b68da304da061c32d8c3d077637247c483ed82623502136cc490776374c7c481311a8d061e2d087110aaa17342b98ba512da368c1f685790ac21c3437b854f08c23134609826d003e19740c3854b183d153e2d087110aaa17442e68573174a25b46d183ed0af2158438686f7077600549d48d551bae4e9432e826d20d635e42a5c7930f2a208c416854b0d420dec2a7905f0bf94ea67c486350c8a04c46a44da39b46191431a8da4a0bf071482f53a78e92259a9d2cdd30e62375a0c4c01f031125b61f685d112ae4e945d285730ba21c344b987370a321d4c4b653a5974a0fb42e8874914514e8e27984e509514d2e29c90c2a4fb14547f584a89493118c22e8a48a3c74ddc7b6501f8a3a12a24c8c6e51c610fb62b985d10e1a26441f64eed801249f26f0c06512dd2e962e6899895e31d1c4c9499192ea01b4032846198921cc462643ed8e1a15cc9cf85770b9a15e42e887110dee265c4b983ed12f601b40328c131892309c6268461185d262e28a90b088c317dc136837b0eb63bb42a543ed8ba21c342b9939f12e617344cb857715e2264423083ed130e147425784a901d213cc240842d131601fc296815710ce4d2c5d0c14f09231fc42a043eda73e0fb42928867132214044b9899708c211dc29784291bc236e42a0807f0926478c40543eda73e25cc4c88501132e118423b852f174210946f08ba51b7215041f68491203d2bc62e8870d0ae64e7c2e689970aee1b5428b93a1088e4e8c4c3897302ea05dc463806d10ce029c032850d17e2312457880b70cba24741228c1ea74712a423d8481131605d446380a71d694e8628b8f350a8d4e7e19f87389e7714042968f3b21fd4e7628d815ca24f14547004f93a24e187c3968f92902f205c7a08164a7373b3c7a08af4a73318449195397867e47229cac5a307554c3e02a8e96a413092c90452078a22481a4dbc329136d447e1a4930e82270d5c0894b5586862d52245c32f223d0996132848aa7270c6c00885f1061207ca3cdc0490f351e9619687a49e03016c78053919d7e2552572c57515c94e3e37284c8a71b0d441a789d4a66b4cd49a1938b985e0f0c62353898016040a9c3c53111914e1618182c6936f0ccc4db53838b5a1bd247ec5310a5a23f26bbcd71183a0eec6bb53818b020e6a9bfc35315e94df602c8f0ea6f7273c902887697bb2fa406180bf018e2f729bcc0cf019a2f429bbc0070002025a9bac5b10abd4db69b68d7aa6e7309c6238703189d479e8f3936ba6d62fc40648c5ea29710848a553719c9e13229b7c5030a0225da0e0c1c10bdd4cc6998936d019e2fc2819d03307294db69988cdea6bb4cd4617935d188d4dae05f80c317bd39c601e8e70a6d3002c002809a81bf037c08153678a4e1cfa9b2c5050a0625ea9b1c07706414d863518f14936f0cdc4db512d868644b29a4c25f26914d7e1e38db89bef141c6fb5335a66a37041dd8dd0a6bb0ee461b533587820f1c6da4879a66a22fa437c57f0c4d21ae43c886f047221aa43cc23d046a21e29adce7307263ab42c08292a6b315d42bc828ea6af03345ef53558aee0e629a9c899010628b2819c03320654d465ed8c1b019a309213dc34104f54d3e0818bd6a2af155c8ab534d8c1618441cd4849810621229a5c5050a0e219a82ac57f20a9450e2a99142a6670a0c99953498d663be29a3d1270c4d02c600180010161458e1a09162a68b1db473f53439b92376c1e08c3ca68315f41c9514b8afa452a99fc30d06060a5299ed17b10e54cee028903ca2631e140b2484d810a0204426427d84fa44c299cc5810d9140ce1a0802d006240ca99bc315060e0a528fec05300aa47f299ac23d116d4cbe992932ea66739cc14284aea663030c0638c3ca65f248c11a890ea65b322c0e68d50a65711744b44a538a0a140c2808a52a65335bc60f813319f14c9e6958c1f025a33e2992c23d04722422991ccd3184e02f4648513f800e44fa941c6ab250548ce28f923296eb021c2fb8b74a643147c75c873aa50f1a7494350fb8af643ec30f531f871212a298ec32105460892901cee3021e480a98dc5830d9549ae005800524d54c66988923aa62f0a6c65f530d85724c32150c34f054138460258e10a62b008477e51bb800646ea989c003000202ca988c00b001202c2987c6190d6a1ce2986c0e126171a4413353098af61b428c7c347231d2d762908347011e2d72983c0591c994c160ae828b03d94c0e0528af884af095c34b9286914f03ac45353018a7a3cba97fcf730046002408352fd867e4af61ad92bca5f70cfc8a352f9864a09c297bc02f03d9269e1928327134d4bd618e84fca5e7121c27e52f18dba121c26452ef8dba1b8486d52ed8912039c18c84fca5d716b476b52e981de43fa3dec1b5065a1ef285ac61521691cce1988732a5cf156c79847618ec2)) (q (ReplayFast.packedGroup 6 0x2ecc3ad86d50e3a25c25a1d04107cd2c664ba846f13251bee0128b7f0ace16642db84e709ea3ac42548bbb0df616ec40d88190fa620dc5cf8047162a421458f483b8dfa20ec5d9429d96821b54189831916d60b1414e894e90772ea45dc86ff0b3216dc39680b90c6a07e42d58bc3103220ec59a85670b7619543308b4313762cc241dc6ff0b6e20ec78c85670ac62c625e1c63b1cba2cfa5d4cb1d0c9626625b2c02f20e12c7637e8bb28fdf1bfc37c8bc28dfb207c2bc84e709ea2c743f78af709522dfc5dd8b65162a41cc5b386fd13392d962498988963b15e4396872b177a16842af4af78e561ca4145922f0d911fbe2bc872d0e561fba41cc4071601207e2db89748fdf172c2af45b7876a16dc41c881f1ce61fba40fc3b5107216dc40f90830fdd2b4e27c84e7084e4644212481f907216dc3f78af7103e41cc14588390b6e0ed439285a1163a106c56987190bb92c765b28b9295ef207c2bc83b515ee17742ed859f15a646448b781df163a41f43404b65955e0efc5d34b1d907216dc3f74ad389f2139c5698ba3084e19cc2164af7907216dc57b928b0fdd2bde27384f516392b4e18e84f90616139c30a842b0cf207ca40fcad3107216dc40f8b9495a720e455785b707822e4a438c5fb1ce516de1da85b718c520760fe89288bf713e427391950a9e10aa2dbcc6118ee0ed41e485b70bf62dfc37f84ef09ce1cb427c831f0b0a4bac5de47038dee1c0c37d8b65171e2e222fdc39d16fe2e8c2c287251ce6071431085890b520fe440e8bb90e4a16247d1803d1ce60fe45d181c510362064410863b10e2178432185fa90e30e744388ba9232a2bda438d19b176d20765698b450bc2190c40e887096332e0c4dd8b4a8b6f31dc1ce83b50e5a13e418f84ef09ce15842b185b70c424bac5698b7f06260c64945908316320a1435f82c516ce2ef414e895098f3206c2de4c7798c20f1c1da8c63a6762aba630cbb318b715e45b94be18e5a16a45f08baf8ce218d25d6c01520091886396872b26e907ae39687290c42187c0f583f9151a00648ce4b9f877215b25c7c72b0e52316a5a9cb9d0df62e7a57bcb531f3613445d68b8f21362bda58cc5630aca2f245d7919b17390e062b3872b0e520a142c186d12636123c37b83811c523b82575caeb103220dc2c28591007a067c14c8a8703f21cb427c831f09de139c41a8b191e4204445b0915125d62d3a62dc28526352f86396831d062616a484d82250c7d2e2e7488ecc96e71cb439592ac96e300ac0ef86f2937719dc4dd4afb8e5a13e418f84ef09ce2e2c9758b768f370f043cd80bd00a62bea59ec13316292b66203837e95a72cf459a8b3923362d0a4ddc72d0e52078431048718ac6190c2de481f97660f0455747ef955e2e4c1dd8b7e8f7f1c2c37f8b728f3b1cb42d4863e8eb71c0c5b347258e5a1cac2c2855e887b1cb421e8b3316ca16447cb8f3d16e219048ad443d8e5a13e4395831f09de139c21e92eb0abe16242d48725170e2e2c3818e9c8e4b159c7cb85c10e062f3231ecbc71f2e2e0a21ec57f0b0610f42c88b43168e19647e3443d9f1a285c5e444398b1e164459c4155a10611a4847406b8b3a3a0431e875a803f11b4336809d0f7e007c4d88be0808701246d1401f8f7e41ac236809d0cd211bc3208fc1003e010c0258f8300d610e46508c851936163c2b385bf02aa206221cc563013a01ac64185910b7e206464e815580963d5c001806880d7012c7c184388087007c2378fc108da02743df8ad30cda19a4320804318be10e401383970b0201ac2b08caf19423214382858f103e3e6a035cfc10872009c1cb85811ce6158c0aa8c771aae3e6c0358c7e887332741dc8c9882ab158c7e081c9087232042c88f9b0f3a1e443ad8155192910e62c783b91932055601383970b02320c6558f9b00d71c1440f404388da027423784470c82010c2b4806b0b2201042df8c63103607243c8815480d715a46428c810392163c8228154808711b42378641008632146318c7d008239cc2b38c9a808719042b180431902316c020c04100d5010e62f85630c82010c641806b83f6368a00fc46f1f8211b404e87bf15a619a432087ef18c201ac63c8c7b0b1e027422385690b7e206c40c87d30f2220dc392815503922b646318043074210e421e8871003e0e0483c8e7690e3013c7c18c9a82ab26ec4388183030a1d6c1f78511065e006c0aa840a98f331846508c7903922442035c04f193a0ee40358c98991b072463d4c61809e40f2569c67117b226c6237806c8fdf013c1108fac8f7f11b404e867119161fbc236809d0cda19a423784470c5619044d88ad318c20274061858f007e32a464185631f0a368c40c8235106e1efc2a54c6188da19b404e8ca695a70f0465349b188da0274336846f136232742d48fbf0756001c0008ea3194e0f1c29c8c9915aa2b4c1ca8397093e275e2c0912693631fbc236809d0cda19a42378641018626c4650909b18c526c603089b121364daa4d8c0c31902327c62d803d0ac6368c0fc8235047202dc0ba89b08fdf11b404e846f1ca232742368671013a322c237846d0ce219a4336809d0c8231841e0858f00c2111c31580c30fde158c2df8819106e45443df823d046a4dac2378221016e05d44eb47ef9e4e318a3dfc5330b7e20644dd88710e4a0fbc28892bb027e) (ReplayFast.packedGroup 6 0x3c2b1804717721cb42d4863f0c6a07e432083810b6e2cfc0c8c03d1b45011e00a8ba7008e2ee439685a9175d011e00a8ba70e5a0c2c1898729177216a431a803908de07da00ac37f16ae2e9c1bf804703220fec2c5800f0c862abc1be87d307f2003c2b1801d0b6e2d9c2df88190c7600545c485830c422bec2cd8b34802b16dc00a919d1776160c2cc43f9974e003c1bf804716ce1a5c2da87290e121cc438f899a86fb162c32185630b6e410a023c19107f6162c00786430ac616dc1fc881b10321f4c31d8b57008e0e042028aa3157a0df42b68a8d087a2a52202c0470fa6003c2b185b7080a3b1c59a8b4706fa15b45638b09087b077c6eb4405801e1f4c02385b7080a158c5a3843d03f22a1a023c72b0e52160c1458046887b2e24582837d00ae3d4456e44058e521cc44cf43f9801e158c2db85bb0dee2e3c00785b707f21c145e78f850eb62d1a1fcc6f7171e16d43f7419187f6162c00786430ac600742db8b77169e2a9c1fc81910fa6206c7c285bb16721bdc3ad8b8f16a506462db837d159e077c3508191173a0a0c2b68b1087f300542c586430ac616dc18583191e7a206c3e9837d233a2b3c1fc81df013a491c0c843fb803a00645c9437f974e063c00c837f16fd0e0627784f51f390dfe1bf85b70b6a3e5c40d87d3174e162c00786430c56139c27a856b1fba2a5414584a9046217c433e898286ff2abc2db8f971032209440d87d3174e063c2c5800f0c8617842b1801d0e4200548ce83fb080a030c4cc862f0aa22c640fc81fd0a5e110423f8aa9150a20020c7c01d1725003e00e800f172e464456789bb169e063c5538025017e07ae4148af2831f464456789bb01922d3a007cc5b001e2efc8c889bb15ae2d6406480191565003e396872b001e16a42af857f176d00e67288be0801f003c4dd8bb680330f5499d400f831e00640f58b5b007238a400741eb83d62f1c8c8905515b6032455c41eb8b6e3e5c40d87d3176e003e2db90f110de003c8cf418f803a16dc18e831317062e1c5a5857f0c422bec59a82270e0607f44208925007a0f5455140198b6e1cb427c831f09de139c0c780390c7a3e5c8c8857f15b618849758019168a10f45e683810f1e2f2a01cc5b716be162c01c418f98b616dc39684f9063e13bc273818f16b646442bf8ac90c424bac00c8b3116c21bfc4ce871507021c720c7cbb910361f4c2b385b70c9e063c4b783d5176e15fc37e81eb07f200541bf418f8e56063c2d690db176d063e4b9831d0e560c2c277831309ea2aa42d88e3100ba188486d818f076607cc5738119099925ce18e8313044e3d8c59f486f8e5a1ca443749718e5a0c741898635017216ac112483b8dee1fbc3808b8f16d520e637b8b410e0a1c2c5a38b8f16651bf6396872925b1068639687290afe0784313401d8b6e25d40d0801d073a0f820d0c1a1003a15e45bd872d0e56157c2cf8431170d12e62cf855e8343007456981a109720ffc4be41f786ee17020d0c01d174e007456981f70b06068437b86fd0e5a1cac3948bb71766187c41bc5c70abd1bf627c84ef09ce13d479c86fb976e464458041f783ee03a4917801d073a16dc37d85b507c225ac2498bba8df707dc074922f003a2b4c2db86fd0df6124c4b58bb70e5a1cac39491910afe2b5c2af85c90c3d1bf6074830b09ce01fc200815d12ee03b442e41f789ce13d458a828b095207da37dcbc923222b720fbc1f70971152e0ef812a897300745d3437d80322b620fbcb15003a2b4c396872903ee0ffc200837d0af22edc8c8861f0cce10c456d437d88020ffc14585b70972152c4b5837d00da1bec5658add15ae1c248128eee8df746445b68ab502623cdc591454b805e00741ce83e50a964a14081454b880200bc033804b02ae10cc56144b9851600741ce85b70e522d94141857f179220ec37d83e483ef0074569897c8343160c57b4047850a48bc368401d8dfa16dc02381a1003a2c745bf8b670e122ef454485650b1e1a5c1ce872b0e4213bc27a8a17103620643e9863b106e2e7c25c8b15155e07dc59f871f1d8907de0248f6b03ee152c58f8299096a26f22e0cf1f12cd007658e801d0ace2dfa00ec1a10b82206c3e9801c8973163c00a8f49026245441bf847d0a660fbc28484b8803b16dc185831316fe2d9c5dd858305162c5400e837f0b322d5c1bb836912cd166627c84ef09ce13d44dd85988b83163c2db87290b7e17043e8c741133d1d6e39585af05621bb20d0c0470dfa0e742db872b09de139c27a8bb316fe2ef42c7897309522eec3ad883903422c545b285530dd63bfc37641a1873a1cac27a84ef1d8a2cfc024856d09261f4431d88370a9612d47d586ef17720a640d0862d14c920e63ad8973177613d427384a916fe2ecc2b385b70dee20e458a856d0fa6206c2dd86550cc22edc4dd8b5690732ecc2db872916ca15fc5db86550e62293437d83e68eb725cc5dd8b7f176616dc3ad883912e22c524b9c70f171d25c62db84e70e5213d4145828309522eec41dc97312d61a7c49a48398c8246ba3adc64116fe2ecc2b385b709ce13d41f38eb109522eec37d8b150ada1f4c40d87050b751bee0128283250a041a023c6fd073a20ec3208047103e2ecc37d83e68b332edc8188838808f20ec32085990dfa0e742db8b7f17661d6c2b385bb103220dc0238b1f1686)))) (q (q (q (ReplayFast.packedGroup 6 0x1502422c00f03dd2106076920690770ccc5ba4839801e0c74185824503dd209605392ba89a30914268481f826633ba3cdc5070f351c9619c8724903b096c5eb480188ce29223f8c3c118591fbe90f80ed21491f7677885410fce203a3ecc7e51de11f569a2880a8fa70d2471947bf86ce415a3cec3290a821fc490f46a781de1a9a3cdc5410fe2122a3c7c7850a8112c628e84b08eb70d649cd472585ce0dda390c11117491c2607581368e070d6498146fd8c22438a37dc3490c261ce233fc349217d198e0a890cb092d196e9bf810f2499081616c8b3a815708cc0da80ab0409112e22590e48c9f184c87a46438c263f3a31ec34b02b91886170902085230ce414845fb8a4628e2148c25b05c20a422f0c25b05c20d6c16145b78ba61a122dad2bb0fda1de22cdc0ed174116660878cc08adb1134651456b973205e22b2c2451c59154629c84c88a9f1b4438f42a9855235e22a5c539099513461ae8eda8973146423fc5390a8d114625b8c72887b0ee46b941c7838e32a221ccd73077635e2202c5230e750fee2a184fc87f30f1c8ff4381848e41221bfc18106fb0ce482f431f804245da154cd81096e34aa0f5c2a91f6906862a985590c4505f607780eb10bd055649c80ed10a901be2ed91f91da5011e01387cc808712ac86684ac808338cc871851902f9005628c92b0801f00540078ba6803b1b84264400f803a003c94580430d7e0a145b387250b6e011c00e828b001e4a2c1428b67008239ca023c383149e1c043858bbd0b422eca021c00f251600741428b670516420c020c3db167a2aba01fc705007d00760078ba3003a16145b284e709ea12b40aa908f231e106c20c831d061642040f9403f8caa3e4200ec00f003a420c1ec8bb3001e007484183d916ce010c38f899c803b2d9c007881f079a0f641ed830b25160c6414880f70e4a007401f854f1766010c0208aae80871c245dd40418b5e04c45dd8b93167e2b5458f85650f3500fe007881f07b22ecc007881f07b61c9400e85af0b4e0f342c485b7008200fc50b8bba807f206431d803f16722e6c89d8b4e807f206431d800f0b6e00fc5af8b31087e2baa01fc819007e18ec5dc84d1167d010655e8aa7153a2ae454d87090092210200ec00f103e0f649458e8b17661efc4ce4015801e00545db8047232a03345ab401987a23f9a00ac447001e1c942c285f1003a006418f80151566195c0218041154d010e54e831d062618842d48a9b0cfe2ae4113881c8083003c5d185f1063a0c2c00c81f30b6e1614392801d063e005455986570ac60104038839d00de2a6c0d080430b4e07e455f87dd0fb22a5a037c01d002a003c2c2872d0e563b940374041953a2acc396872b1522010454d85b11dca07ac5534015802a17c400c831f088e40ac1fc4015802a40ac0f54015802a0dfa18fc00f003a1c9462d859f03420a761ee806c83d710cc2188b0280330074223800f0e4a21c400c83dd18b6167c0d0caa700df10c455c4019888e13bc2738547001e4a2c22385fb211e01bc00c818f8d7e1c7a00cc00f088e17ec0c7865b0031063e223800f0be21c940c785a70cf5063e00784470bf6423c037854f251613e427784e709ea3a2c2a381a1031e100c58041a18f7e20ec5e2418f88a6295a00ec5f1088e003c39285850b6e1cb427c831f09de139c030801d0c82063c438854f0bf6172484783e900de188497580cb15ae2b1c56f8e711595063e00787250b6e063c2e48974831f111c342401d803a033c5ab401d80c2111c007872510e2063c32381a107d216a400e41a18b3e2ee20c7c00f088e17ec847806f10e2063c392858509de139c0d085cb0a8e00620d0c0610e5a13e418f84ef09ce0fa431092eb053a2f120c7c44709de139c2a3865708a6263a037c00f0b0a00cc27384f500dd007632b8647178100663948a7f14e61d0c228400f831e007462d801900c2003c22383eb1ca1007600e818f18b6006400785b7034207ac32b856306fa2d2c59a803d032221140fc879d170d0df6007801d0b6e00640c78c5b034207ac32b8bad0fa6206c7c28b3e83d7033c5ac41a18342063c62d8019001e111c56980c501962bfc5b88ad68343007400c800f088e2b4c2db872d0cae158c0d08b351f0a064440c81f90c7607ac2018acd20622dc42a98aef1d8e18fc5c341a18b6e006400e800f0cae2eb43e9881b1f0a063c62d88390a9100765db81eb031e316c00c800f088e2b4c2db872b232215fc0d086fd10de436c31085a9003a100456b8adb15922b1c2b387d4803b063c2bf8621001e111c56981a118b6006400e85b717020df457d8b4b166a1c0c01e884083d70064030818f18b6003c22383eb001e111c56985b712d10066007801d003215e462d8aa703d60dfe5cd902b07f507ae396872b0971006600e8019154e2e5401281eb159e019c00e8381172e013c21c840483d70dfc0f54405801e195c00e8efb16ed07ae007801d16ee2e540128b4f209a2ce433181ea87f710d457943f98d0a25c21c0c01d16ee003c2238ad30b6e46440d086fd159e2d3c32088ed0fa6206c05f8af307023c9c7cb8b9a870310e477d437f801e111c569854a86fb1cb43958b83170e15fc0fbc5a90abd011e27c84ef09ce13d437d4019955e00560128fcc801f063c6308ba7001e063c00c8aae801f00745c98015174e) (ReplayFast.packedGroup 6 0x30b466c80c31ae13c8e2908e009e4300c47f490d5179d3c7e55a90e29e33452c5e74eff8912045c0798fec95730d2c2938ab90c7a00c4541839b0afa2f3a77dc2450c413be629c8f2e9ddf1aa47c7419f8a2a12043c9819f0d6e07a2770c3ab075a154c00083969db70e5c4c54ec780b60eba762cead21224e72691c5150a8e13ac35b923324fa348c2564e9d8b5a0a5a745d0290c793a061c993410b021cda150c11105412fa65f485469cef1a7401e47638eb21d8c738d0e706d538e612d91de8ff714642a347f38ff61fca716d39723920d2c0bc4b358a2e2cd253ac32914e9135629e90c289370ce477544998932135424d48d58152029c46a4e0382ae4bdc0834a3b9476380c714c74b0ea22a02701ca3b1c06291a70dc1d704f9381651b816e9c071d0c5224df784b6426414a4437836e0c1413081ef086e2f72252c40f094a3a1a6eec6050abd375e2e9846b07d527d616982d513e9370e02b8ee89b47146439f4d8180524b140814d5788324d023f4c6150ac90cd611a81b522561fa419a4d5585ce4bec0824a4b94961d1c5284d33837a01f2682c02f059527e60db822e91370c3470d4883910603ac077889a9107220c07689f89a072b644cc4caf8af617942af4045808a3cfa15ec2bd0e7532ae8828106994314e41d94c9f8cea438a64dc3450d9d325629c8b48966714545994c8586ca2e0a4c8c4811e5e26442654c7f80220c8263ece3126e131de19f902298c71a0c2f1868498c3062c8cc42bb85760ad41904c5b84c243da0b6c05302da4c622c2c58516c905b605a816d26c5315e36f8263058d302e28f86b72466182c2ff873b0e2a0c142e38ef90abd2ffe136929297d314ec0bc4be1890244925eec2471c312f3e1a59366825300140008128979b0abc15180e68e831d044b04bad9a0a04b46134b8185c62eb2561c4531701076600781d88a4b1494561414f8a1a053a5e5c1451c090fe61e183f890470c346aa4237846e208a5e4c00f20b52f1e0079038978b145423f4adf8a7a2b7a5e1c33b242925ce1ad8972952300a454841898ae2062255ac415156921161858844978318248804bbf87aa3f025dec27f02b204125ddc3612639066e17c819a977316bc8bc4bb786c241425d7c34726092eb61b0925c97534d0481942a1864a0a825d3c00f18ad0cd619a8fe097430b8c8eb4ae58ae62b9213ec00f04f92e7e3a6899897372e1c0af8ad10a022e6c3a6898925f626725cdcb9b170e057c568939713312e76131869492df118c233896e9737140c4be4b978696384c30e8095231e0a2c8094b9595520b225c7c48509552e260db90b4970f14144cf47ab846a1eaa5c1c72925b9190e1a4864296ff2dfc8e44b81846a02a46fb4b7f869606025bdc53118152dde1978ac096eb12348534b7186c20b325b6c6690cee08a23d5cadd014a1eaa5b5d1fb10192d86879854696bf07d433b81ec96b74b5c8364b5988fa00f25abc63f0cf52d4e119836a969f148c95b414d810205325a5c34327392d1e229885e8c7b149c31e4b4586160dda5a1c0a723992d060a5815f02f12cfe237916484e31a5c1384b3d8a2a151a598c1410a6e2cc259cc32106de07b259ac4690a8d2cce237854696630fbc83b4b23971a00540bc4b1b821a2c6a321c2470c852c7e18182c2963b13942f74b198b463e6258acbe917ba4de45f780c918b92c46042808310ed2c265848c0d1a6604cc6764b0996122ffc0988d02961304bc0968c24960b08ac8a7822492e338c44b84b03946e08aa580c0070002026257fc25b21b916d628a83831c7613cc25545338b6a2b02222c533089e0e7c2224afb87de11343b587e70ebe034c205844100c20de48c34af78aea38e2579c76f01ad2bbe7b282ec95d71a7424b4adf8912045c2664add8a623af256dc081247e4432331c2df174907a625691530951067e28c85390a8e48cc35b91272162430c018914c82cb49340b240f1868a1cea01ec50d01e2198a009c013007a460c0cf41d983b207a41904ad9a74e267a56bc0710052380a56ac55905c6096c2ad855320a110a65d1905508512b4e1a49169223e38cc567c6070abd2b362d38e330bc604222dfc01b0b7e3f7440d80ef205d2b2e02b83ac83ef178c0fb4ac99d9212743684ac78ba61c52561c3870122109a393c0a707de11343934abf8a723e9a55ec5312262150255cc02d22960e6c2c0873e956b179403a83f69567079c3794aa7875e15641fb4a9f8cea3e8254eca9d19ca10cc6ea4a9d886210d466e4a9b85c63a2254cc02920e92a5e0138394952b406c16381a89523036c7cf4a85801e2a7c54c8a8522e62af2544c72d0e5215cc30f4a878b4a47a2542c00f1532072455a4a73801e0c7418581ed1eb621124f0c9e10c5a29a252bc72b0b421baa527c5530dd5053e076814e8d470d840db825b1c0e44240a493930d4600348fe92a4949b0c54183828c806700cc5d19049206d061e2ee85a1030e1762524ca4905ba0b644b14a4992660b7c49f415582fa05523ebc7d710e5285e0028f22937b28b43a88a5e88071a2496643ff937a100c65183ff1931100e20184071b7126f66ee8ca90802370a4ddc5f1131f0214778496986b625a24b9c2e11d1125c61ae82451c4525a61709064908b0c7442248ed801e07b2438cdfd26fd188619c862090df020c2cd485f8a5e)) (q (ReplayFast.packedGroup 6 0x4a0a828cb091882055c93f4807874a050c2638e4d0e3a17445b9880724f52aae0b88143067614fc9d292bd183a06dc1ae806d14962aac1908cc71d22099c2ad8e2122f9331e1ae81b721163adc0049050983b02e405b897500ca01b460e4c4198821d1c51382d31421310646a894f262e331a60ecc1d17de4e9c6204ddf9af6337c6ef93a78ca623529d2c53f048a02dc0368a4b17de23543a380a913cd292e0328a4aa737343461e812d1a81292e5258de0a6f34e1c4648541101237ec75f8add1241416682c9378a6ff3d4438e53799ea2476438e53758dca25a4744871d02423a5a9b8c1b7048a2f0c988c1ed18ae2d92201c6e5080502c698880b1020d4d9e90e8f7098af07cc2bf81ec88071c6438e85750da2156c20181ad18ad4d8e1ba886ea36b0d7419d87991d6e13447108df900b23b9472691bc83b30d7412281b706763adc3ed87991d22076470191b4a59f13d49678320a68b003483c807ca677121c967932ba37a157a98ecf51261646f298dc75906d54b9612c80eb25c94c6629f85c090df259c4378f1d239e415a53dc69725f121be4378ae1236528f651e87510ea61d2c53d51b3a632290e3a9874b14fd21be5219305148621bc842931894871d443a98a7d0e961d4c437908514fd21be4b387510ea629f43a5875326de297453f886f0d722bb45c685f1116246cc8e2486f8ea62834297874b14fe2974532936f08a6290c43788b094870c942978b8d21c61a5c2f882d901de1504405880d102a1ed43f287730eb24be488b813b05f203241b54a3d947a1d343a38a42947b28f43a18a3ea63329043a38a46a60b29043a68a44a607120480648d3814e02a446952f787c2009c1f448378c2a2f0441b867ca5bb1a0c34085c721b541fe271907ea4c71af493152d99e4a02828cfc5ad0b420fa25d4c3930b022ea2363c6c7233d4b5e24084c900b63cba95bc241047224a2958c3a300394ab60768a54a0b3063435e85d120b13d2687b8e0482133d2408451af8dc246ba952d08303e14a8e1a484e3090e1cec3678e32990b06dc6424a2b8ab6154c37086d10e29225e5158083112d493e0158efca39b051c9274fe59fca023400650d5a10643540fa508787d20f8c2bb839a942706ec0f949f5a5ce473431f49ef8c0e421c5e749e993de27d44f48a1293df27d44f752938242046400649ef85be0b644f749e985ba27a2943c2d7128949f629386e115a546568ca8fb8a4bb099c2ad81ae9c730b8c71c524d868e050c19091bd036e18fa825c4e32095491e1cd83e693eb0b5c4fa461b84b60b32304c61b0c12157a7f2cfe5001948fe8de91d883bb43140ee5231a04a02da917c63f0cf948561f98e46a3ff0b2c94583e6a3fb0a54387828ca3f7436c0fa4dbb80da00d26d9d2ef0fe31c54143871c84f3003c13c43f99b760fe43f88db2a3f33a1c01183e6a3b3172c2e8855e9c0b0d9470251d7890e13328e9d28b20a612a2259c20f0965473613391bca35f12049418f51233f0e3c80f4fe59dea3f928cec463265507660db83470286380c70c81ed02ba076427184cd0dca4c2a8cdce512136388a8cac08f230f008c31e5183820e0034044863ca2f3121c34a5177801612248534b97a04a2e5a83cc08920f11b3e30c86cea2e709845c1502780a2409a8b6c3f70aba15643765153836e091c0f65151a1b620e289dc9010e8e241a898c9050e86241a880c3db09511dd63ba813aa1e707ac7468f8f044d43c65c691230e2618cc34150e78012000408350e59fea1c72870c245036e2eba865ca6b0e9a29a285fcf8f0d012dc66528c97092631b2596c1a516e12a3e16c80eb23b10b6e16d8b2d250e1db417c8a8ea16302048e850999c3a06948ba50858692451a840c1a31c39124622984908c87384c32183490c222f740158b0320a541e6047800ca0ef4da431e5075869647548a38106a0e312147cb4f538d3a03bc7a9506b810a17dc0e7468f8d1e038c2464acf8c322b3a82fca330ea629a282dc5af0de941467108266a09b09140db833b0aca07b42bf8b65251612ba822cb011ded10b62a9819683bb4a2c21641d183a207741904df5810637d2746c72b1d19410e01781969f433e841cc503d8e9229a27e1cfc30249370e6e186828af3092419d8615036e40e4340868503de18cc2bc85da9d77092c75d4f9186763e42299c537014e14ca4ffc0eb01da27fa399c50b0d3e1cca81cc37d04920cec30a81b70fd24a7c342503788de16da581c365028a18541a081b7048e3f6c1c08161108a024c7c79109160537d66fa8ae2a067301406950318c2a025486b502f87c216b489e502b8706375a812c2471711406e1308a36a00b02548e94f9d848a3e727f6c63322793f860b086ea9fbb092c3924fcf94da1d1c5344fcd821a2af27e3c74314d53aee30a8eba9f8319dc8714fb592d24df44b94fa7a1b610da7d1c5270c9d3e86002848c9f3f0bc41644f9d85ce49527cdd2430ba61a147eb86830b4e436a7cbc0f524cd3e4612592bc9f1b0e1c8874f858b020e4a7c1c33f26413dae2e7868485231afc1484f6384c645b27abd2331816182c2ff8f518dc21b742af4f498bca38ca79fc07f01d218f279ec53d223a05ba79cc1bb0372429a790c5a11e3335c42eb4b2f86963c845978f190c793c9e79284ce8117022c048800c9ae315d42b98bce99b3) (ReplayFast.packedGroup 6 0x2b7c84a91bd0abe16cc1d1806d26d914a636e8738803b25bc047886f067614fc9208e0110de25bc047853f05ce0074294817b0902174c19d92bd028a14f41af86032562413441b46038016001496a8f3c8a5338044b7801d10de3aec2e982e706764af4047853f14562aac29481450a7a0d7c30188450cfa20dc31f85e92399180e301860f25de436c99d87150e561a3427e832103720fda41bc9f50cf9007643782e71c020cec4b792bd011e14fc00e85cd0b8e1c440bd833b028a14f41af933b1496133200ec2e7067641642ad8553145612048338471003a20da833c683003b16a400e853d02f5416652984710c2a19f431f8555037607cc0f78093032d414694f81f2a09b180c97792830e29404658e871e9f5b30f465180c91af53e6e19092cf261613327cbd2c502453b2e395860910893a968f98f25248d1ce6370870f0e712c761f08b1d07d1160e38e85830e3d25be4b7808f2001395e370826d0bb1383627b933a963b009c9c0496f90de092c19d835f26c625bc70680b9163a172c72b86dd20061ce656787389caf172c56984e3224a051438c8adf0d721aa484a923e9c1b21bc1258e0193321d1c4cf496f90de4d8c29e824b00da25bc88f80b9163a061c2ec87190b461ae426784c9023e380258ed11f0e3a3f5c3708f51159e2b4c0dd8b1c92df21bc125896e949741bc264496f92de14fc23b806d0a7e292c61e4e0186be051419d84e3259e075487a4cc7848a43a46634ddf848a06dc19d90c70ac934ae21781ec99f312041cd4c418aa6404260ed0e902f52e2627b92ce92e3426c4b84b658aae276e2ad85d8900305a40bd4521a0ce133a23cd1bf0991102684a930b0e3507760a38e5683b342840f840b180963eb2047c86f011e4bec5708b8d0a4e2ae4871927d0d522b4c30380b123b20e8c1f39195099d02c6437808f067602c495e8b8d0d5249f4871911f15c247548e7814303b206dc1ae8b0517064b3c1338ea501c213320ecc06d100214fc23c8c3d1af6378411d892e8163023c43790e30c0e149c5698b8d0d522b848ea92fb239e1ca40a1836f1d96079c31e90e701ba460c05891d9074647e2058c86f011e475497d90e303ce18f457091cf25fe05c412280b10a7e11e4400927a811f21bc0ec817104963e440ee85d308120df42908799011e4bbc38a84cf209643841d28ef6811f0d740db833b0aca07bc04793671dee015c8ff452186ba06dc125833b21163adc000921d074a0fa48ff8e0c881321bc0ec81dd1d76092c0b8840924920b9c4ed8f9a881321bc0ec81dd0ba6092c19d840906ee490c38f830f25de4a02204c86f03b205c405b81dd1d76174c1258aab0a422d745b28b89183a0f9c1bc8447170e4e1c464892f15ba02943c3878b0fca1d7c4be83ef25764aac2044c1d96ba148424083a507460f3425484ab250603d498b4b898ba60fa41d18a5296cb12042e98fb900ce014426792ef0e1e44043424aab8ba628ac4ed8a538d06318c31f49db888e201e529892f0f1e23220eec86f03b2092c0b8853f03ba0df41738fdd016e0c3c85a847100da2c54369c15726624ca20eec86f03b2092c0b8833b0a7e07747248377016e0c3c85a86d316ba01b455546d380da21bc0ec824b067607741bb830f216a294c8ce853f08e20d340b88e49016e2c540ab8b0913b6042c0328abd0da62fba0eec86f03b2092c7c881710a7e01b44038b5d03ba11c455580b706ba1e648cd84cf25de1616388868483bb2d742908095231e40140ee828b0b0a4e8a555c521090211c458a815709564334700480790de0764125806d1f2205c429f8807171211c48ce897500ca30f2403c2cf10de092c4038615231e42d48028b65037641cc2a9922e900f4674529880693b723bc4ed878f8a621e3c56e454f9fae153a403d38712ea15040328809101a37ec3b981390276201c56e810d1241201e46180ef1175076643781d91f3a48041738171100e02e45e090591f3a14fc23b896f274a3072403c86f03b205c49248f9d14a6114c403862126f1201e4378f9d05ce0dbc9ba9378880733e46b7812f1a55076643781d902e202548c78aab080621bc40380b701722f0419d92bd1bbe2c5497f8e831d8246bc88345838b063d42201c86f03b202548c78807155605c405b833b06de0dd42018c411bbf111c4378807170e4de2620c86f03b202548c78807155602e45e08171016e31042408b5d1d823e5c8d784ed25ae3f92620c86f03b202548c7880715560cec1ba836f02e202dc20181ab21ce4bfc725845320a12aae29f847712de2aaa403c33b26e1076629f847508a6050c437833b02e22aac40392bd1bbe06dc1ae8bc3236a4b3c6638e9103b2148462084cd099e13bc1d283211dee425482641d986ba05c40a1833b03b238846fc8267263a1b4436d91d90e29331e1ae833b1d6e13446638e211bf21b6c7724ddf90de201c229853f08ea05c405c80b71bbd3106240833b06da1c3c98f931c900f21bc229853f08ea05c4555833b048a0dbc1ba80b7080606ac4039345009a31029a2d2850a7e11d42298123188331046cb440382861b9420187190e3a2d7435591d9237a098498b8121074a3de298bc1bb001a0fd49a24807816e114c0a181ab20a23c9440383e907c617442e5839b0a424e9c004931d0e32425498b53a79c9639347009317a37a))) (q (q (ReplayFast.packedGroup 6 0x26de04282352451263e516852f0a06150440587e520ae21bc87185f1131e26e24b7c0ed13e1203e28187670ed61f94407840d09b6150241cc751139920de4e585f3139d20c690086bd0abd07061fa81c0901b3f2c403c021230d054e4db8152900306dc7cb473980223e9c9c94025804a1ce23f6cbab1bd11ce60118a4d23d91b9e5548fa5055e133a301c027073517564b889f500cd062e1d185cb031516ae3b887730fea203486f85408a5341e40ab90f6886f1b9c966418b8dc216ca02fce7316c607ba015cd710ba90076437853f003a00ac0c5805f0b56284c30a88390fd202341ae8245036e0cec0a28b03015e0c8421b92be80bf0074437818b0a5214fc02f817a8a5321bc015818b1786007429e81710a52180c39c452986ba3adc29484d08ddb463c04a93108b572f0c1ae824506763adc26885ab1d323b2c91b81b71fc605ec5dd8aef231d1b4e0db921d036e4d9c695416d8e52438c293816c805700ac00e8ae10d851b2e28e838f09550a8e66680c5183d076e3168a7c80d731640648bea805714fc015817b10de00745cf805f9f461b0a015c2a31fa621bc015801d06760d7c0b88377031601ac0b486cb03b6017a365c18b054600ac00e853f08e21a04301c6130d85017e19d835f06ee4afc02f860323763bf4365867d05963c0a365c60f218a1b2c5af83151dea0154166405f8d061a0498785730b921b2c02f90da80d7062c437833b05460d7c1bb8fd30056007487492bf00d6076c036406b90de0d7c29e816f023a43a40d4833b0546007495f83771fa600ac29f806b08e2076e0ed86c3933a1d0c4cf41db8e521bec90486c30d6209dc2e4916280d707143418681162a2e9c0ed816121b617242d1919d1eb6356466c89751aee01945f78c1700d630d2365c6e70dd23cd231bc6ed099d0a8e437824b031700745cf416d857a2b3a015c01d10de0cec01580b7237641340b88efd02da167c80592c082db21bc01580b72376413405c853f067605c44008efd1f5e14f40b682a30c42062c33481f31e0606ec0cb85530c7d062e05c8a530b4e062a151c53f10de0cec00e802b016e41348dd81711dfa20040b680b91f5e14f496a8f31031619a40f98ef500ae133a0c5c0b90d0a294c30785a909a633e41f2416d88e2426c26785a714a618da02fc263059900ae826886f0676017c7a3859f0056188431f81bb20a100ae02f859f1e8e41347e9801d10de0cec05c866d1e6218fc0dd81ef03e600ac94e80bb06be05b48f9902d099d05b6437835f0a7e0db4369817a8177211419d913306ed017e826886f067614fc05d835b183a02e41bb805f13a605b433488451556133c37482a7249905b682680bb0172017c437833b06b60ddc41882cf0a7e30747d192e721d2188400e868514a6183c2d386cb252e05b40ab8f2308a6201a0b6d13103da0c5416684530a624d94030810b16d6150202fc0bb017221bc29f833b209a30747d1835b06ee4b9c874862102da111c2388669108a062c41b896f074a017c2d582a32499062e42281f103e60c549268553032e2d74403416d8d0a2c54307914f03ee20dc4b7805e8177413400e886f0a7e02e479880bb13a605b48f2818b0cd207c482084ce83170cec920806d02f60db429e915902dd05b6437817123e6133a05dc53f0fda05ec82692e7017202ec334860f03ee2c541f4919d1eb605b205dc86f06be14f40b7811d0c06007429f904d06761fb492082ed1fa602e44228685226611c40dd8ef50c7e062c2d480bb03e11fb6973801d10de413405c862b02e23e8c5df86850c1e07dc898936507d246743f64bbf888e44c49b287ec93a72efc412c5a914a51fb62988541101237ec3f6882513a53cc670f85a71e61325e0418c96a0b30d6c74649d38a622b7475f89d2973f2e7c4ce504d90de092c05c503ba0761d343a18996a07726543a3899a9f2f068c7cb87d7064128ae0d28a2a8e7309140db833b0e713f4e00889151f4f17c48bd4f9784c606947d34b7794aa281c5bb88ac9e6b0a9c995459b8a0e166a663c3a30b42133a31cc4e11e6918de31b863898b7334405f8c8e95bf140c5cd88c095573f4c81d8fb88bbf155c2ef40c399a235b40618c2494571ba41644a13a46205ea376c4870dd901a624089f512e201a24fac027004612aa31cca130c7125c60268051218525be0908836836306c42654837a1d205ec08cd07902ae046462d468d911a27f4041814f11190fe67928b011f2d023e20d81f0803b21bc29f808f003a0fe40bd452982de18cc74c43f9867606dc12292bd1f3a0d740a292cf0a7a0fe434687990a52133475d92ef0e73159492781ee8d1b14f41ae84d118fa05ba294c79912e2132a1fcc33b036e3e741ae8145259e14f41228cc70f32133426586e122fa37e43cb931d03de00140cb416d87f225d200ec08f10de0cec29f896f2482007488f896f10de0cec173852902da193c30986fb09c6138494086a90e2613240dd855f0b5219f20b6c86f06760074294896f257a2b8429f845308ea05b4389873b09c6138482584c920de0f5c3cc936c82db21bc19d801d0a520b9c88f872912de4af438a86a90d1a02dc96a91bb028a0d7c84a816d237a2e0c267855f07523bd2346c01d10de0cec29487150d5202e4570853f08ea114c4b792bd03560b9c88f808f02f621bc19d814506be) (ReplayFast.packedGroup 6 0x1504405876d16ee254c3464b5f96be184c871900096bf007447e898d18162e545af4c0b803a302c47e85031f2223fc61ac4530a8123fe47f88c8981723f48988c0b172a29b2605d13111fa3f1c5cac503089215044048b639bf64aa24ffc1151c092296170901c910f0bcc56042f793fe221c07788a4827f04fc23e921f029e03b417b4adb837a33e2193c327064a26aa476c341036e23b45e54a0b83ba041a501ce7f19b2053c3e789c4939f481c90280ed133e0ff697d898885ef125417b83fc92a703bc79d487794064bec505483b8cd6438a41cc111021e239223ad2331816182c2ff8ff4840b1c7416382c50b8e06b200ec97d0892081400e899902f71d4c4b3401d82f620e441d82050a7e11d400e817125f602743b78085194512ce874811f25fa0b94259476f8a061dba41dc2051c0120e6102817b003a05c45648839182d14be2638714840b21dc41d820521c617c42978085119b140c3ee4205840a415a43bc2052631217e4dc874b139d08160bd8171040a21a441cc5031cfe1db4405885e840b05ec102824902e200742818877162214bc2cd89c5119a273c72d937b10720df43bf877d135e26ac3f387b7222e1cc4144487590ea399c2cd89c28edf2c4443b876f13892336394853d028a147c5b190f50bfe45da41cc2e5257a0c148ef480f8afa16049cf417b919214fc0bd817e89bb20e44dc417b8a7e137446692fb02f648444a1898908af1a9c4aa417b89ba233422b845d003a14fc97e823102f6438c2f8891f010a26644078b42919b115c70044dd973e115e102853f04921374466845725f60cfc0bd8e4921c6448c878860b0ce61b845ca847088af14fc102824909ba2334298801d123e255475f83570f0e1f9489580850a62140c4a98ebf021a1e2c22b89750ba62b6a26ec20504923f4c361883b09ba117429885030a8223fe4048dfb27211376042853f02f6438c2ff860b0be22e3419f8e490e5209241ae845d0a62140c17090f3062a06f447f854110161f943fa899d1286262426e840c91ff09241ae8eb9186a18cc37482cd1c1e08a2466ce93257917e646685f911fd33e61b08eea986b1f3c7c181a505d921b6042886c95ab18cc56a4801801e20025bdc327139d2d7e475874b120d2bee98287510ea629f257bc8990ea222ca26ec4dd1ea51a9e29886a695e33b3c73f89aa902b04341ab881495df06dc8a9939318ae003c8794567993a31bc63d8c83194e32642ce83b90acd2b7e4f3874713c52b6e0538afa840b0814497474393ca1d344f1433593ca1d0c4f34205866a081456d85030a0e228a56dc17115bd295622e80830edf03b42cd814f09b613643bf877d0fce1fdc2068b5f092d0cd600e876f13820cd41028453036a08d43c788f702e2228c6e588f90efa1db42f887f7101643d49cf85410a3e1a5c26c8a55255a125a564c9cb0e9a27323b7c83b08ba14bc3b7483b803a247a19ac97d003a081429f833515922b6c89d8aef10762bdc5788171116120ee0da883b11f22d4e2fc8a7e95df273c57889ca95b72dec4e7874713950cd61028adb16a62bbc61a833502e2241a61ac20515b62d4c577833511692bbe00e8aef11a12d4e00e845302962c4466c876d101614bc4504adb803a30d4229820506b22b6c7e68b7b135d2b6e1ac8b5315b6042c22b897499b32b8c73f89ce986b2dec72d4c1d821a0b5c0b24c1791621d344594bbf941a1d345074b5f8be22d7a5d3c15f20012af633a871c88af115c55e4b9587463a942674b6b85ca1c725b1c33f0e5214f41af814509021f3c28f8e330e7613f42ff83f700f201ec874909696bf1a5c9cf4b538dca0b949214af782e222d2577c17110ed2126042884895b71b941728b951ef117b62f683f6919f17cc2fb88ce836306c42644ad58b921a0a384c2dd0e112b2611a823b139517b62f683208ddb0d1c3764aab89024a8a526c14725d91b9e11f906a83571b9c0d54a3d9cae1772144c32f25c909e6144827889370d6c24d4a35947a28d2509d1b31d650ad615a930693e300744c649df8dbe3d8a4e9c3d11fdd26f63868af69377091492a49b786c22b522dfc5811591159e2b385be80df167c037498f908a44ca47cc33315b51a8e1a086a29143141c2a0486f86a20d4c46c481786560ca4450481581d6205a102c453040908ce1a291130e75081611988150e9608144f3481593b208ce119886f0e962054530898f120d20563a98751102a23e440a89b71eae4dbc3c749b7931e297247cc98f1379205647b89051202140c7ab88f910be0d4440588150eda1d64910884f23aa473c46e88d105b20c945a9486f90de28b44c7c5030f1d21be4758233931e08143a589e7131e1d2c102835114c221bc4e78327046626ec50882d906d61f243b589b693771d2c1a8853f147609a44dd82d5136e45fc59d49bb942238e45134205931e1d443a9820513ba27944f185030a5e3d5c4ef854110161db43f2922110fa21bc87189bb134508164c7875306a2274c4de8a5d0a5e3d5c52a936f0a82202c40a876d0eb24884451886f23aa270410289fc93a7263c82b852710de438c2f889d31472140c29789f1064e06d411980850ec226da4f8c351135608e42a082d9064a4c6c40a49d3907226dc04287d90ecd1dbe2a0876f136d1e76458879d14c9263e516886f131e291c4ec83351371)) (q (ReplayFast.packedGroup 6 0x1cec2f88277064206cc229852d182e2b2447c8081047e166c4c14adf9b8e12dc69e40f9931a03e456f801d17af4e5c3614b9b87d24bdc41448f9982e23e45644adf81f205c44f88c171c722b2231bc637099503e613483350a7e263400e80f903010e46240839081f30d9477f80f9146e49bc79e481f8aae154c37a4531903e303a1afc00f03a22f5a19ac335125e2e6c298835f1d792a56834855e934318b44804335866a232243dc6810d06171c894478585c64b0a3a9c35f25511d0e60589d886bf1e145a34345952a178219ac34513a20cd41a2813f0e8617ec56f4335868a1d4c4e8813f272e0cd49cb835f02e2395c43d89a11c73141c71c4e5782e20d7c282887d134638e6886876d10162d1a3a9c3450ea62762349c55b251d099e34982669c532b8409f4345868a250a712d397027d36962e791ac9aef11ac7b54d71a50e258a695cea10e390d161a28d2b02e221a2579c45301522bcc5a34d2b8ea6259a66cd02f0e2930d636b8a26868b1d4c09f8ac3186a0d1457085fb23922b2261acac31c021b0c4b3835f123d284611a8a1086bf0d7c7ee4c0b8e96279a5bdc9c70dae26ba521c34516f51d463a889e48f7f008478a475394861d4c1b387bf15f62dfe37e813e96f7472457d4a438ea638a2508c1b511f1283636f929a86570cac5bd47538ea61d2c5088a0d148628e651c8523027d28466058a11027e0d9c29f8b7e981704fc2fd8f1c90e30d4c4384bcf860a3fda5dfd38b18792eee018839696ef46049c04b5f80b6049258fcda51a2e04cc6254af181b63b9a568c5a70abd298e09486cc8fb3000408046c1a6821f6230cc6190d822f3a52ac0ed0a1a47c2509c5e91dc91d1e3a383ae93f70c1458f49f383423bca4e7c2e104b64d642eb920d0b4225ca4d9cd711da526b624081e8934b0024000934e92ff06fc71247b18f623c5a32dc2df0cb523f6186831504be2c12470c47d1ced23362e68f8e913b092c39c81b706ba0cec5779059208a1f6c5dd863322a1221628a84ac90ef1734307868490eb4c4c7d848618d6244523cec79d075520269a08e9f0d091f7688a8e32810f14442fb80871cfe42ac22547d9a11e07d213dc27b25011f561a486190aea1cfa3d5c2f119f20bba3cecacb0e8d1dbe74891828e9b06dc1b091728e8f16a435cce51045119fe1f585a307c5150616987ab1d9d149e088810f11c1140e26d888501de227226dc0eb01da27ea09fc13f12f912468ed84da88b702044d64449837a003209fc01d027e116c3a983670a7e417c57d8a130892149c1a58b8d1472451c34b8a0d15e22992224c52d06ce14fc50987530a0622c42488a0d0f9e11243ce44918a5a11243cd445d85b20c941b5445b8922116c22e9105171a1a5c87185f10a4e19fc281801d131a14b453185030fca1fd4778807f0c7a03a487f80851389117622d849121c617c4293867f027e1d441b3801d14d61374042845d0a5a2332248c7bf027d116e78e813f803a124409f845b0a82149c1a58b8d20be2bec51c91470d2e1f744f98af1145d1506248813f2365116e82b813f91fa05c400e84910e8e140c09f86b925f61d3422d8861162214b42a0876f101617dc3ec474da5f62184431852d0a0611742a087d510e91ae628190cb1592305c2968b5f1cfd04fe248874711fa140c4f8852d027e116c3a6854110161db44ce89cf10d104fe4f8852d06be140c09f86f710120b9c35c8aed0e4a078414980e908ba1504405876d240e218a404c52d10c611742818a550f3621da09fc9f10a5a140c22e85411012202c3b687f5182e3b3c09f8bbf0f9e29923a3c8fd02e21244281801d20763f3c296845d0a82202c3b689cf0e8d23f6248801d1c024004293834b171a1a5c4c688fd15f629048a38a390fbb116c3ee48fd88ba0074700898d171a1a5c47e85030a82202c3fa8b9f23aa4bec281898925d2250a3eeca3112a627da3d5c0eb24951d1e458874711691a368db815c892312444bf87ab02e21a3429f91d50b811a3600e868d092225fc3d581712222140c4c68ad121c62e3488285f10d2e1f744d289b315e311744a94ad192fe1eac0b893188f571a34248897f0f562b42501c6e30e3923fe162826102491eae00e898d11fa1eac22e850311a323fc2a047ab867a0b94724845d0a0615044048dfb11a2021446487ab125d234646890f9134525fe34684912002415c5018b770a0625fc296845d0a82202c3b68af110d12dde1af86b905ce2bb439286750e3d25fe97d801d10c3140c4308a5512fd280e00e898d0a5a2c445018cd910d1280e2818b5e89b70d1435c8aed05c6096c92244918d1a0074361849109b605c488884dd21c617c428187dd88ba02143ee44db803a263422e850311fa15044048dfb25522322248c01d0d1a1b0c26d8b11092221a4296850314062d7e3b6880b08ba1502248c8690a5a140c2488af094c7202c61a44db8a0628cc4e388af010e39fc3bf876d08ba29543f3880b14c6150428f84db216e43d237dc30706ed1a365bb8b5f0df61a5c8ed9085239e1a344f84b958d3e4ba25afc01d16be2ddc98c817106be26347ee886908ba14b42818541172a202c19b90c0972b14b43cd894096ef27c4361867f0a3e1bec34b861321c62ddc44c8a3101da112479d4b778d8619fc28f861321c6140c4348a5513111a36281845d0a5a) (q (ReplayFast.packedGroup 6 0x204e08f81789023045470744b3889612ca405c5f10c1e004419647ed836e4b6c70c47cb9f1e406411547bb8196303a3c7c5731f791dee395872d0abd1d8e194877b24411d4e3a88851010a21723a8c0810106244a3a1c51915a51d0618190348e7b0eac85c85a30e391c163f6869710262eac6f546c38836424235cc01d122d1a9e5df86a71bb60f146e046a787924d7a34dcc1b1ada032c6434699818a3322324c2970d7116ae00e89a68a8300744af453f8186031c0678bea8a5b14b44c3869b127114b634c869d1281148e33390508a0f427c2af4505a6ba255a280c6df173913763828dea89672a04522874914f912664cf848b8e8a259a225c44b0e8a1d02225c9970e9e259217fc455010a17dc284844b16621fac17f87ad0dcd0c063a4890082270504198872304b20c04089435184720d446fe90f888cf00744c94463836e0d044768c6103d9115e0418a5e87fb0d9408a81a51c3a406c16640e78482266201ec03d022a039c702433d812a2e5c30e8564865b06dc1b08e8d1f1e091c0db83611d1a358c0d2880121b607ba0bdc34720f23862054c0a911ad04fe3248b4281f3090411e89c2807b09844ff401d81f2250c01e817b003904d616c8762807b00f40b888c9003a119c19e832d027e31dc01e8b8d0d2e0ff428080ef0d4e254c2d5878f12aa263449782e5111e28ac4ba810b02690ff619e83fd0659007600e8998807b0cf401e813f15c2247a01ec33d067e04fc291873b0d2e1cf42f8832d25f62e9c00e8869131223248868a1116b21df43b6892f131a00f43db880b0966136414488a108ce253a19ec01d1c010cb65cf801d803a2dfc1969056866b47dc8e18a14865b389400ec01d2631035e053903323ed007636180d70492007419a833d02e24af44c484571191007698c833501ae09240b8833d0916263400e93870d864af4196897508c62e1c468448b866a05c42a0433590d2122c3b6880b0a0e2d1a196c59b0d56496a06bc0d71c520cb498c40d7865a035c3a1833516fe21f219ac335264a0cb406b87431346141c6e5877d0eda1edc3e2813f05b211740758b4f05f229ea168c2d110850cd606b832d13b1035e196852d01ae2dfc42f40d78a5a137424c8b7f06a208d4196813f08ba1f243e5876b1022035c19a8501168d035e0458a2908c6019405480d6893314b45bf852d065a08d426e8a470a0a1d4419a869f01de04fc196853f168e2bcc514880b00c21fd424c83791bad1d465238505027e022c29f8a288117174c235902b070641c41f0805101163b0490a87ba8a7f0194579452d865a415a26ec32d09ba1d444ec44dd865a14fc51d8b7f065a13745618af6865b0cb409f442d9c0622ba196c42d065a24ba216c52d067a09a41258615231e42d48028845005e0c54187837720e619f4216924c865b14b40b88753131a2f5c48f81b5046a0cb49cb88c9133e05041ac8add014a1c8c3c387bd04b225541ad82e50dca48f23a9d3970a83267c2828753119114b6434852d13e22424497452d90d224bc5eb89091f223aec2a08a1908c614b2484cac3123d21b60878cba8f3708ec11f89088b0f029c06ac0d5180a058a0dcc04d024902660f781f10b0e06e4016841b013114b6296879a88b7116c4364d63848e388a421c32524d91b2e6b48d63078e30621bfc6cb1f0e1aac1bf45838c62160a417c843105d150628385409de30c149c24eeb871244f24b7c89312dd3b9652286d71429224e07580ef1125150608885409d7b0c1c8be44df8e461a7c26f4e0391661b5c44849db8a9e276c3684d7f93b20d5450a46c1a1221b024e7c339139d09ee18a827a82db0d1c0b64d23a732348a642c50d2431074600781d0972b142c5ca474d828e1d32133c145190903960728266894b0d848794417882e12926aece0302090b6e19482da991b47e408345ab8a0216aa0b6c14302d9042627281089343051c8bb42bd8e560af246cc9a111b1223e19f8c77255e1cf430285cb26fd203e9cb880f072521b6436888e838f071c99681cb1919071e6ae81c71afd3ace2fa8a609d4b0c0c95a4ca598da09bc6524e998b5a3e626d2c5531b493a4e80c85ee9cff00b486b4e779f121c7241bc8371381213611e88509093212442688ca9773014c9324adb82922b6a51ccbb9037a3f824dbc66f045d23e68a1867a88b7020c22d40f981f204fa3a5d2270c790df67c7825b05c626dc5db9129203241a219aca310e96299a07cca3901f209a419a853f11f20df40bf48f991f228e2733c3610346186a72dc1a50c3528e67008a39173d33e671891e90b5e133a528c23f123d28a6514874b14a117ee12d8cf9001e0a3a1bfcf8f10f503e609f80f90a7e17ec1bf81710b810dfe07c8269066a14fc1bf80f90bf6380272bc9b70d7a1ab45c0901922523e3c834451d8a3a407c9d18425090644a251ad08f146938e672f8f989b8f0efc6e84d77989e303c25b8c3685474cc4151936c982f1b6c5c04c0b836e1bb257dc23d12312b2611482250b3e4062521d359234928d6018829481f304fc07c88f9a3ba1b0a2cdc46b15aa44a46bb90be889311248454453837e08aa0d9cd41096e372207cc0f904d20cd40d98245159205c471c8c16836714fc51a8a43027d03e607c817115f503e682b903b027e03e43e78729067209a419a836506ee0514291873d15c2) (ReplayFast.packedGroup 6 0x64c126809d062a2ef40368179006a00f218ac24d060e0c0c182871d062a083c7ae82c2862b08bc72784da840b244444490e30156173433c85c70abe08141268181203214644df85ee840b17342e389110abe222405590f5273e09241b782e509ca1c3410283150bdd244635489df09c61cda444d0e325fa22240c048ef8b8e17340558b4f23921aa41838a94911302ac33e85c70b9a14647fe8e330d521c4c386830506060c1c2af82c7040a08ac0e08f5c8caf150416c88d6803b007432b88888ad72ddc89e40ab8156119a21eca171da102ae549866b0c2215ac21e85190972433c3c9862b13e2348c7ea8aa1077a2a945398735159a1c7405581771aaa220c54740ab8a32151c29d83bd11de249448880ab12ad2a9628c85470a762c8a550c06d13e32a4c308843d0a32151c29d8b230d6e1aa44f89114952714645cc90e3087a2fa22b5c43d0a32151c29d85c70cce448c2b54a8fa34202740368bd318ce033c636486b99d633b40638cb08e772864088898c887b19a4871846708da433c237801f23421464719830324662a3c35a8393173229cc576866d0ce210f47ea909b1f7e14e402d84db82de05e221ec43d020a1cec58884db10d52a3e3348a7ba1c64e7c7fe818094e71ad47774a5d86c212e40bc8fc121c61d2c8918669034a49841144a5988e612e2527c2e90e39291696b8fbe88a70fdc2f4845293af0e5c4eb83949477019c036805107c122963e685811e5a12741f88396868b096c1ad8344907f431c3a04733867222920a8c151107e1cca514c0571ff5286e0858ba494271d041124a1190ee3e3c96e4a01999205a4693490981de234203dc07b06411ae635c8540913f2c4444f89088e970d2c8a386fd21ce1d2a144ce2b0511269e3f280850a12445a34fc2471c89102e1f7844d081501f60de911900fa08946fc8e2114250ef69a189a7077a30da296c52d0d3e266a4ffce5f075d23c63298d4e8a4f23c42938a1a930b155c527497f844a25fc114493f8ef645d234fc72f0a5a261434f893e913f0214040889e93e711bc2e983e10e3a3f5c9c149f18ba611bc2d485a713b32c74563463f8bc6450c31f496f8e5212ca449c9d91db522064b78893110127664c58031224d1ec649e80eb0f611cee685873b1a2510f66be843d1af11cee1dc8d088d9f34746a981311825165e69f8d91026230da2cac6cf0b2a165c6b246cf9baa16746b5458f8b16163c2c88d668a072c4428142bd8e7638cc15e86ce93932afc98690c293870d1c9714813a1d636ea32bc0ed122d185e30b8ddc8c9b3e4c0fa46479b36191c6d786571b59191e6cd86470c9a36aa323c6471b35112e2258813133526fe2768546877b0ef462349a78792371a465c8cb12f1216e42d8a4091e723cc6b849a58c363e7a4b5c303239525460718124922b1b5c4aa48f18a4e043447848f592b20b544a348f385be0b544a848e38e32061c38f48cf8b02368a465c62d13b9216e31689d8906f0c6c79c47f3857643b23ebc7f31c151ece1948a8e8f6324f407788a88f3f120424481068ec30d8484c40f18a3203c239fc6bf224d1ce60168ff2887310e460f46a1983e35e41e08d7c8cc73b945194659898645b427e45f9a6824a922fbc3290cc515863c98caa8a6311a43fd44b186ba0ce412d8c17051d109610382ba86130bec3b0411b8aa6046a141c359014a1ec487c42438a6234d20c8c837032217dc759419196a629720c6c8cf119617d447a41498bf223ca09ec10f0222238a06bc46d0d0901be09e830906ba0ddc09e80110be20c6c0a3830906ba07e41b38149038a1ce49c981ef012640fc35087d715ce014c02a805703223bec7ce818d050601bc5838b0b161e39743cf87b30486190432c8ed3162d01be14186a100fe00442f8806f0836035c34280110be213a4184873f084a04b4593803f164110962f884e906121cfc558803f1575035e27884f71da63e3c26586ef234d01be03780110be213ec2748425088e13dc2588143028a3f8c23480d701da216c0328aa081af2524461896b00ca035a0c8d393012600442f8831b061207bc0a3814309ee07e4950928b032e0404258856102aa00445838b0b162e2a4c32c8aa5032105260a48145016604f40a19377122904f612282491f02389c1078245134e0d7409e89bf0612050c18b8053134a2bfc40f86ef0d7e46924dfce89028a051c91d89bf0612050c18b9360937f050c0a288c9123e21a45628954827b462427884f7027a132a4d3c249048a083c18b8149028a0d744d38f811c1e0b0a4d3c249048a3f8c7c082490462269c0a281472476270c4ba88c912aa019491149a78492091410b81470286051471393130f32012c08089bf1386192c4d349c3828a24f44a788c505a62c6a4dfcb25156e04c45b749a7828645542348645176a2ab43128b6913e64bec4c9c1551625261e18c800f051926060bb846692bf0cec12591c692a708ec381494d8aee15f4342493b988245221eec3dd1db1229e1b086e91cb5007600e88a6927300744a64927803a249a3abc01d0ead1d5600e8754922f00745004909803a26fa46bc01d1275227e00e889e9113007444448d1803a2602457c01d14b1228600e89c8911f29cc20785be829b0ccc0a6485fa27a0e941f0484380b601341f248138e92258a08ac11510262e2a08ac0ad0229)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x14ec0b78a99042e195c5848663184634c40968d008cc712dc2188d388caf36546cf84311b61112601082650b6625d4235836508ce14ec0ba817305de23cc644873502de028c54c84490c871bbc32b8663047a2dec48d444994024b4c67942658dde119c12381b7022e024c3218b030b6625d429d8e051666166c3148264822f0d943cc925680431d2c2d98975004211ac08b838707c5045e4ba85c906ca1d843cc811d022e44740d78449037a26da3b0c53d1c0a1224265474b8b6625d4010846b0779008629e836500423ee481f816e8e771dec9794735a27e04a404b46ff986236f40678d748df33b3c07590a48d97324c0668d9e8d1b033c0648c8e8caf367c0678c2a8c2714ec5a445ff893226722d9c5410b6500ce01981f08b670ed403688f305de019461345ab818a03045ed456798b6031c0668c588a8305d4233452788da119a1f4c6bd0d5a1f2a1dec3e9077a25d226cc94d073112f602d8ffa87cb0f9499a897486f70dec4ba44bb897a136425d450586861a3226ac11f21d2135474e93008a0738d408244dd8c2a11b49d044db81064aca252d2c725a112465c58cde88eb2b6c81442a18c2a035a14fc29f0df2137214fcde90dfe37b212bd0d304ae099a10cc6bf11c508161c983991cfe2d2208ac4e31fd502ae29c8b60810b0eac2ad85590541007623380ab010a11d400e8375167d007600e84670a32021423a801517321aa488a8115219e4e5c04e870f0e2617fc2f88d5525f60cfc0ba879301561ca4407806d1026081429c89a106da425414f8375043231fa14fc5b3053e0ea40914219835608640d38448840b01b40938205053e38c49ae4475810a00741fec4670f260ba218ad19f23010a7e18a809d00ca1b2c6278bdf181e0a7c22d4315813a041444191a118dd0a861d6800700122dd208ac085003a119c3c9817705d10216233808508da11bc150811521c6448c55c86730e3a16b40e0c06d03274d744ba4115810a0a841fe8193022a00742338519015619cc2e386791c660c0c75e4115810a0a841fe81930c8200742338793020a11b4867809d08de14640558fd70e3e1c7435a839308ea38cc182806d215200d42a18179022a3d440e0911d1e91045603681052172416c9ae83150a0a286416a811488eb0214150846708de11b438f86b507261c741fe81930f26041486785ff0cee3d443ce806d02aa4ca4282836902290ff604282a1003a119c237846d219e1e4c5cc8175002a203c30585ff0ce61aa4036855f0e3a1b8485c935d04090a8635b92330ce61c7a0c9c467010a11bc8678793020a064c03682a08327064c23390cf01561c747eb86e1222a093433e4315820a0274281856683270214233846f00da021400e84670f26041423690cf08de02ac150871d103e42e41c9935d0e76090c41a8192854319e49979328840b041404e812711be220c8d08c64810b007423384b90f2614642a3853b024e38b410289f31a4601b41508177020a0212150c01d08ce12e428c85470a7638b410289f300da433c3c980ab131a05e4891874b0b8e0eb4341871d0d4e08c436a8a190a0a0a8449a4205803a119c25c85190a8e14ec09384eb040a021454180311ffa48d4761934c840b2e144e9806d0e3e1adc80840859612090c2268526807b043c086894a803b021401e801d0c1617fc7fa86130c2212440558729040a050c0bb834b171a448c35485c70e960c5431e93690e3a3bdc1fe847514ba226c092876088eb081489180ab0b8e007430585ff1fea1ca40a1834b007a124430983150c7a1c741fe85b30a322ad43a5925302ee4cbc1268683167e4c9c2a18e7907590ff60d2900f03d50c5601e84750922007430585ff040a448c81486130e962e34354834b02ee050c0428ff501561ca40598315034a297444d8f0f0ec10c560428491003a184c102803d0e9611d4814851901660d2c929815702ee09348f34205803a182c2ff8205010a3fd48a2871c81c32aa416482c500b603840924205810a00742ff86130c222ba497e8178810b00f428c801d0a7602143398546810b0074308803d02e6124423a810502ea184c0558205265e09343418b3f1aae01b40aa809d19f6319c67a808517f50816102803d003a18443098173013a124423a81050c1617fc7fa80ab062a1a0c59f8d5710261c5418a8145003a182c2ff8ff501561ca43548735222a12940de83fc862b007401e853b0a3219dc2a34205803a182c2ff90e4822b02746348bfd1a0e33fc042c3c7234100f600e803d05ca182c2ff8ff5157a4bf201ec01d0c26228400e8613092217c43088181220a2e3434b85410b5622bc11e8085007a0bec17c81cf11ae23443d382d901de1edc97c403d847a021401e8917134e1f1432b836a807b08f422e87c5047a0b6448487a4803b00748678f912449007687180ab003a4e5c477867b08da060200ec205003a29ec35a8ff516d6438c01e8e330a32060201ec01d122229ec35a855f1fea02ac102867b21c60274444923309220c141818307067e04140c0803d1cb209340d2822f179e11bc1c9806d006a045201ecbb70499007601e90e30a32227c04e92330922041400e8c6e807b438c87a8181015638cc87a82050cf622248719233092211bc01e4193820a027458f935d11064684629843f18d500f62aa8393060e17bc27684f30382) (ReplayFast.packedGroup 6 0x66c495891b16b605dc432419b8492119c0ba8f1b05ba334a0b1c937029b325423340a9926e119c0ba9397118e260449b824b08ce11b40ba8517272e0924054814d08fe26320a6c14d1dc5044e2338177049224dc9cb846702ea044c46389e7049624dc9cb8467022632544c690f9029b1e1c3b6886701d6053448e411382261d6c0cd81b508ce05d40b188bd06aa09643c0846702ea05dc42341138eb6066c0da893708ce32540b1898d014a2d6c089817710ad066e49b8467192a058c0cd898d0a6a119c1248921102a05dc429419b88ce05d412488b882c7119c0ba8249033622e43ad846702ee066c14185131b961de46fd8937192a263429a81750492043c78d81628507092443e419b88ce0b941ad875b06621c8c49b8c95131a11b41248231036a22dc0a08359014a2bd414187870f1648f431587bd0f5e2d3433d819b0ba61c34419806d00ca2fd245bc46702ea23223adc93708ce32544c68175049609240bb8851134622dc289875a926f119c0ba824b12fa2604588809d049202dc78d8467126e2f444d8844d18b924de78d80b7162202742268c5d08de019249acc5302663162498c71f0e3a24443414925967e48d481b85e31222490a3dfc6310f7d248e0338fb91052420248bc4691d8112462488d40922701b41de49118d122b42484c5a71e5922ee45d893711be21523a0c30f254e1d02478cfff045123be1a48acf2025237e04180a7089a034c3b287671bf61db4443c8872269010e28a8042895714e425590c291af2b7c6da48d1915a1424451483f92c208ec49145bb861e0c0c41f43b5876a16ea1d0c3b5074115261da854887970f2c4ba43c7878e25d222cc45912e9113e227897488cb11944ba43c5878a25d21e1c3c312e90f061e08974877f0efc4ba43bb877625d21dcc3b912e90ede1db897487930f244ba45b98b7225d22c3c5370b0d04d619281349003091c400415d8286057239ace5f0e690d161708344919f091c5084837863a20da457c66f0171112e320844a850708d4141411386ae044a405c247101511ae2358da49057091c41546af8a7227222fcd0910bf1067e882819e84f70c1413d451f8a3e1aba3c7c6670f1d22869c68d7e84671d84119468f89861a3a44fc30b130d0f762bb83dc81e303c423347938f26119a400c361100122260008f8c90570d8457742db847a0b6a3ecc77b22c51efe3bd8fd08e6f297c3a28a608e670b6416a89308e2f3f9c9ca83ea8dbb15dc5dd46a180121f6234cca170d9912ae28a85391df2120489385ad09560ebc00088a4887325d421c8e9f0d4102a605380a887db0fb46cb45ef9e5e120452545eda6b21c5a2f4c4c1264d12c67198c9b0e6d08b6029822c888b1b748eb426b84d624f218bc1b7067609e61ae832083c3051c28b84fd0a763a420d6c04b262a11a47b641958bda13f2080c1011d0606540d681d187ce0ef42348a82835b036c750805b0e3a0b940ba8122832b1c7c17282e704f104060ca85d10ba63ddc3868177035a1b9415c8ff5020205d450b410186b6036c08083390c420a3c8d281e11786074405c84fb213d06b60bb81ad02ea049c96c8515178a0f649814195832a0b94173871304f305dc0d6c10514c614544d6419582ea05dc0d684450142065413c8bc30ba60d740bb81ad088a04143c986250e4a1c6429c828b00024c4c7928317170212c47ca84f709d213ec4154445978a0f4c55f43178b9617443bd92cd1d120b148ec810525720c5c44d85e91fb106b650b81ac832b2cd40ba8539032909e62e980e902ea05dc0858e6f01723c6c67288d9119621a490387791bf614dc0b141ad81b6049c0bb8fb50201065609382e502ee285c2348b35171604540d68719032a1afc3669266835b2cd427884ed1f7211a41ad85d10ba63a8415c82c11fea0f8c0d680b91782093c95e83070bde108458a41ad92fe0dcc36d41958b9631dc09382e50ba2174c38c8195178602e40d64195942e0284093835b032a1ccc36890fd259a435c02c8fc2835b0b941ad85cb17862f040d692cd23b101960328974831b11144ba4149831a0522121c2430f7d05761a1827902b914fe2d8805d1941030e29f80c30d32306a34dc0c717c91a36346869a91071e94994468d8d1a4d423d2c883019e032465142438f4a090a441d3571f59204e1f2909b0d0516ae93f85ab245a3162407c83918111f2e48987c5847a25620edc1db13c91efe5d682428d5f1abc88543ed87da30f2353c8d9021e27821f5c6a707d625d23d3c74f11651e96097813118010e5e7d988cf072d1d8628c84668e97003c7399083081e39f2281d0e30a051cee39d866111e11cee697864b1a591cd671f8f9904490e7e1cf89748cc706dc307880b015a2c120b8c171204a1ae214bc3651cbe27fc3ce8297241d18564a6839a8b67174c4ec437d9cae0b8c08a92630a020df229ec1c7121d008601084238a76119a010c4230042108430a85b312ea11ac1b2846702e64ddc39a910f0f7e05ba211c021082a108c2d98975028a14f422485c907461d2a224c60d0e7644a2132cad50765008601082650b6625d4235836508ce14ec32b844902de28a458c867a88930d9439a805b0f323fec34f42658a7a085e5a4846680431124124802104ca16cc4ba846b042e195e0b98466842f1bbc47982ef131a0d9464487350302)) (q (ReplayFast.packedGroup 6 0x9fc76180990eea1f2c33e8b11003d09ee99986bf091e09a40328241047a060e37b8c4d182615bc0c187950f2220b440d86a50a9a1a1c2de8c4f0e22311a12fc22d05de0ba43c9809100ca01b44c4825f047a25f44858ba926820e4c48e86bd08c1097e4c4809100ca01b4118825f0bf2242c4ac425f80ca08c43e5890b0d8639cc9a0853c845b019408b806d184d05c682e866d045105862388091822e01b41188091124e1ae40db817f030205c423b81608123045c036823101221dd43c081b7045a177412f816102f20a5c1de425f845a02444b785dd0f021dd428b806d0462097c1bf8093012a104c20e827b02f206dc0a2853b04ce2f2c20a84fd0c52121451b437f8eea1e040db8231175e05e414b83b910aa218212fc22d05de02444b785dd0eea1e040db8517022e01b4118825f0a760a5c20a80ad015e0dfc23183b9251621821bfc365028a384c0498413146e369c27e9109090a14b212fc091045a17744a582ef0e0a1dd44198ce71d3a097c0368865077108b604887750f0206dc28b806d046208b41bf81790dda2ebc471437f845a02443ba825f812a05e2116c25f01221dd45708781036e145c0368231028a14ec1b28297082a02b4057837f0126118c17488e3111e08b41dc441586ca495c0b7437f81221e0412f82310eea06dc14b853b028a2b8428b811700da02b40578a3706fe118c174879911c63aac447898d0772061c12c43b9916e22e41dc437f81221e0451b825f04621dd40db829706ca05cc29d81450dee145c08b806d0836104c20e88452212473427e82e90f322634242825911c6061c34b90531aa636842898d911e86362a12fc0910eea1e040db811700da08c4998816102f20d9414b83bd045b42b48b58e2282c31bb404a868c812301b4118846d2662024484d8c951b85008601080b281231efc036846d2662145c08b8231012217c430686110022058417786430d1a14e47ad8415232211242ad8bc50d922a6437f82930a59058604886010f7e4cbc036846d2662045c11887330ab605845a48483250614741bf853b084205e4897868c82c332544c6823100da1efc997846d26621ccc048811702c21a340388f5b1026199c309812701663a9411690e7048508b612f86ad1485058603693310e5608c42f88011265e045c174825f0d5a08b434183e514f2088c8a581611eca2d2c191863912b6251439088588c7308f44c4884d0e422432116c90f022a1a52048c7bf265e01b423693310462024417482ef0b0a1a1439985cd269208149d040918f7e4cbc036846d2662045c118868d00e218e432180210a7205e404886ab01ae4d5483f80b3045a16842ef85da8d571e649a546398462045c036846d0d1a1efc99793310a2e1a14399861302f24c4c5a484eb0c724d543558b291be212b23dfc11700da1efc1748065184d1efe2368231054225b42cf87bf0bb60bbc57247bf846211b44b682a10b3e01b4998887710f620d48af87be906b32544c6806500da11b49988835181e04444a2487b8472457c49787bf84461efa399c87b119a269a08bc73311e60b4c3c98939022e3254681411786d224e4399894500ca01b4118898d0222303c093853b16921dd43c081b7022d1cce1b488f305a624e4167806d11ea1ccc35f84af1ce60a4c36e871e895f2514032898b095e263407e811110b2303c041913f1eaa2f7a399c06511ea0da416982cf00da4d6c485895a85a71ccc4a282d31265269e4098683129a3e3a4c3c01d167e174c91a8ad5206e18c43fe8fd710624a0c9844975917e09044624957814e21e24a5c9950482258a14dc29b128a09044a749418f26340a49bc23106ca045c495c42302dd1a6e34d8c0c9243375c2109036922b11a42378967048225e44a78863118a0d3c53a490f9fe21c442ef43b9916e30bc1dc8c3692170dec61748b981920f1c64c48b7994e0324623486590aa2184236823103e23ecc98991e690c308c43ba8473083207c242ac231174639cc945919708da41243c0484796da06dc509483f99b633741dc8ce2906720fc1208832907f029c45f4833814e231240ecc33076e30ea24dcdbf1b9e0eec622407580ea126a37fc2310dfe207406783bb1b99207661c83b71885205643080f08f7b00b420d8efc8a271ef4120851316b2218a3dec95b16b221623d0c1bd036e025a3cdc6910dd51e0695b883e846b1e6c4948235123107f60fe8a248eeb1dd411f8241121d1dd657d89608eb724544ce4723805a0f92289c95b0482260a24dc41307ed11fe3d083a086b314e473e4355822a152a198c1571dd90a0e000839883ff00d400641fd8dae29f20fdc28303fa07fc0fd8d2483fb32e40fe8cc28507347c69782011975096669a8d91096e36a2125ca6d207a28ca124ce1123d5070e4a68df8836b11bc25c417794760faa070c24315060faa054c17708ce02a464a8936815309242338175116e263408780a9024e0382054c0a9131a22dc087846702ea0924070c0b7198102a61ad8937272e263445b8ee30f0e1db44c080a908ce11b40ba85170496092450b819b06ea20cc7dc8a8b036a10ac33a83bd1d4203820dac4f90386126c42a890b20da25020cdca1726ee3f0a0bbc46702ea092478d41638eea0342089c127142e3c3c40e40a986ea119c0ba8249016e22dc0b1898d0152044c233824b0492) (ReplayFast.packedGroup 6 0x122c4b140918e8a2672038c663108901ae4b3803b847224ba012c39f186d00867ed832c803f007c010846708de1e043ba81b70462009401d853b082900ee035803b05de1e4c233801f004211bc681403b8042111c00f846708de00ec03f8975106602447af80708123018406987651bf60cd2038c021003e119c237877500d60d0401d80250f0206dc11885450486495c186828d232238cc681406b804a007c010846708de1e043ba81b704620ba41698543082a20cc669403b804a007c010846708de1e043ba81b7046200ec17482d30a861054419891500d60d1c9ce91eb004616ea01dc01f0042119c23787810eea06dc23482310682412462b88fd11da245428d8baf171a1fb4620822923d2479a012c01f0042119c23780b5003e0084233846f0f021dd42348231004a00ec03880af015a118c81f8efd0052418c121403b804a007c010846708de1e043ba81b7046205cc8f08e91247620a413d801f0042119c23787810eea06dc11891e1105205cc748923b0a360d040fc84691fa62ebc0f681f318ae44b42a18b8d001e05747de861f043e15742f284fd091a12d404888f30e3e0f4c2cb859500760e843ef87a3030603240988e5d18e1060e010801f08ce11bc607829b1831024664880c9184d009600f802108ce11bc3c08775036e08c401293131d2248ec4148071068e09ec86440718042007c48a8466804b007c010846708de1dd43c0823108d23f4c29d80ad0a8a00943948267069238cc30380e5214d009600f802108ce11bc169878102e60d9405780ad02d211a40128241132e25e449e894f10c6143c90282890efe1cc43f384da804b119c010801f08de1e043ba846904622564012824310b23d540418c90804b06dc237846907be06b421781f1188245f486c89610e3e112a010c467003e08c40109285004a26348f7809100ce3dc4001802700e2060c7d7931306ca08b43ba81b708c638e417482d325ee09645438fff1c4508b62e98fed167d060e012802101223dc40388f73085e019c94291ef045a05e474789c316960ba40c1422d846214ec0b78303061e0d940f6932e81230084942802523de263400f82310002012c028809105d20bbc0d9881f0e2204548178f050a8e14ec0bc8b29073608b466f80cd18be452c04a85850ee908b61188f1b1816255a0d9c117018e05860d98de2822f33a466084b719b90246010804b250a00948f7898d003e08c40488183022e1e040db8937106616644ba4091804a26344798090804b008400f82310a72058411681b504be4cbc7d7811711e61ffc2b38f71009a25c402884cf004a18dc9288cc71e19097e00f822d02c208c44c388f3004a365a116c4b91a05058629c802104620ba40b087750f0206dc8f680671f72014408a84ca82c3058417782e9240214e400f8021250a08c464a8b3f206e2f142a3851b1d1e462c11692ef10ee07dc2d9422d8f2608c4997905522860d9449b83e9266d058617782e92402008400f82311f5e012c414903f1ee6000c989802716961cfc2318775192a2cfc7c787cb0d7a2c442268b711311008600f82312662058401082ef045a1dd43c08539167a1e640db82e906820bbc29c80ab0e222cd42a383eb242e146c1c68efd18ad08b629c85d3206e1e645e280ab18c6151c1f58f51071a39ea0f0d19f0e223e641de41618462007c998802105de05842e98b3f14520ef20b0c021016b0bbc049c94105d1008699880210f320fb2048c6ef0eb6335c0638d9e80e323cc177898d0dde1d6c365402591e60bbc1168021888e4cc404880710042097c7aa817f02d2090a010c447266202440388025003e024c01080b500ae02cc0b4837e816b01c41f1838b1dfa05cc77b805306fd0086815838307c6015c03880210169024e2239331003e009428a809100e208c43ba81610706024c1f1867f07d6015c765800d171e121456b901f03c2443c801910686ff3d54121427b82ae090a012c025012308c422387a4804b009412f84472662007c012823101220b4c4798183124202543c0827b012a024c038919906fe0f8c8a58845179605e21bfc0710126466404a87a106fe397c1b28ef686ff3b2c5e580b284f702bc0bc425fa26e1ae2116c0c7045a40fc669422d819a324208bc5d3167e48d438e887718c62442012c0c7019a111c118811712720b4c4798161030600940338829009a317c5808cc1025e055c65a4183803e08c499789870ee90586223823126621e947958182822f031c066809119a640fc6484091819e309a00fc23100da045c0488065003e4cc40b0822d0d1a30948488c2107860edc6149061184508b6116845904f508b611682ef05d21e4c0488065022e256412f88170fde217213dc06d003e02440b0823113120bbc174879300ca0dec61688091a05097e0b08988845b0ba4233816100da007c998809100ca0d0c0b98ec5089e30b43cc8c0d045a0dec4a4810d118508b6460810d128d0586036801f2662024408b823102c20bbc34680711eaa0bbc0c1c799048505860368065022e05841748c2682c301b40328117184e1afc134848f01224ccc00f809100ca01b461e846508b21f140c1401f80da024411682ef02c2097c174801f0d7e1e4c13d898d00ca25644a28965095e04442308fb30252303a00fd3330d7e1454118873f0902492498188930dba))) (q (q (ReplayFast.packedGroup 6 0x168c1e140e788ce0d1c55c8b5d072d0226020808908ce1d0c2d685a31302293a044c4670e86156419e91051572146c8b490d3219e01040b9808907ce1c4c2d091d901ce296409340e7899e165c4c68d770776235a044c4670e8615648719105219e01044c0834702e60224174806d25fe172c30f939d0e3a079c4784089900e4414025876e8083119c0db817306c2022419e8041220a1d0c55c80e7100e4c4c117859f0b520f9a073c467008202243a1833d220a2ae4871874d06c20d1c0db856123064e740f382271cbe039c2cf83e68083119c044874d06c2050c0db8b8313020d1c0b9819303a24e7483c80531046079c02041d188ce0d840a181b701122e0c0c982b90e9a433c1a3851b03a23c644d985a3045e3b3455f82bc83a3119c0c98089067a26043a68143036e0d841a38e8d02e60b245ae8619032e119c74190cf1ebe23bc233863908e643440e883a316bd18e623383eb077a0e5c9388b5e8593119c1a3851b02860af20c9c46701120d841a381b70a36050c0c989c301f60af20c9c4670112433c4c082f105923c8452483470e52050c0db83611d1a0a640b981c5032609f430c81970c7223bc2c485a7145608bc4c688291192043c6908d371812346c2b480128c73119c331819388ce02244c082f1059206dc1b083470a36064c4148acd045d064e233834704f64e72044c46706c226041a381b70a3618e49ce89c30112064c178867f048e089481f881104f519fe4c084b30327119c31c918f068e4e74044851b13860d840db81930a72046494986e5099e4b5c1d2805102fe015c3608247045e11cc85683ea8327119c1a38639231e4e740db83611302064c33f869b254119fe54f878f044d064e23389810a3618e44e1819300ce1a6c0734301860223aa0c9c467036e0d1c4c08639231e064c945939d011219fc0f7869b848e340a0c9c347028606dc1b08e8d0d36091c467815d0e6a064a34dc9811a050f9e1f381928d0f089c51482248cff0d840db880b03ce310472982268cfb1c54371864c8ccf15cc5b94639828606dc1b083471d1a260433386391a05199e2338663930205cc7af465f9a0a0a2c38f464d9cc20ec40c943fb88ce146c0a1841107f5190e0db90c71c310f0e23983c28c73358c7c7860f17b918de23383470a36050c29c879f23a6193230fd01726fd184e60f83bf1af118462408c7d1321165689c8ad523d1159e2b385948b6f05742db460da05e1c7222fc45f12a5180602b8e648bf301849cd80cf264d17be9b481228bcb1a6c60345e19a52197c69645c180ca2be2247cdf315c50ac6244854a852f0d248688e33159e1a248eb42918e6e28b2147c2b1238105d61d78192827738cc247861708e503fe50682e506b605d419c86bf04b61884148829701fe3ed438f828f0dc62ffc8c6904702763fd45e184fb115e427a2ddc0a905ce498c492453b86762f0c1bb80a9017114667768f7a88db318c49840d3814e26040ae846708da01940af84470b76146406987651bf6170429d85d1013a01b45ef45d1913a2f0a2e0c357216514662dd898108ce11b403f85190ea516ee0af80b702ba01940368bf08a77224446f8a1c8a6304b463945198676057c7248bdd0cd2099a247c5190fb9072e0e58bd482ff06dc8cd8224827746a43ec413582fe05cc2478b5910ce05fc5ac80ef05b220f45ca87490be21fe44588777026a04ec118903700c905fe1b3817e891f119c0b9853b01de2d6416c848f0b76090409a87f921fe170409d80650a6223422e0c3250ee21dcc3da87c71ce116ee0b9801d11610606032813a82ff06040bf45b39c7e0ef20c0c6570301166651a839a83632aa40d841958942422203dc07b032916566438d6d018233222c2c24d06ca0774104816e8adf3fd4166454d96024b1c092453d8016000c240879f02060d0c23a451d88ca11644bc451380ca1c0a283c303215d12ee6dc8c3d077637220e6c1cd17b108e611c8d78896f3d6485c43c98792121224fcbbb093e154c257c38d000e0eba245c1870bdd1216689812d1a890f0e2458485078a0f0c614448b9b1230941e38d98890b30841e48d8c89070c9443844779a7e35041df8c0e88e33a8471f82c486030c0448344638aa61744775444b920a1d3c47544498d2e03c220ace5121723f5460a8e1c87d337946e983c118910ee629c8e3118fa152a03dc07b09f907f60fe8a6887431d6c4c6438d8aaa0e3c1fb437f915603ac1a0ca0501da222a19ac6e515350a6e2f08f8912e50a5e17186bf25c10a361cf84ba8273019409c428982ba459213ec1b706c2381c5054267848a0d740db833b1d6e1f6c03793131c3207b413e90c484bf020406a425786764af211ccc1f077635ca116c3031edd087e218843319a907ce3028ffc835b436c283415d88de119a0a8c49d2671039e1b081b72439024629c938e80e3259c11e891e80d7259c11e891f00d6051400f82310122381c03880e68123119c03581730482057400f82310122218c49e82d902a2095c4cb41518e5e340a048c17310d2250c19490cf036e0b6450d899f24421df43fb8151172a17c4048898d206e0a5c7bc407186c60c2c3958070830742ac26d415d92ce08f448f815d08ce039c867899e82bb1cbc2e080ad0e5e01ac00f82310a7626245f08d03131a2ccc036879d016b019401240ad8122) (ReplayFast.packedGroup 6 0x1586653870b1921154622a89788a97136c3f187eb1bf61e0c44345178902145a2a3c1ef0cea041c10b88088a8b09346314467806239ea136c57504da1c62158c2b108cd0a5e14b8466827704ec23340ff81fe119a2a1c5bb08cd0ee61dc84668a7f38dc2334539a696119a1aac35508cd137626e8466836b06d42334529924a119a28fc54b08cd07ce0f984668a37245c23340438086119a28bcfdf08cd0d661ac8466812302442334515930e119a1bec37d08cd134e29f84668203040423344ab8956119a264c7b908cd12e6442846689274344233446f966a119a150c2a108cd045608a8466840b0814233446993ae119a1fac6af08cd0f0e4498466815702ac2334397967a119a0cfc19f08cd0e2625c846681af035c233433d8ff6119a18cc74308cd0c3677c846685a72d2c23342c98b6a119a163cabf08cd0af64c58466856f449c2334015802a119a15ad39d08cd0abe5cc846684fb434c233427ba19e119a106cf0508cd07d671d846683df14e423341eb8a2a119a0eec46908cd07462a38466835f151423341a78a86119a0c9c51b08cd05ce28b846682db35cc1e38c1e82333e6471f8228820f2f1423340fb8b46192206ec55108cd00be396872924d1008e7368f748027119c28d814302e606dc1a38981002600bc06e925300464e7483c80fb06c23a340d28261127e0c8427a85c3179a393c5b39299149103ee174812704f5008e07d8981004603741a38013036e041c1b081a503ba41e40f7824702da12ca083c46701f626040b980dd068e004c0db8143035e156c84e8e691ebe0af207dc4671302008c0b9834702860c641898f5f03a1008e233851b068e0374929802f0026260401182e908ce0d1c0db814303d606940b98f5f0ef6003c0a181b706c20d1c746882b03ea1824544857d0af619f2011c46702e600bc06e8f0f0a360d1c9298013130206dc0a1810705a60d8474681a500460adc0ee907903de083c07d865f03e903ee23387430232157c98b80fb056904662b9857b0e35008e18c800f0ef60b1c1368023068e15f402081f4820f119c0b9802f01ba3c3c1a3898d002606dc0a18e3f04b216bc0d78b67056d037623380dd1302004c0d182d305d2069c027805900ba0024017898d068e05cc0a1804104b207bc37a90ef0e5639a206ec4671302004c0d182e9009e01641a3817300824e72017c467002626041a381730a3600bc9ce89c31e8a03740d1805905d2010206ec46720f2046424483b8805f119c009802f0002017402c879f0a9500be23380dd002626041a381b702e6050c83c81ef048e083c106827d005e041c7f285610c6d00be233814302e60d1c4c0801301ba41e40f78247041a14e40c9827d036e03ec01781f5059239a45c184f50e560ee426684c926120abc333871a859306dc0fa8193048e0c6492e826303d6069447782b5a6121c6213ec4670326074492e8263056a069477c8107005e23bc25941ef868e06dc32180fb1ab907460db8b830642003c13e4193836e16bc0d782b70dca003c8a9896e81bb004c4c0834702860014004848901ba03d406d81d1035e07bc372819284fb454c25941ef88ce14e426641d188ce14e42d785b109a5064e0db81af06c23a3413e893f12de183c123884480833d7c12140239c7e0f9a009c02300260742011c467008205cc1a389810026008c186833d0a3614e42a38d0308ce091c23781ef0f324c4c12182c9032507be233846f048e32540db8b6d045207bc8a08582867b119c0b9804113020c340118013068e049c1218f5f0486197c8a98d02861b01044c082e88593119c2a18f5f108e1e743cc8e9d0f3e133215ec1ed005e190a0e8c9810bfd00ae69e8d4b092633ba011c467008226041a381730a3600ac01181d1048e494c025805105a60ba44c682591ffe20e46988d39087e32f20e8c467130201040158347036e05cc17482490e823d7c00f8402811301447fd402388ce0104015851b0a720224011879f0996409c2a340898026260434d8467068e4e740b9851b24be463c29c80410056004c4c081b7028608a4112908d061a0c4c29484fd00a225c424384cf1c3e0ba4036846706aa0f7c2378df90a9d00ae233817323e5004e233804102e60224009802b08ce201c8f9806700a22aac2a5402b88ce201c4c082eb13d205cc033805101cd004e23380130082260404482eb13d20cf40b9802b01cd064e23385390562090c861810681cf263409386ef04b100ae23390cf0a7200ac5fc8aab099100ae23385390e52146c0a183e715722afc9a58659000e3952009c4670082260404482eb13d20cf41a390cf0e5205cc0e2851b02860e7401580e715723d341c483cd002614e41d2848109fa39940c9810b1c964e7455a908d0c8e25e439388c4832709ec2d5401385d627a44c681270dde0e840098da10b223582073c467005601044c0808905d627a40b981c501ce16242a985a30b5a0e8c4c681270027090c8218da10d9e1d6c2b48d3b18563584088801281cf119c015804113020224175833d0e5205cc28d80e70a720e940c989ef1342048c14b419388ce14e4394851b02861864240851f223613f42af83f51c8d039e23390cf024e0ecc121800121ce186428f81971ebe23ba015c4670082260404482eb13d20cf486780e7032600ac1e1419388ce039c17589e9219e)) (q (ReplayFast.packedGroup 6 0x13a4083814d27023c940c4c54106ca0ba4418828104ee1b6a013c5d302ba14c418a8ac70312160401383bd0ae202a418f838b0ae60e8c2748e8f02d60ba490082770fb2093218fc15d062a02ac18f438b8252049c106842303a10c7e00e85d302ba14c418a8189004e0ef42b880a9114208c45638581059e0ed41c3831f230200c41c5855b27361b44169844d10ba25dc3b189588ae3174c0ae882505110ed60ae8315158e06242c0820d03a2108c29880a902f20ed41264401988e376c0628ce280c7303c0628cc08037018c00d8c00876b02a42c0820d03a240c480a82e8804f2b1c2c0815d022a0f4401380dd041a26340e88423024e02dc0d982a901521acc0bc4189862a2b1c29885d30dee057432083eb07c201447588e3d0c0616241d185a90d060a247b88faf049a0ba47d48d5f038a09a42b881890ad23b5473a83b4831337046ed8401031115c664c8ca7190631cc65685710089180e2e9815d07c20fac0288315158e14c452983b3015246142b980ab1d1e0934174816b24021af413b87d8862b174c0ae83150ae61b8452980a91d1e180c1f583e110be3dc4750842f1f5e093491b92ef12d5180e18a86e10ba6057430185550afa2d5a301c315029a0574083908f0ae6174c3708a5301523a3c298870f0c060e6c1de91bb00623a8491b933f05d10c562e9815d103e40bc35c8423042e0e5c301831507351ae6799828902ba174c341902f103e14c438781151d1e05e40e886b3233e460435c91b904991ae61cd912f09591ace08a824d05d240c459486028a63174c0ae92350e3a14c42b981d1103e3ccc817842308da1a0c0bc824d03cb19ec34190310d92079454182b48a63174c38e923502ba064c0f5817320223a8407091e50ba61c740ae81eb02e6404475081930b5a294c0548179246a15ac2989237061e0c0c0708051085e3f5c8fd824c8a6305742e99011246a1c747508faf01c11356637853117bd131691a871d0dc615aa165c1f120920b2a22cc6750b9a171c26284ed09a90dee22c837b192d16f67c785910b4a16c4114458d876e1ce41de458383de3aa22a8cea107cd13562e386790b06131224fcbdb14ee303a209c74512090fce0a68a8324690b0e37785a70dd61a4416143b1902a14fa1c8c44d0aa10d0637280aa808b16342de8edd00890a6e3d8829b0e92220209ec13d1442043447d424b8496043c180425d820a3b9c19c825c85370a6c1a0437f9a1e198467b429b84d203bc1bf40f781ee2164032806d061a258c14d83e707223fa438f43918e3e300407680eb12b61afc499429b80da01941868963053639dc121429b80da019414d830d12c603dc8af83910e3a0c344b185ad07e625943c9819f0d420ec21f9c30d12c616b40f590b9075e12fc00086a1201a1afc24f914d24e50e460368065061a258c07b8eed1d4e1c7207bc0f7053701b41de829b1f12113c1f6429b80ca1c749b9896281ef195c0368065061a258c07b871d07ce22fc7c48c0f0d720434372894481ef01b4032830d12c6457c14d80f6861b311c3858c26853707bc38e871f0dc21b947f485810ef6090c79288a481ef01b48af86b9181e2abc6238c27024e285c0d3870b12c61c7438f86e3114901a61f581dd0dfe0f9c28b80690a4e0af424081eb03de03dc1f883f30822104c14d86a10752260475c84b28537145c72383e7075e16b418682bd0d260abc0bc8f5d09aa27a4175932281ef13f4394896f13021a4c35083ae80d30af4359848103d6403407b86c7072207bc0ee852700d217741f38e510dda1bfc27e872d0ef625bc2a092eb07520a6c725830c8dff2ab45d883c716f91bb61f883f30abe0ea4006448b83de122a2cfc62d10f907b60f6833b06ba01bc12281b70fb6167c37692a10a46394a376c1b7048a0d747ce89bb2016263a0f6c0b72626377c007c33b048a06dc0f6800f0aca17c41ae8e091375062693c8e2f03111b3e12a89f904a5035e05480d68d971ca42ff46c9a00e094a130cb5f024e0984780464fa72e193c04e468381521a0a360c31314ae186a35cc95d021e22fa357cc35150118de1cf898c898b19bc2c881ad0499126e207810687873b840f7849b08d2000c00083af154e154c1c9849d078512de0328c48893f131424f85ad2172126c1d7800108d1127e0b9840f096d126e24f8eac85070eb41d5855305050f160368636877f126c40e83c5077e36da30dc2f10c360bba06fc48101bd1aae21d8ff30779184e3098d7a8d4b3bb49cd467d8e5213f2331c67d0cbe198a34dc69b047241bc993469b8c9241bc3298c4b1a9204b60968d168cff2c7c32993288cfb19f432f8d828cfb197c3298dee8ccf194c6f346638cc2192c6c3465f8c8a197432a8d8482ff39440bf4659942e090a324c6530b8737542e18dc48c8f1d8471946399afa307c1e08d788c6f313c6f583c11bb105b60b68d7c88770e540838ee0872b3a7c1c98a97072a154c21d83bc8c3307bc0f580688b5f0e7c6e444bb80da0ede25d85af185e0edc61b460f91362eda2e1c3bb189516ee57082548b6b16840368065189d16c603685c70cea19e405485530b621d840f58173040a0a4422c84ba8b63171c33c81d1084602a40bc8c9f0bfd16be25d83bf078a36d22c8c55f1f1e3a4a290c5dd147a09b4290458389ca07422bac9b5010222522b9c1ef03a1) (q (ReplayFast.packedGroup 6 0x5cc0e88419013e06ee12a8ae11a0506b6464835314e106765338a650e9228c2022ce51182a312c6098c19188e303c62785690c9601120c4c55b1d8e11120b7c5dd00d1027e0b6809f0471054e37282e8828305e4174816921d104a63b082af0faa0952077c9b9113229040438a2c81c3450c8ab86ea81a33a3c2b940c5886a333a045c431087e3342013d2850371006e013808b02ba045400d814b02f20d8c89280c5246a2b1c1598152818b03140ae80270116006c0a5817908460e5c0a040c58ba60574013808b0036052c0bc8423042e0e5c08a91250aa615aa045c0a905ca16dc91a857b0a51006e013815d022a0314083839708c6283427684ef09e2108c0bc801b246a2b1c25c82ad054e3fd407781590bd5006e0ae8397084605e4045802716aa041c4c68a0d08c6174c0948f8f02de0d1c5ae817715060ad400d89090e1e318c0dd8231031203840308f1b00fe108c4a180d10eca1dac6fd87c91dc622fc437845c831313c427782bf05720c8200dc42302f20d1c2e9815d02ee2a0c15a81c509e213bc01386f70c821c74757818903a60a9421180b7035a0674200854910361e44662801b1d3506b621180b707a2045c0cec4231e3506262e980b702ba15c41de8fb9036505be00e824d0c7e16da094c15d072e108c0bc808b16aa13b4506810708c6174c00e82890cf603bc0b7801308a2062409491811506083c5c58ab3179e0ad20b7c24d16ba07940bb41298ba600740ae8361002611448c09019124616cc11740ef82ba174c33d82890dc63fd48c081ad0bce08741268361045e3d142d940c5818a009c2e9801d02ba04a42a980ef246a2b1c16782e30dca0acc15682a7131a054c0bc8e8f227a07444a6857d09de08c433d924d135221c446441538ba60574211816f1d322e6a077c1290aa603bc0ae85d3163a15ec2c083eb00a23dc40a9865707fe228a0a9c5d302ba3a3c2b9856a825303bc01385d3003a05740a08e8f03a204a42ad86e3158e1c7417186d08283057408a85d3003a108c1b1912503a205048c092f70ab61b8c71f8ac715361b420a0c20d02ed04a60f791a281df009c2e9801d02ba053410b846b09da108c0778178818b009c2e9801d02ba22640c9857303a2263427680c508d603be818852501de04a456386d10ab6098c0a0836102a60ef47a2916082a7134c1d9805b059905061268a5282531b7c3718ff5062a1512077c19303a240c4171837d049a11b2062c15d032615cc01385d3003a291c0628a2d02ba064c0e8852b0cae143c4758a3113ee050423e83ef01de137a062c2e3098900de74781d0804f174c0ae8027025200dc0f7814d0ae611140c988cf013a03141f581530ea613520a9c15d0ae6064c273810703de041477383f3177a119c2a185b70b0a05e2062c12902ba00dc0a6802703de111446785730326027427f801d018a16dc1448f8f0afe054c6a88d59019a31ea0a9c15d003a009c0948037029a15cc27f819303de111446780c50a2a1d4c0ae80ab0e1e0d541e88061029a07bc22288cf0ae6064c04e83a5020e174c0a9854106da1c940bb8f732626322c45d8155194a031c629415382ba05340f78445119e15cc0c9809d02f201ac64540d79eca0412062c061046202a40bc8365246e028c3a980d10ece1db40a98868806f04a401381f90ba6057406b881f205e082c10b8383070e108c0f080a9048e2e8c10e80c507a2019c7a28d5f006e088c134819d02f20d0c7af914b23fa19ec3488f8e833b085c2e986f702ba190486b866b0502328c62f8ca70a92163c40c863b033a10cc6404281802e2a746ed8569209e1522111c01d063e153a062c15d0ba6009c09480d7205e082c1c3881f03c208741238ba3042e108c054817903f21bdc32083bd233e38fc1d987fd0de21bd401b831f0d220d0c14a8f5f21ae19ac0628223019603045fb8be717e6162c76f85488447057493d40c598be49ec062843517c5087674c88290779078610b84230ba6057406b902f0b6e0a242368421017e0874111824903c102fe14080bf1946031c62f40bf817e033466f42819af6322c0608ccc8417174c0ae80270252035c817881f022a00741408543041616dc1448ad51f1e3c243bd91810d220e6c5e58b2902f1082e14085d302ba009c09480d7205e207c08a801d048e11443fe86f10ef61bd48c09157041a0e6c33d81d1095a085410584f11ec9114631988f88503174c0ae80270252035c40f801d0502091c18f92350ffa3a1447c42818ba60574817801d0b6e0a247e98c6315aa189c7c7877b2302004c348820d062e0744211817881af174c0ae8ac70e3a06242c08281230208340e884ed01ae4e0480a9283063e318a06bc281158e16042e9871d131a057418a86ad01ae108418f8289071628a40b082a9019a0ed6656845119390e2e58a83d1036706cc154431f81520ba206bc5d301ae0ba218ad1290b210a062e9871d158e00740ae855b0c66233c341867b22860ba410b842105021fc421190088313174c00e815d07d60f8489e80510112156c33d88cf1ee2450c10b84ed03e904a601385d302ba062409481270846085c1cb8315158e4e040bb4315903e0e2c81741898ba605740c48ea122b906260ae81150ba61c7456380dd07460c541f591f302ba15cc2748188862b057408a80dd07462b1c2e9871d0ae6) (ReplayFast.packedGroup 6 0x76144828100b2007433c807300aa01c200ec28102ba0a2402c8039005e0074032915f07ce05e4728819300ee19c45578079131a30540a9407983de13f47ac871d0fe20c7c260879f2626387203bc15d0502016402a807102d901ce293815d228219e407d823880ab00e4144805502f2004c07e80f307020cc40bd4055805e00e402c82810512057433983e702f21e746d98012803b00e402c8281051205740bc8f5f02b201cc01c8289005e05e40ac84e509f213ec29384f309da057472880770c02226c03d8361217a0d34114823116da0a0425b8f5f00b202cc00e844700ca054c4c684cd00aa44bc3878079121611844bd407994e2230a02ac0f712fa255416a849f080e3082017c28902ba0154728802f00ee1804114823111362db414080b302f213e427d84ed09ca13cc01c8527088e0564871807b061e0d3403287ab14e20c34481841311d101de293815d1f7e001c7514055805e13cc01c8059050205741f3867904723d7c05a898d26d6147c03c8f5c805f06bc0ae8059050201dc1f38679047219cc293914100aa00bc01c82890a0602d44c680651fa607bc28f80dd09fa036c5dc8123056626f40bc8159063a21142fd8a8480ef015402c82810512057405986ff02f2064c36581a709f90156017803900b20a04144852702ba138c27584f509ee05e47af815900aa439c03b8e51010a015c1d48b6d076212dc14880651216230c0538c5f080e2fb2059c15d1ca219e40b8407782ba01ca03ac4870b2101560bc803902b23d7c02c82810512057402a807387ce19cc33c8bdd00e208e202ac1790072016414082890a4e057473680551f8217fa02ac4f509c613ac27b808502da1d1c059853d003d00be02a802f09022634140815d016a016c152402f834e07ac01c805905020a24293815d095205e47af814301fa13f40098729005e0a4403284b71546101c546405580720a2402a81791ebe34cc723405580b207ac140803900aa12a40ae8e27034e3b2427e81790e5203f4349928902e901560ae8481054d00e6156805905020a24293815d0072015403b8679048e0f9c37f8e51182a016c26083af03de15640bc819303f21bcc03a809b09fa01cc189822e83f3064c15a8e6306060c1c17e822e80ef0a24140805900720154156852702ba2ee40fc80b31dee3a4491d8b8b00ee0d8428b89ff08720f9c33982cb00e107e601c82890502016402a8bb9055a149c0ae82290e8e0f9c339933d179205e4115830306c2141c2f782b480ab057433686331d8e0f9a01cc05905020a24293815d034e06bc0bc814303f20154147866d0cd218cc1f383af0756394401c8007045a3a8c15a84fd244e121c0098fdb0b210a3e02a8527050207e49938179055a0a24166822b8d3e08ac88c830701360ad202ac28103f24c9c0bc8143055a0164144815d051e0c5415b8e5100aa0f9c77b8bc70ce607c40384315850207e49938289059b0d8400f42b78a4e089c6b183070de60ad2147c15d21360ada0fcc527050205e412182ad00b20a240ae8679048e0f9c72881f90de63a7415a82d3179e0c7a0fcc15d0502016433c83e71ca20a2412386710a4e05e412181f921720a3c91382b5060638520fcc15d0502016433c83e71ca219dc25b852702f23f0414482470ce208c412182cf055a07e432084471c3a0bbc17486f705a6019403f809b189e312c06c80730b2618bc3b5822f104e1f241a6880506421d5a156c05905020a240fc815d0c82111c001800126260ab41668243035e05e416789c3062a08c433c86710cee3f041f384b71ca20eb41d78e1d096a162417782e90dee141403f806501b2313c625876b0c5e1f244138803100a1b643ab834f06430cac1b5431585020b340d78179138601c499342cda6260004001805905020a24293815d142e3c9428b8361035e05e40a189c3059a1d1c0388438859b07bc293815d0cf219c41f38e51154e130497a822e856f19b41f342ada626016414082890a4e057415682b704863c941608f8907ce450433c8228856f4c4c000805905020a2414782b31e490a3e293815d0b0613cc595848707ce450433986790e2216f4114828f0bbd0ab6000828102ba0a9e4c683ad01690166293815d00b23b844c6828101690a960328153981e043c46440598a4e057402c8469005a149c0ae805908d2000c0bc8193034e050c14082b505a618f418583c301ea0e4c2aa83f709fa0a94261824302a60bc2152c15d0a4e3a7c7c287150bfd03d624082b709560b1c79280911e2501660d381790326050c0ae8527051205647f48ead17761e3424080f50aa60a9427e8313063a016479784cb1ca23a7401c822e80b30c74189828902ba0a9c0298059045e19c411242a789020ebc09180910d950a962a984f9071a12bc7ba8007037a430c1fa8fbb06410a56725858285130a040ae826380ca098a140c15d00d909a647b8083109d098e05b8f1b17e106b60d6899884470fac21d83bc841b01b4105c065089e30f20f0c24b00ca303c5c582a280671e040198070835b01b432086530c8a194425b806503c22ab41058c3d0832027c129825515c212cc18081ad148e488c8d58a150ece2e843b6801313ee4a5444c420b80da07962398c3c83c319440368645096e192c320842303c211cc0e88c3f0ec224ea0f0c42300da191425b86530c82))))) (q (q (q (ReplayFast.packedGroup 6 0x38846fc86d105ce2b62140c17303a2198c32f841d082215ec00892df050e0b9c14042c5857a1c4c387861902da0b24330866680df07bc237806d05ca0b9c0b9836d03a215043208419058a0e3c240848b0c22198c05c82c91ea225fc0379120859307bc522803e858b1904162871126aa385c79342c58c82198c7108df901721b441cc871500024c4c7a5897e854f0c4c5a2429f80ca16e430c85dd188d0a0e3a488b484df11f424a412d825a312a071c1272476038c06e40df81be147a10fc59d08fd07de94e8e1b22dd0316524808b818a363c0458d9c818b087c0628d92836b0ca415341a9933a1d3c4b3417b898e3da2014c0292712025a0b3cf591c8102965328a41244222c2034c17b0e0e1c04167806905ae0b7413780a9014a0cfc81081a8814b005c4c081071286150405486210672239450f8891144e39241bb850b16a203b44ea834d0ef21df40528dfb0fee437c0b341a9802e26040838761036a4e5c00a864f1f0a06a44f6887f06f627aa0d4c2af0c16005400b83b10d6206a42d085a300da0efa0d4c0170d06169c0fb83c480d301a416b895480d309bc2a088c904de2604434817b04de266416e870b0dee1f44167835b067e0ddc11881a9054a019423291ab14e21d9c3b482f30eda1f8490f83cb1312250c4e7806d06f201a20d4c2af0be2152c4be419b8be21f4a0bdc26f03361c1c38082dd130226642a0898d10d21f444a188c90f9e14d4087817b1311066e3858707033606a424c819b0dee1bbc05482dd059106a614f82af002a06a42e28282853f1bdc162829f002e376c6f486891efe42ec2d68de708623742162c761002e18dc0fe844f1b91066e380819b04de09ec16780a9272e0cfc16b898106ee02741ad845b1959066e383870103361264054898d05ae0b744c08541058a0b263108942858b287c4728891021e14d40bd419b89321c04167854101522604186835b06ee0c1419d8ef1058a066c9be831d05921d4c656431d8c6e3c046ec430d85ae26342a0870100f223940878d4c853f17241d88a4885270ec42ff426f85be259a0bdc7d7190905466608cd3025e32d205ecd3f181e0eec69e40bb8e52355c7408a7b081e0c3201fc3bd035e0f9c16380dd1aae121c05d871d007e29ec2c084b0807f02ec38e83e7077a0b1c6ab84b701ba122424386c305aa069c3a58017267202f4382871d002e3a1c18e803e817b0a4c18f8ee681770f9c1de82c71aae12dc06e848709ea1b0c7ba82d5034e1d2c2678017017a09bc18f8af101760b9c68140bba672054414f933f09660dd405d817a863f260416987f1096509be05e80dd091213d47ba82d5077a069c1f3874b058e06bc00b85bf1d0e1c5414f826f063b2604259426f87ce0ef46ab84b7002e00fe01f8d131ab637a41378a0e807f195401f87b11a3102f61f383bd058e355c25b86c3099e06bc00b82af0a062cbc29f817902d202f432a87b1062b019460040bd994e311c05e8ce2861b3b242c084fd093a3e8217ecbb3155e0f045c942d597622e441e08aac8353178c0d442cd889624020e6c1cd12f2020c45841cd8396225c22b87a683971d3c9a941c9839607240e641cb83963542165c4f70d290a2604a8288856f095403882a8855b094c12a907b0025039e47982ef01cd0a960ee82a4804b00944c641518636054499b425da1063fa412e42a7866e28fa152c1730ae50a561ae833b0da50a3e0ee806c851305cc2af86090bf90a0e00b868285030b4c0bc422ba20e18044bf4201842e17620fec573217107e61f183b683eb428c0f841e3a64e4e6c06684d482073a449898102836703744c681b90365077e2f086650cc2350a0edc33905ce0d6c12d86e50f0a0cd42f68b3683a71e7c28f41c585b2120a0d4c57b1221061642b854b117905fe4e68081116505ee4cd89950bea246a0bac4251d2d05c61e680dc82bb167c458415383b6278436b81fd0c5a275207ec5f10a7d03ee00b8173042e13742b984ed03ea4ddc7b8910e81ef006c00b8107029a0e5422780f701f601b411140fb802e39ac7be906f0d4903de00d8017097503ce9ca8fe721723f5460a939b0792011206dc4b5002e064c0e886570036034c1ca90310506036c00b801b1225036e00d806d096a034c00b85cd272a4d541028a17006219d423b9327021e21e2069c01b002e1c5c25d40b39dda0a52042c793020901e62a0812680ef15047928ed1024e07bc4c0821700ca02dc96c867f11aa2fc2039c30f0df5017e8c9907d096e19142e140598dba0ad201cc01708e5007603083e7182a34f41e38d44802f0574032801d0cae05740368016805f21a4041897c802f149c01c8753007205740178677096e19e462385630ce2312c2c580a90a4e19040e2827b002e39cc617840705223d8437b882118f1005e017827b038a00e40ae8677096e19e462385630ce2312c2c580a90c82304c00b818509324b2201cc02f0ce2312c55786770462007421181450a4e2f7c580809d03be074c13d824703c63c1c5f8803903521fcc7fc4039888e30641008853091e24b2017c01d005e0a040358c1e805f150400ec52702ba0a2400e80a91302034c01c806500da0d7401781b7067605fc02f83e6805f02740174039803a034c14489810a4e19cc0ae914100aa0194140803880ab411475b809c80731594017c84917bd) (ReplayFast.packedGroup 6 0x71e9138b148377005c30a401f931a195c17788f3024e007c41c8d2682ef024c58680170d022b5400080b50036053432b8193022a039c84381a32596089c18381bf26424d1a05ac6570169053637e8093204a05dc0a685fe80eb13cc03a4189814e21b20a6c093002e006c0a6806d0f3a01c430941778cae064c00b821709d613b40f7817700360034069806d0312116438e81fd0779062600d800d002e155c2ad855d1fae19d421582051ebe06220dac01705de23cc0454197802e16aa0c4d2831f0d05de37e85fe82db064c282416385de0d8c30d40cd801a3a7c7c2871e8127024c2118017067a033409dc01700360832066c5ff0a82024a058c1eb09021752049c09302f2033437e80b101e7006c2ff40cd8162006c04980b7002e3c6c4be844d019a09ec2ff40d9889a0a42066d32f049a332a058c0b71e3602c205ac1ef002e00da058c01700da113c0328bee8127260405b8f1b0125028e1c180fa812702a400b8ccd0546337c03680cd089a317c4be8c8901f60a74150408f802e44b41788a490d19018e15a82d305e227ea022c48518210096006801b004a011417382e506ea260403182a5020e0e44082939a80c726042a083bd07d6006c03193272736199409e85f903c63e2c2f24063820a1a842538e410e290116012808f01260114006817907d6006c9cd80311ebe018c1258d4080c741d4748927a808b0094047800d0126006c1c8888902f20b3c188804507d6438c8a5863d20ea3a445c6870f15c2263412a838a808b0e444c683bd0496011403180cb00ae3bdc639409381a2023e1f58379001a006c2118657067a07441cb846f0162067427f897d010603b4903877f0fce102a012c0250682009417182e500c2003400d82cf011e108c32b8363067a0e5c23780b1053624ac4be8083014601ac0b1408f804a0b944c6800d0036018416781791c2200cc1258301008a0e440538cbe807f01c4009878080674a14882880721c641d40bb914b0c790096006801b004a0e243c9833d084600cc1ba898125f6355401f82f714d211541bf403f93020dd4006801b007e04f4087811108aa0dfc46d80eb109500ce1fe802580c2003400d82cf00662634012803f008a003400d83911a81011623784230602029c901403f822a003400d82e706ea260494281df252200fc8f2903f24ce1ec4435403fa50a4a4401f87b103d627d441480be807f33b467580cd18c900ce006801b06aa02ac1d28573054a041c3e08193072225f401982e70a820dd41b68f731c2225fc78d8155196500ce030800d0036067405880ed0106481c3bf876b003e0362012c061001a006c167898d1072108c2a08657072e11bc058819d1c8625f2006c0b5001a244c0368045001a02d41678033011e024c17e82d507ce06bc0d3817906ca24ac01c8419081e13f4012923301761a3c01f4025802e0094058c899050622c2012c3e708320fa420782fd05aa005c0328c470caa06d43f7819d1cfa0092049c033001a02d4036837500720f9c20d91e6811f260400680b500da0f9c01c8419002e01be8718d028067003405a806d008a01bc4c083e7002e195c01c841b00660ab4989820904aa0d1c86a406f801a02d403683e7002e1ef404782e72516024c31c8039083201bc1f481c70cba2462049c375011f02d4006806d00720f9c3de8017037600ce1f38419002e00cc31c4045808a02c40228017001a02d404780b6808b005c00680b500da0f9c01c841b23ce0dd4022408f8a820112037c419011d011612987810c7100d6368848d0cf9003601a8017001a02d4036806f008a04ec07980928277094c3c0816c81e72b2c20a4045801a02d4173806d0dee0eac7ea83ad2172154c0008197008901be036800d016a1bdc03782e725163f5485c804580ca0112037c00d006a005c1d58473075a154c20c8001073248cc6814035801a0eb400090b9016a00d41f586f70e2a3abc7f480f2806b3f9c006c06d03de02d40c482e705ca260400683eb03a20e5c2a0837502e6107c08286850a3a00d49cd400d831201b405a8017001a11cc2a0837500de0a044cc406f86ea005c173841908364a2c03784b703e237840e48918806b14bc2608f25217a010c7c2400d8312260417282e700da067c00a82af067e35541ba836d0d52355c04f85f100221d84394801700da07bc239813b15c2107420883a91cb200d48e684fd001a2e240de8234831301b40f780b50312082c162817303a20b2468186b70e522b843c9825500e2457c0b684170bd22de2164c7150dc206b2162c473044506b6681861714f505060a084ce816b01b416481ad091626349ca80b4835b0b24856806d00ca0b140d68c4a858b01b438882c905ba11cc856806505ca15041748305272a0b144cc430580ca26644aa88c90c92488a174ce1726aa3c9c01242dd80da0b2438882e9131a4e5416e8065035a35dc172807885d304540f78a4b01550b76856806518950b26036820b802e082a162c1ef042e0b141ba85bb15b10b163898711058a2b643c98405255e2e340f98305060645e42af85a5028215bc17442c58e260af4320898105ce01b485681050d350a060f782c505021c54164898105ce01b4082816d02aa198468942c98c820b2443a8fc9107e029c18042c98c8205b41f386610cba194c03284b70f2e3142140c6410502)) (q (ReplayFast.packedGroup 6 0x10f40018a170086283488281f9077a1aac1c784a703de108c21e800d024e13c438c815903c2168415c82bf127e0942021c00d09d62ca4021918f034e0ef40cc800300ca30f46008c2718261194135405da20a016600d8d0280af2bac24b84491279013e2f882f904e229ea01bc4470a821d8450e8a150a22020c1f791c50efe021c3f389af03361032016c00d0e3d00a61ec8e9e804346147db400f931a20e409386ef1a99002e1c88003802e024c00180a906ba003c0b9854100160cec15087e9036e2f0c81c896d0af207b4046822512be148c2cd857310020a1413981f70dde0b2a005c00f02e6005c2b98003001e02a4049802900da166c005802106ba00b44c092130a82092400b8c89085201cc17693370d1616546ff80891c224a1437781b28053000c05485410016260400b80370052040c58a4037800602a40108079001e26342a08981002e4e6c41c844f03c617e407d92390bc900b600580031302006c00680f701a601b412e80790485008600185410016260405480170c420414010801b001a03dc069806d0cb21362010c003015218840108003001626040aa4021800602a4310800b001e4e5c3148981020a14b400185410152005c67e8d11018e033c65b8e111805003e007809300060d744c080a9013a2c040db8bc30a8217441338a6f1dee0892007c0030a82024c0018981001600840168bc30ba2003c176402d800626043a980170ada25f2010c01b01ee0334069400b8006260443480030a82260400580610042028c03240218152005c4be82a3089a41147d6400b8006005c083898d01262604054800b01461e7400fc44f0b5d002e00180a90126005c4be844d010630f465182950255000e00181790846005c19e80f30006024c00b806d02f2108c1b2800b003e07e42bb802d0ab616942d88021159100b62bb80170bb608041cb80cc8043024c005800302f20d9400f806d002e07e40b480af004226342e385a10b4a058c4d288f304b100862bb80170a8e160c26785a100e9007e8378e6b00ae24aa005c00302f2005c0368423042e088a003cc15159624aa001c007029a000c227806d0cae050c00b830b06960d0c00582231cd612ec2d786ab072a1b7407a898c80170534001806d0326002a003c14d000601b40c980070017000400b86ab03f215cc38b4007800601b40a68017044639ac25d858d00b1000e00380030036002c178809305de016c1d383a51cce3dfc04740078036002c17782f104b60d0c0498007048e000c0a68657032602d41d98e41165a03645af400b8006006c32b80170016034404983611c7e007c5c584bd113611c200fce3f01260d844d28f110b5a1e6a005c0031c62006c4798657002e007c010800b1d22015c77b923b07da3244068898d0196203a010c6570326024c00b8e1100a2494c183822f0ae6022200fc0070006064c04983030426002c02892528017006c4798657002e02d409380410b55001e00181930126001c00580030036024c02d83a700ba0e9408c801f06c20b0c4d2400b8006006c0a68093002e0bbc1b0800b00ae014402e83a50d0e06dc0e3400b8006024c0c98007802e15cc13240038036053432b81930286024c05a8037000e013c005806305e20d0c92980031dee00b4045802080070d0c00b8ad503261414896800315b606ec033877a805b006c03182f10686002c04980b5006e013c0c9800724a6005c0a686571dee022c04d802d03f1022e00b8ad522322b6c3bd81c300cf173c1f240638126005c0058ad5003602d40278037000e195c03180c50116292405f8ef11716285c03380c2817f024c01b804f0cae03140458013131a05340c980e714920962045c65702860d0c8328f0f0226227c84940638126005c0058ad5003602d402789851efe1e6c3bd806306861a8c8d240638036024c05a801700162b547bf8b8d0f361bac0278037000e05340a1801301c21a040318f110442086c746815b017d018e32b819301262e2c0928f0f1c9e08b4935400b803602d40278037000e053432b8093002e091c031800b05e229240458211018a0b0c50b812500ce4da40cb40c591fe2692005c093048e013c01b814d0cae064c00b834324a6002c06280e7824a0366787926a818b096c0498b2d0525002e1a18143130a002c8db816d1bee026c2e287228017000c0058a3880c7006c05a804f006e001c0a686570286024c00b8e110412083c5c58ef7134a018c4c280c505e209d47b2827f225a0a1c2cc86c107c9031600d8093002e3c448cf879a809f195c07340378286024c00b8303061e0c4c1b087ab11e6007c10982150115001e00080b50036053432b8093002e001c1239227006e013c89680e705e229240d189a521ba0b0c045879b0b920872027c037000e006c06285ff009e195c708814d0126091c9138b8d0c7a20ec7b3889b21ba06d2062c14d0002005c8434037829a024c0038247244e000400480b50cae2e2c0dc8036811f2e342ff40378036053400b83bd210e19bc89682f10189001e00480b50036053432b8093002e2b540bb801f006e13bc06c8b8b0372208c003924d244e023a06cc657002e00dc2778093003e068c318814d134a1e6c4c28911249a2e3403880d91af5001e0a680010376024c00d80b5003e068c00480070cae050c00b8b8b0372210c11685cf065a) (ReplayFast.packedGroup 6 0x19c237854d00362e2c1ad92bd22ce0a9c03e8453045a13f40d1895080b3009c033801b00b201cc12b8075846a4ca2039c00100ce006c02c802701722c7c4f088d90a6a11bc465898102ba020c1c8810b04623c6c06a405b804e000419e839700ce11bc00d8a17210e01cc02d8c410765019e0008a1706b6098421e806300ce0e5c1cc81f880cf005c033847280e726042a68a1700c60e6c1ff897c80cf005c2a0843d171601bc000854100b210f450b835b04c22e2c0318073163e019c1008b650ab20694307406797160d6c38e8067058225fa039c00111c642b438e8a0305aa0f9c3bd88a480df3c6c0328bf080cf00040318a1706b61c7c38e8a030ef6019c13082d5114a0f9a033c0010e3a0b040318a030ef63fd415c871f06e602a4315835b08de11c41de83e7035e296c5c5807b063608bc78d89990c962bf2031c35b04da1c7c38e8581057211c41f34059942e260434c80ff0141014678d8ce4803f00041cb806d250a0f7c0c79290801f192c3d8400183de263400781ef0846069c0018901021e029c000839109210006001800f0002108c480898111624aa43c387f50eda069c00f84eb00b201fc0a78ae314ca29fc028926680b313b427084270a360de4532850d01da09ba00fc1a7089e07bc032801f1fce30f2028cae10f9e3f12007c0010a5613b422a806700c6023c954810f001e1e242c3875d00fe0a3470589811312146c017400f800202240f7800100c6019c954878b0ebe1e1c3b6823b046201bc19d80a708aa19042118073001e01441ad8fab00b2099c4974073800214ac329844309ae3b3c4978f9d128501be5288063014e115400081ef130201cc4c6845500c6029c087806f10d101ce0f78423034e2634665810f171634a2033c063000202240f7898d00ce029c22a852b021e247c11f825e80df14ac1188e9501a9019e053806708aa190400084230a560cec04792a90f161dac3af809300de091405b80b9125e18b4039406f83de0004954878b0ebe043c05386d508aa108c95e812700ea01bc4be4075821e115431586530e7634a40c4905d055101be0c681dd1a81019e031808f25521e2c3b5842303de1b54031807500de022c0478051024e4aa43c5875f0f0e1db408784550a560234032809312fa2b840ee86af1a520324571405180a2267403389428127029c2a58083027e4aea047c1ef13190236037807500c607bc4c680010676029c0f783a100020d6c02c82cf2405022e044800080df00040378089930221a2037c0630daa07bc037823f139a271c5bd806700a226aa037c14b00c61b5422a808901160144037408b88aa07bc046407580c61b5422a81ef000208c44c080750112022c028842d011b2dec04092590b0e043c511408b90d201be22a806f011502260f78a6b02fe0222045c1ef135628240408089821e161a03ac0011302018c05386d508aa19040f78423048a02dc05c899d00e60574316815300de01444e84073834e3382037c1ef131a019e954810f0f121dcc38440638846232202cc37700010146000835b03de108c27889691f6a096c19c82e1142e40741af8376808708fc8584001800600040d489988083000c166402b850e03c2014c3912735006600b84a2800307bc21184e109d600a40008019001a006c015805b1e1e12b435b8d02805700ac00c81a700490066015802903de01047f3801907aa1832020c02b000200a4695871f0486129c0d383ea8057000401481ef084613b427084eb0b463df49ca83cf0766006c1e984a900b61c4c02083ed1d820e42000c02903de00ac02180010b463df438983cf0766016c02c4001805200ac0f7898d084605e406d84f109de13b4270806302ce3a8438780090002014412190751a05018e0d3806300ce07bc211802680c71c740f7898d084605e406d81a70052134c0318127171612f415586cf0545018e0d38066808707bc019c00d0e7900ae01481ef00564e54016402b805200cc2118179171a07bc4c680db034e010c2d18b19079e0ecc02d80631ebe0674125802a80c713b42708427072249ea02cc1ef131a108c0bc80db034e13b4270804107da109c1c840438052069c211871f0e2a05ec0214033834e07bc7f38f7d00323362014c1a703de016403985c5077a01b402c807300c607bc2e283e1131a108c0bc80db0052452c037402980b201cc0f785c5077a108c0bc803300e61b540f7898d0052018c211817901b60674180824b08fa350463980c11d6901ce0f7898d00520164031842302f2036c0b0839100ce1c4c03981f90486010401887cd02b20ed42e5902304961eea039c02903de26340338063084605e406d8161072213b41ee84c9012a0ada033c0250e3901662118179171a016403181ef131a108c03380db02f1019e0f78029084605e45c6824b00da11da031c42302f2441402ec0031a05010e012871e8053108c0bc81ef0846009c021805d003607bc2118127142e018c0149087077a0e142e580670e2601cc8c782890d5a3c2a039c01b03de108c5c5825500e22c547af932880cf13ac28081ac8053077401493810e2a0acc38f4063808601740d383e280bb07bc2118a17087a01740d381f880bb4d543e6802c8087108c0f78127142e283402e843d0086018c0d3800d03f20ef4355838f094e482c1444063834e108c0f7812700ba))) (q (q (ReplayFast.packedGroup 6 0x15040178023003e0d744c082e7003a0414006846f00361c3c388897f002a0f9c822908f03ea014e3a98c6e807b000400b837106ea1504011801f06ba2604173801d020a0034237801b05ca0e941d18053007a25fc989904512fa190c02acb1118dd014e3cc83f91c9a08a443986db0c6900f60008017001a0e941b883750a8200bc00f835d13020b9c00e810508de006c17280290456412c26683d3079a293427a84f701ca2e2438a8317037a396404e81fe805f007c1ae8017001a006c172854106ea47cc708824919f206fc4bf822922b6133a011c981002e0b9c00e8154803f150478d8001016e005c006801b0172260423782e5003e0fe4672815d00a6232a00fc001002e003400d80b913020b9c00e810508de33940ae88cb0106317c8f280290002005c006846f13020b9c00d80b919ca0574465808318be02740d5818b05ca007c26784cb05621c3c38884f509ee0dd41b8836d1f36403c70681d70131007e00b800d003602e44c082e7003a04141ea8ce506ea4c9c3298998803b000400b800d072e007479785390e1e0f3415e401d800212041cb81eb002e0b9c0068981020207a428b870f02e1005e000801d0a82007c017801708de49d4000846f04c5005e0008023072e005c00f801d005e01e405c8541016e260423983f90202145c1ed8b1f12fa3c6c0ae8bf1010624d2017c001003e008c2a080b7072e005c4c0802f08de00f429c80b907aa0f4c121818f12fa3c6c2528ce502ba014e0418c5e807b26340008023072e005c00f80b9005e11bc2a080b7003a26044be8f1b1072330c0a888d902ba03a47718f41240d00be000803c803f2f0c4c0802f00a60004237809d0ea6007a029c001005e00f60118397002e150400e898100da086447188c904861a8425384a10b060eb401e80bc805f00bc0008023003a01e430c85411e4a0e5c00b898111c6086424586bb0d9a1c747a885171f121b8439682d5114900be000802317860e5c00b92fb130211bc04e808e80470004017871f004611bc00d898100a6016c0828eed1b022a0c145854106721af47b983eb088e25f40468bc303b23c6c05b80b9046233940ae8df5133d014e000802f0e3a1c7c011846f003a014c12185411e4a4e0402a405380a600742a091f323ea3c6c0a840558aa2090a029c001004611bc4c08bc3013a014c00d808c80a700040178fd70e3a1c7c011846f003600744c08729055e150419f87930d6a014c94291e5252e102402c805f0c46179c13c8001004611bc017871d1fae00742a0871f0d6a014c942898123ca0abc3c992970812016402f91f30036015202fc001067e1d8439483190dc2123441b8b3880b31e4c4c0899280ab093c11a840280a7090c7508f25008f0e6c1f3402f8002008c00d801d0b96011c029805500f201641e992f123b200bc1578015067e1e4c18c85e70e1a03745c4836f06ba01d2017c001008e0074011805300aa15043cc846f13020fe402f8f1b17e2334c017813318a5017e000802308de0074029897d003615044c083f91786022a02cc001004611bc00d801d00a615041c8898107f200bc65140558a8247ca029c001008e008c237801b1302150412183df07ae479419e8355003e01645e18062808f0004011846f020226046c0802f003d008e00e8981008e000c01185191dda09742a08e4b0a42061c4c68ee911ae35dc1dd859680470154023826d003a019c03985411e4a0e6401180530a3a01940f2405380020074039836f00f21504136817303a21e64837805300de2f0c10080010dc2046c23c4053a0de007479280731302014c9bb8e55012d014e4c0853b00be2662011c04704da019c00e80730a8201e44c082a7265201f40d7802300a602140489377178602e403b4091803a019c02380730a8201e41369329054e01f40d7802300a64daa042c98107f24daa011c001024647340118f5107e211ca03ec001003a15044c081d102e60fe44414073809a150493b406780da090a02ac05b0f26260403681550629011e38e871f003a150402a8127217207047f48047048501564c0801d0a821c7438f806d00aa090c0598fe9097e0f9a02acf25098e1f341f3401d803a1b9438e826d0e3212d414c86f706ce000c02a81db0bb2168c16385b513b61cbc36c882f0ea90156000801d0dca1c740138121000609b438c854106b6260423785cb0ef601cc1cb81d107120454274809100ce385c36890fb086e38844be81b100aa0ffa039c5411192000400e86e50e3a009c23785cb04da1c641e982c725e204843bd80dd09ee019c368831925fa08c4223810b13021d4c2c34067867218840ba8972804f000c26780ab07a6148200ec0010a82009c033817308de085c0e8828f11c6090c7f4898d1192043c60780bd272a0072033c0670a82009c4c0809d16022f0c1a28f71094a090a033c541004e2604033801e80c7090c0308981131a25f413485350106018a033c981005d018e458845f10f9007e639806318de007c648813117bd018e0978c90803f007c909405b93024bec0424059931a18943a98ca90292043c639402780020d6c4c08b8b00ce006c237854d00b6009c0318059178601cc1b9807d011e0abc31185e71e9e08ba047c981011b25f4045c62516220644654407d8346069410381250ef6051c15d40738002016402d81af1302) (ReplayFast.packedGroup 6 0x4c03a80a1016e234c6724017801a25f406487930052005c01a9233210a17c419380c110d100d6014801704820fbc0648793001a002c01a8a7b04fa17c41938b11007e030445688510a1210343f587590f5a030c22e40358052005c0648793001a009c34b803d007e00140bc8035026a021c4e2403d8d2e00a400b80c90f260014013801b0be205e401a8083018d00d644681351159005e12080c90f2600b40068027096a195c5c6910521c61ad43548033002621bc00b863d00fe474446440178192438c01384b5001a00b43c98b8d220a1ad435480330c0e050c394801720520fdc03d403382861ca404a8caf00f600d400b9076805303243c9802700fa00cc32b803d002601140e28028807b03243c9807d05b20c94013809106a22322019c00502f203243c9807d064a0034019809d007a48cc2f880c1004500f65888105014631ba019c0c90f2601f4192802704fa421400d86970be204d4060808a805b00b40f58989032621a4006800b01da06bc686402d801a25f40c98869010607ac0058d81035e328a006c0c900b200340b98067000a4abc8af80330d6e48cc0f9802d0e3210442d08092806705cc033828f004e12d402c8033000a05cc8af8067016a2b840028071002208e2013c99d000a009c02c80cb15c200f402a898d033e1e4c082888100ae013432e86530cc2033202bc0b300ca30048f18c6e80ab00f4065802715c2267402c898d033e1e4c026824106d208f404d807d10a2143403286f8809b2674002898d004e01640658ae1001a1e4c0cf803d020a01b40089328807b2674013805901962b84002898d033e02bc3c987290cae438c597841d07f6031431e879f26264dac008809e804f2674002898d01961e4c068803d004e00fc04e819f020a0134120817d0ea60044633404d820a027403980a300a900fe03e888d1356021c4fe4027807a03444ce80cb015e00e4002898d033e1e4c39487610286195c1a58b8d019e01ec23d804d07be1c4c386803f0022009c99481570162486c16c8056809b2674065876102861ca44c680cf009a02bc1ce803d00f611ec06887930cae111c0cf805711920d4c8e180a70a6e1e2c6fd875f0f86110422e83ef048201ca02bc07d13560c9c46e8a0705fe27f2026c0cb0e5226744c68761019e026402b803d015e00e40cf8793191a0f9c095863c807b267406580af007226340cf87930e521d8400d86070632447c01e91d9012e3d441d184cf191a01344ce8005131a032c057803906320e8c00d86070f2600f48ec861f223e3d440a040d1933a00144b3404d80ae18f41f3804d20f1033e4ce80cb131a067c3c990e31e3e3a2c88140cd9a2e34548b88d1281972674064c00500b9031e06084db06521fac5188783029d010e11f83330102010c1848b42818b1e4c403880d0c7a3b440e940c385f61b9a018caf10062037a060c18315810116120823d008902c63cc8f5d08ea02da02bd1051571000e00180568043000c0104001800202c201ac001006902fe001829e817b000c09440bb8006073205cc00301dd029600180a4816b000405d40b3800615d2057c001067902ae00082968153000c47740a380061ec2050c00310b5026e00180f8813300048e640978002268204ac0030341024e0008ed68123000c4f1408f8006253a046c003145d022e00188a8810b000c473407d800624f203dc00109f901e600189b480ef000c4e54075800602e2039c00312f101be0018a3e80cf00040e8405f8286017a031c0ed174a04dc17987712456059202fce070025016e001861902dd0166000846e80a70d8c495400786c6001a028c003133100fe001803e8093012410f404780063bca022c13b123100f63b09168805f000c2eb402980062312012c003132d008e0018862803f000c4b0401d8006260a00dc7610fa5005e34581948023000c12a400f80061772004c357183900162a08001002e0b94006801b08de0e4400292fb003a26344c0897d107221a40418009001e152c2c3865d132d003e9028b630ef1002646288c7010614442f991b1240900160008981002e0b9c082801d05ca049c006846f0036003c1ba9327000a26344be8009027a044432e8184801300044c0801705ce0414006846f06ea4c9c00d80090ca6198432e80451a8e05543c78cf0801304143d88cee800b000400f8981002e0b9c082801d05ca049c006846f001e06bc1b6837106ea006c39482af002a1aa42f887130022008c00280091d224e0432683e70b5238c411480250e7607ec49440258d4e04b2011c001212a123403d400f8002003c0118017001a11bc4be801d131a38444c091e505ca049c00d8fff10723c6c0288c5501060572007c001002e008c3e0801d131a007c00683df1c2211bc4c091e505ce04141728127003613447ff88390ea631d4632800f194d008e000801d131a007c00b800d07aa3844237898123ca0b940938117076a3c6c3a982450529007e0008017001a11bc00d8391003a0b9c1728981072e1504082898d024e00a401287111efa058200ec0010046007c4c0801705ce0074082800d08de0b9401783b909ea13dc0728317013a014a017c001002e0dc41ba8541005e007c1ae801d001a11bc00d82e705ca00f49788059099e03740718f25251a13dc11486db1bf247640234059800200f400b837106ea)) (q (ReplayFast.packedGroup 5 0x1400a805d0e52000c0a580210712005c2b0809d2326006a00bc1cb0009004602e8389002e004200cc74f0171005e02e801b0032005c00a805d0e521d8430381d5012e001402e8349002a000c0a5849302f2457c0b58169023e2e0c01b909505ae09dc9914019801a001400b801500ba1ca4001814b07be00840e58560802f005402e814b013a079c00d4015854a003a009c00d1ee20bbc4798566801f003400280130005001e0078c468007000c003800d000602b40374007800a1d140124003803e00140018761000e005c03e801d0a1a17dc91088e10d3a042c3be898d0ee61fdc00a80aa802f000c0038ae101e214fc03986970d6214448e28acf0efa1dcc3fb801d002b001416f85f701da125c642810b030211ec4c683a30a3d000e004800d000a1ca43b08007029601a400a8085011a02cc03c81450a1a03b40a783330fde1df45d2806100ca1fdc085800308f611f403d898d220e147c15285730746006404e81090ac21354181830701ad00560028069000e052c194801d014a01c403b87630efe020416d82fb0f5201f407e81ce800f0014006801f0652052c003805900e6017400a87cf00fa03ac8e2877d0f6e02ec16f80710182013c3d940158052006a003c00700720832003c005003e0b7c032814b02f2457c00a806d184e0014006898d09320e7c3e78c37000e0baa00ac00d0d960d6424d800d00b5002602880090fa20012004c00500d214dc0048ebf021a1e243b9813900b200b44be40098012052c0af802f002a05e40168009055e00ec4e04015800a0034017803300d200240538017055e00542f886050d2e010c4d7805900ca480c4e380bf138a143403186f9021626ac4538232806700240a5815f016e00cc01a817900120abc4d1803b8be2010a01ac00500d21154004814b014e14dc0af823b0a2607746688f29199500ce01689dd046e2702017c02d15c225f2016c0090106152c322865d0a660bcc8e84017968200260448008802701942dc80168013002400681a88013007c006800500d2029c29b835323861e2c6fd876b0f5e1d7c3e18b3b0012023c01185ff00ee1ca4570805f001601cc048803b0b820fbc914836b088201fc17a863d040603a432d80488013008c006800500d20d4c8e18dfb0f862cec2ff807721c62e3430e85f100e6002400e86c500fa004c01d82d0801300148e187870fca14dc28480091e7e445a013c00d008e02f40174017801e01b4623400d8dee00164ce80050cae009a002c017001a001451680c90f2627dc05c889900360cbc014c5f10181009e00b80c90f2600b40068005004e12d40bc8b8d220a438c35a86a90066) (q (ReplayFast.packedGroup 3 0xc00080650b72001a000c00d029605e4000800b023e0bba005c14b02f20044005801300d64c9a009c00100ba003401582f08017052c0bc8011002a004c1ea800b00d635ea009c00d0002052c0bc8011002a017428f84cf090e01ac17791e500a61ba4645804b0ea210bc0544001801a052c0bc801100d6000408f88f31add00060a5817900d6004c00884030002005c1d1853900620f9a009c14b02f2004402e8013198e005a000c0012425004e006806b02d2047408f88f3003a0f7c009401da652486c79b87cf1521005e002801500ba1d84001814b015601a400b809d1921004602e8011003a331c013401d801a) (ReplayFast.packedGroup 2 0x911921504000800d0012195c02040018006000444c4003801a002402080050002195c3a780228003003c0008059000a001c001400180020174570801b005225f2000c001131a0174191832f06520ccc323849313ee26e434b86c50c3a28c44be8a551081001e0a58018800300040368005001a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok30939 : (runProg 6 (evenMask 217) (s30939,get4 s30939 0) p30939).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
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
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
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
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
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
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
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
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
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
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1088 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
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
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1179 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1211 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1217 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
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
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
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
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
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
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1405 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1423 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1429 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1443 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1465 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
  have Z1472 := (m.upC 28 0 [29, 60] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
  have Z1477 := (m.upC 28 0 [24, 20] (by decide))
  have Z1481 := (m.upC 28 0 [20, 60] (by decide))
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
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1567 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1624 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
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
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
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
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1994 := (m.upC 38 0 [34, 46, 54] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2037 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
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
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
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
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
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
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2397 := (m.upC 46 0 [44, 38, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2499 := (m.upC 48 0 [52, 56] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2522 := (m.sepC 49 (by decide))
  have Z2523 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2524 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2526 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2528 := (m.upC 49 0 [48, 53, 33] (by decide))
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
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2615 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2642 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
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
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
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
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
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
  have Z2842 := (m.upC 55 0 [54, 53, 63] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2845 := (m.upC 55 0 [54, 51, 63] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2848 := (m.upC 55 0 [54, 63, 39] (by decide))
  have Z2849 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2851 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2854 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2855 := (m.upC 55 0 [53, 63, 23] (by decide))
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
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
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
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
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
  have Z3022 := (m.lowC 58 0 [59, 56, 62, 42, 26] (by decide))
  have Z3024 := (m.lowC 58 0 [59, 62, 50, 42, 26] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3034 := (m.upC 58 1 [59, 50, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3053 := (m.upC 59 0 [58, 57, 63] (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3056 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3057 := (m.upC 59 0 [58, 63, 51] (by decide))
  have Z3059 := (m.upC 59 0 [58, 63, 27] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3063 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3065 := (m.upC 59 0 [57, 63, 27] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3070 := (m.upC 59 0 [63, 51, 27] (by decide))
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
  have Z3105 := (m.sepC 60 (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3125 := (m.upC 60 0 [52, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3169 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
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
  have Z3287 := (m.lowC 63 0 [62, 61, 59, 47, 31] (by decide))
  have Z3289 := (m.lowC 63 0 [62, 59, 55, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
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
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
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
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3853 := (m.bitC 58 2 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3889 := (m.bitC 63 2 (by decide))
  have Z3890 := (m.bitC 63 3 (by decide))
  have Z4309 := (m.poolC true [19, 62] [16] 0 0 (by decide))
  have Z4310 := (m.poolC true [19, 62] [16] 1 0 (by decide))
  have Z4311 := (m.poolC true [19, 62] [32] 0 0 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [19, 38, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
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
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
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
  have Z5883 := (m.poolC false [6] [12, 60] 1 0 (by decide))
  have Z5902 := (m.poolC false [18] [12, 60] 0 1 (by decide))
  have Z5907 := (m.poolC false [23] [12, 60] 1 0 (by decide))
  have Z5926 := (m.poolC false [43] [12, 60] 0 1 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [60] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 23] [60] 0 1 (by decide))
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
  have Z6012 := (m.poolC false [3, 53] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 54] [12] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 57] [12] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 6] [60] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 10] [12] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6064 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 43] [12] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 43] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6081 := (m.poolC false [5, 53] [12] 0 0 (by decide))
  have Z6088 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 58] [60] 0 1 (by decide))
  have Z6102 := (m.poolC false [6, 9] [12] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 10] [12] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 23] [60] 0 1 (by decide))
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
  have Z6160 := (m.poolC false [6, 57] [60] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6186 := (m.poolC false [9, 23] [12] 1 0 (by decide))
  have Z6194 := (m.poolC false [9, 33] [12] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 34] [12] 1 0 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6206 := (m.poolC false [9, 43] [12] 1 0 (by decide))
  have Z6208 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6248 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6250 := (m.poolC false [10, 27] [12] 1 0 (by decide))
  have Z6254 := (m.poolC false [10, 33] [12] 1 0 (by decide))
  have Z6268 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6276 := (m.poolC false [10, 53] [60] 0 1 (by decide))
  have Z6278 := (m.poolC false [10, 54] [12] 1 0 (by decide))
  have Z6282 := (m.poolC false [10, 57] [12] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 43] [12] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 34] [12] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 39] [12] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6454 := (m.poolC false [23, 33] [12] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 34] [12] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6462 := (m.poolC false [23, 39] [12] 1 0 (by decide))
  have Z6464 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6466 := (m.poolC false [23, 43] [12] 1 0 (by decide))
  have Z6468 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [23, 53] [60] 0 1 (by decide))
  have Z6478 := (m.poolC false [23, 54] [12] 1 0 (by decide))
  have Z6480 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6488 := (m.poolC false [23, 58] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [27, 33] [12] 1 0 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6510 := (m.poolC false [27, 51] [12] 1 0 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [27, 54] [12] 1 0 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6542 := (m.poolC false [33, 43] [12] 1 0 (by decide))
  have Z6544 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 54] [12] 1 0 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 39] [12] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 43] [12] 1 0 (by decide))
  have Z6576 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 54] [12] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6601 := (m.poolC false [39, 43] [12] 0 0 (by decide))
  have Z6602 := (m.poolC false [39, 43] [12] 1 0 (by decide))
  have Z6603 := (m.poolC false [39, 43] [60] 0 0 (by decide))
  have Z6604 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6614 := (m.poolC false [39, 54] [12] 1 0 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [43, 53] [12] 1 0 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6640 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [43, 57] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [43, 58] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 10] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 27] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 43] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 57] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 27, 58] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 58] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 43, 58] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 10] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 27] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 43] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 10, 54] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 27, 58] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 43, 58] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 10] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [6, 9, 43] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 57] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 10, 43] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 10, 54] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 43] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 27, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 27, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 27, 54] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 27, 58] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 43] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 43, 51] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 43, 54] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 43, 57] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 43, 58] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 10, 54] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [10, 23, 54] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 27, 58] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [10, 43, 53] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [10, 43, 57] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [10, 43, 58] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 58] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 43, 58] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 34, 58] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [27, 39, 58] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [27, 43, 58] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [27, 53, 54] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [27, 54, 58] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 58] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 43, 58] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 58] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 43, 58] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [39, 43, 58] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [43, 51, 58] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [43, 57, 58] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  intro h12 h20 h44 h63 h64 h72 h76 h80 h84 h103 h108 h127
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := negOk (f:=f) (i:=63) (fun eq => h63 ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u16 := (R u80 Z777 80)
  have u29 := Z1466
  have u93 := Z1467
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u128 := (R u64 Z3264 64)
  have u17 := (R (R (R (R Z4309 u20 20) u63 63) u84 84) u127 127)
  have u81 := (R (R (R (R Z4310 u20 20) u63 63) u84 84) u127 127)
  have u33 := (R (R (R (R Z4311 u20 20) u63 63) u84 84) u127 127)
  have u97 := (R (R (R (R Z4312 u20 20) u63 63) u84 84) u127 127)
  have u8 := (R (R (R (R (R Z4798 u20 20) u63 63) u72 72) u84 84) u127 127)
  have u39 := (R (R (R (R (R Z5396 u20 20) u63 63) u84 84) u103 103) u127 127)
  have good : Claims4 f s30939 := ⟨⟨⟨⟨⟨⟨(R u65 Z19 65),Z3735,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1167,Z5633,Z1167,Z1167⟩,⟨Z1937,(R (R Z6757 u44 44) u108 108),Z1937,Z1937⟩,Z2763⟩,⟨⟨(R u8 Z261 8),Z5116,(R u8 Z261 8),(R u8 Z261 8)⟩,⟨Z1346,(R (R Z5872 u63 63) u127 127),Z1346,Z1346⟩,⟨(R u109 Z2110 109),Z6962,(R u109 Z2110 109),(R u109 Z2110 109)⟩,(R Z2890 u128 128)⟩,⟨⟨(R Z506 u76 76),(R (R Z5309 u63 63) u127 127),(R Z506 u76 76),(R Z506 u76 76)⟩,⟨(R u29 Z1483 29),Z6154,(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨(R u45 Z2330 45),Z7239,(R u45 Z2330 45),(R u45 Z2330 45)⟩,(R u64 Z3059 64)⟩,⟨⟨(R u80 (R (R Z829 u72 72) u76 76) 80),(R (R Z5398 u20 20) u84 84),(R u80 (R (R Z829 u72 72) u76 76) 80),(R u80 (R (R Z829 u72 72) u76 76) 80)⟩,⟨(R Z1736 u33 33),Z6548,(R Z1736 u33 33),(R Z1736 u33 33)⟩,⟨(R u113 Z2556 113),(R (R Z7671 u44 44) u108 108),(R u113 Z2556 113),(R u113 Z2556 113)⟩,Z3456⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3811,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1193,Z5694,Z1193,Z1193⟩,⟨Z1969,Z6829,Z1969,Z1969⟩,Z2782⟩,⟨⟨(R Z299 u72 72),Z5163,(R Z299 u72 72),(R Z299 u72 72)⟩,⟨Z1383,Z5990,Z1383,Z1383⟩,⟨Z2172,Z7004,Z2172,Z2172⟩,Z2968⟩,⟨⟨Z558,(R (R Z5328 u20 20) u84 84),Z558,Z558⟩,⟨(R u93 Z1499 93),Z6270,(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u109 Z2362 109),Z7321,(R u109 Z2362 109),(R u109 Z2362 109)⟩,Z3105⟩,⟨⟨(R Z962 u17 17),Z5429,(R Z962 u17 17),(R Z962 u17 17)⟩,⟨(R Z1789 u33 33),(R (R Z6601 u44 44) u108 108),(R Z1789 u33 33),(R Z1789 u33 33)⟩,⟨(R u113 Z2603 113),(R (R Z7712 u44 44) u108 108),(R u113 Z2603 113),(R u113 Z2603 113)⟩,Z3505⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3881,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R u8 Z1221 8),(R (R Z5749 u63 63) u127 127),(R u8 Z1221 8),(R u8 Z1221 8)⟩,⟨(R u39 Z1999 39),Z6859,(R u39 Z1999 39),(R u39 Z1999 39)⟩,Z2840⟩,⟨⟨(R u8 Z357 8),(R (R Z5199 u20 20) u84 84),(R u8 Z357 8),(R u8 Z357 8)⟩,⟨Z1406,Z6030,Z1406,Z1406⟩,⟨Z2230,(R (R Z7061 u44 44) u108 108),Z2230,Z2230⟩,Z2989⟩,⟨⟨(R u45 (R u29 Z634 29) 45),(R (R Z5350 u20 20) u84 84),(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨(R u93 Z1531 93),Z6428,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R (R Z2457 u16 16) u44 44),(R (R Z7370 u44 44) u108 108),(R (R Z2457 u16 16) u44 44),(R (R Z2457 u16 16) u44 44)⟩,(R u64 Z3275 64)⟩,⟨⟨(R u93 Z1088 93),(R (R Z5480 u63 63) u127 127),(R u93 Z1088 93),(R u93 Z1088 93)⟩,⟨Z1828,Z6660,Z1828,Z1828⟩,⟨(R Z2652 u20 20),(R (R Z7748 u44 44) u108 108),(R Z2652 u20 20),(R Z2652 u20 20)⟩,Z3613⟩⟩,⟨⟨⟨Z141,(R (R Z5082 u20 20) u84 84),Z141,Z141⟩,⟨(R u93 Z1292 93),(R (R Z5816 u63 63) u127 127),(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨Z2047,Z6895,Z2047,Z2047⟩,(R u64 Z2858 64)⟩,⟨⟨(R u65 Z446 65),Z5249,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1440,Z6102,Z1440,Z1440⟩,⟨(R u109 Z2313 109),Z7148,(R u109 Z2313 109),(R u109 Z2313 109)⟩,Z3033⟩,⟨⟨(R Z745 u16 16),(R (R Z5369 u20 20) u84 84),(R Z745 u16 16),(R Z745 u16 16)⟩,⟨(R u93 Z1590 93),Z6488,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨Z2522,Z7586,Z2522,Z2522⟩,Z3337⟩,⟨⟨Z1134,(R (R Z5576 u63 63) u127 127),Z1134,Z1134⟩,⟨(R Z1865 u108 108),Z6725,(R Z1865 u108 108),(R Z1865 u108 108)⟩,⟨(R u49 Z2682 49),(R (R Z7800 u44 44) u108 108),(R u49 Z2682 49),(R u49 Z2682 49)⟩,Z3654⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3758,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1177,(R (R Z5642 u63 63) u127 127),Z1177,Z1177⟩,⟨Z1945,Z6768,Z1945,Z1945⟩,Z2770⟩,⟨⟨Z281,Z5122,Z281,Z281⟩,⟨Z1350,(R (R Z5926 u44 44) u108 108),Z1350,Z1350⟩,⟨(R u109 Z2122 109),Z6974,(R u109 Z2122 109),(R u109 Z2122 109)⟩,(R u113 Z2921 113)⟩,⟨⟨(R Z511 u76 76),(R (R Z5313 u20 20) u84 84),(R Z511 u76 76),(R Z511 u76 76)⟩,⟨(R u93 Z1487 93),Z6184,(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u45 Z2334 45),(R (R Z7250 u44 44) u108 108),(R u45 Z2334 45),(R u45 Z2334 45)⟩,Z3067⟩,⟨⟨(R Z908 u17 17),(R (R (R (R Z5402 u20 20) u63 63) u84 84) u127 127),(R Z908 u17 17),(R Z908 u17 17)⟩,⟨Z1752,Z6560,Z1752,Z1752⟩,⟨Z2575,Z7689,Z2575,Z2575⟩,Z3463⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3823,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1197,(R (R Z5716 u63 63) u127 127),Z1197,Z1197⟩,⟨Z1973,Z6833,Z1973,Z1973⟩,Z2786⟩,⟨⟨(R u39 (R u8 Z310 8) 39),Z5174,(R u39 (R u8 Z310 8) 39),(R u39 (R u8 Z310 8) 39)⟩,⟨Z1391,Z5998,Z1391,Z1391⟩,⟨(R Z2183 u108 108),(R (R Z7017 u44 44) u108 108),(R Z2183 u108 108),(R Z2183 u108 108)⟩,Z2973⟩,⟨⟨(R Z562 u76 76),(R (R Z5336 u20 20) u84 84),(R Z562 u76 76),(R Z562 u76 76)⟩,⟨(R u29 Z1503 29),Z6354,(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨Z2381,Z7335,Z2381,Z2381⟩,(R u109 (R u93 Z3141 93) 109)⟩,⟨⟨(R (R Z983 u81 81) u84 84),Z5441,(R (R Z983 u81 81) u84 84),(R (R Z983 u81 81) u84 84)⟩,⟨Z1811,Z6612,Z1811,Z1811⟩,⟨(R u113 Z2613 113),(R (R Z7716 u44 44) u108 108),(R u113 Z2613 113),(R u113 Z2613 113)⟩,Z3531⟩⟩,⟨⟨⟨(R u1 Z104 1),Z5058,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1236,Z5757,Z1236,Z1236⟩,⟨(R u39 Z2032 39),(R (R Z6864 u44 44) u108 108),(R u39 Z2032 39),(R u39 Z2032 39)⟩,Z2844⟩,⟨⟨(R u8 Z365 8),(R (R (R (R Z5207 u20 20) u63 63) u84 84) u127 127),(R u8 Z365 8),(R u8 Z365 8)⟩,⟨Z1410,Z6056,Z1410,Z1410⟩,⟨(R Z2236 u108 108),Z7107,(R Z2236 u108 108),(R Z2236 u108 108)⟩,Z2993⟩,⟨⟨(R u109 (R u93 Z664 93) 109),(R (R Z5356 u20 20) u84 84),(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u93 Z1535 93),Z6454,(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u49 Z2490 49),(R (R Z7379 u44 44) u108 108),(R u49 Z2490 49),(R u49 Z2490 49)⟩,(R u64 Z3279 64)⟩,⟨⟨Z1108,(R (R Z5502 u63 63) u127 127),Z1108,Z1108⟩,⟨Z1837,Z6680,Z1837,Z1837⟩,⟨Z2660,(R (R Z7769 u44 44) u108 108),Z2660,Z2660⟩,Z3617⟩⟩,⟨⟨⟨(R (R Z189 u72 72) u76 76),(R (R (R (R Z5087 u20 20) u63 63) u84 84) u127 127),(R (R Z189 u72 72) u76 76),(R (R Z189 u72 72) u76 76)⟩,⟨Z1307,(R (R Z5859 u63 63) u127 127),Z1307,Z1307⟩,⟨Z2067,Z6906,Z2067,Z2067⟩,Z2869⟩,⟨⟨Z459,Z5265,Z459,Z459⟩,⟨(R (R Z1460 u76 76) u84 84),Z6122,(R (R Z1460 u76 76) u84 84),(R (R Z1460 u76 76) u84 84)⟩,⟨(R u109 Z2317 109),(R (R Z7156 u44 44) u108 108),(R u109 Z2317 109),(R u109 Z2317 109)⟩,Z3045⟩,⟨⟨(R u80 Z755 80),(R (R Z5373 u20 20) u84 84),(R u80 Z755 80),(R u80 Z755 80)⟩,⟨(R u64 Z1624 64),Z6510,(R u64 Z1624 64),(R u64 Z1624 64)⟩,⟨(R u49 Z2526 49),(R (R Z7612 u44 44) u108 108),(R u49 Z2526 49),(R u49 Z2526 49)⟩,Z3394⟩,⟨⟨Z1139,Z5587,Z1139,Z1139⟩,⟨(R Z1869 u108 108),Z6736,(R Z1869 u108 108),(R Z1869 u108 108)⟩,⟨(R u113 Z2719 113),(R (R Z7820 u44 44) u108 108),(R u113 Z2719 113),(R u113 Z2719 113)⟩,Z3677⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z3762,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1181,(R (R Z5652 u63 63) u127 127),Z1181,Z1181⟩,⟨Z1953,Z6773,Z1953,Z1953⟩,Z2774⟩,⟨⟨Z291,(R (R Z5137 u63 63) u127 127),Z291,Z291⟩,⟨Z1356,Z5960,Z1356,Z1356⟩,⟨Z2144,(R (R Z6985 u44 44) u108 108),Z2144,Z2144⟩,(R u113 Z2934 113)⟩,⟨⟨(R u12 Z522 12),(R (R Z5317 u20 20) u84 84),(R u12 Z522 12),(R u12 Z522 12)⟩,⟨(R u93 Z1491 93),Z6200,(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u45 Z2338 45),Z7269,(R u45 Z2338 45),(R u45 Z2338 45)⟩,Z3087⟩,⟨⟨(R (R Z930 u81 81) u84 84),(R (R Z5410 u20 20) u84 84),(R (R Z930 u81 81) u84 84),(R (R Z930 u81 81) u84 84)⟩,⟨Z1756,(R (R Z6574 u44 44) u108 108),Z1756,Z1756⟩,⟨(R u49 Z2579 49),(R (R Z7698 u44 44) u108 108),(R u49 Z2579 49),(R u49 Z2579 49)⟩,Z3489⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3854,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1201,(R (R Z5737 u63 63) u127 127),Z1201,Z1201⟩,⟨(R u39 Z1983 39),Z6845,(R u39 Z1983 39),(R u39 Z1983 39)⟩,Z2817⟩,⟨⟨(R Z347 u72 72),(R (R Z5189 u63 63) u127 127),(R Z347 u72 72),(R Z347 u72 72)⟩,⟨Z1395,Z6006,Z1395,Z1395⟩,⟨Z2187,Z7037,Z2187,Z2187⟩,Z2979⟩,⟨⟨(R u12 Z573 12),(R (R Z5340 u20 20) u84 84),(R u12 Z573 12),(R u12 Z573 12)⟩,⟨(R u29 Z1507 29),Z6404,(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u45 Z2386 45),Z7344,(R u45 Z2386 45),(R u45 Z2386 45)⟩,(R u64 Z3169 64)⟩,⟨⟨(R Z988 u81 81),Z5454,(R Z988 u81 81),(R Z988 u81 81)⟩,⟨(R Z1815 u97 97),(R (R Z6630 u44 44) u108 108),(R Z1815 u97 97),(R Z1815 u97 97)⟩,⟨(R u113 Z2617 113),Z7728,(R u113 Z2617 113),(R u113 Z2617 113)⟩,Z3542⟩⟩,⟨⟨⟨(R u65 Z118 65),(R (R Z5073 u20 20) u84 84),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R Z1251 u72 72),(R (R Z5788 u63 63) u127 127),(R Z1251 u72 72),(R Z1251 u72 72)⟩,⟨(R u39 Z2038 39),Z6870,(R u39 Z2038 39),(R u39 Z2038 39)⟩,(R u64 Z2848 64)⟩,⟨⟨(R (R u8 Z374 8) u16 16),(R (R Z5221 u63 63) u127 127),(R (R u8 Z374 8) u16 16),(R (R u8 Z374 8) u16 16)⟩,⟨Z1414,Z6070,Z1414,Z1414⟩,⟨(R Z2240 u108 108),Z7120,(R Z2240 u108 108),(R Z2240 u108 108)⟩,Z2997⟩,⟨⟨(R Z694 u16 16),(R (R Z5360 u20 20) u84 84),(R Z694 u16 16),(R Z694 u16 16)⟩,⟨(R u29 Z1555 29),Z6462,(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u49 (R (R Z2505 u17 17) u33 33) 49),(R (R Z7505 u44 44) u108 108),(R u49 (R (R Z2505 u17 17) u33 33) 49),(R u49 (R (R Z2505 u17 17) u33 33) 49)⟩,(R u64 Z3283 64)⟩,⟨⟨Z1122,(R (R Z5520 u63 63) u127 127),Z1122,Z1122⟩,⟨Z1848,Z6713,Z1848,Z1848⟩,⟨Z2668,(R (R Z7776 u44 44) u108 108),Z2668,Z2668⟩,Z3632⟩⟩,⟨⟨⟨(R u65 Z221 65),Z5092,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1330,Z5864,Z1330,Z1330⟩,⟨(R (R Z2078 u72 72) u103 103),Z6919,(R (R Z2078 u72 72) u103 103),(R (R Z2078 u72 72) u103 103)⟩,Z2876⟩,⟨⟨Z478,Z5279,Z478,Z478⟩,⟨(R (R Z1465 u76 76) u84 84),Z6134,(R (R Z1465 u76 76) u84 84),(R (R Z1465 u76 76) u84 84)⟩,⟨(R u109 Z2321 109),Z7184,(R u109 Z2321 109),(R u109 Z2321 109)⟩,Z3049⟩,⟨⟨(R u80 Z806 80),(R (R Z5379 u20 20) u84 84),(R u80 Z806 80),(R u80 Z806 80)⟩,⟨(R u80 Z1644 80),Z6520,(R u80 Z1644 80),(R u80 Z1644 80)⟩,⟨(R u49 Z2532 49),Z7644,(R u49 Z2532 49),(R u49 Z2532 49)⟩,Z3433⟩,⟨⟨Z1144,Z5601,Z1144,Z1144⟩,⟨(R u109 Z1905 109),(R (R Z6741 u44 44) u108 108),(R u109 Z1905 109),(R u109 Z1905 109)⟩,Z2734,Z3684⟩⟩⟩,⟨⟨⟨⟨(R u1 Z42 1),Z3793,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1186,(R (R Z5671 u63 63) u127 127),Z1186,Z1186⟩,⟨Z1962,(R (R Z6811 u44 44) u108 108),Z1962,Z1962⟩,Z2778⟩,⟨⟨(R Z295 u72 72),(R (R Z5147 u63 63) u127 127),(R Z295 u72 72),(R Z295 u72 72)⟩,⟨Z1360,Z5976,Z1360,Z1360⟩,⟨(R Z2160 u44 44),(R (R Z6994 u44 44) u108 108),(R Z2160 u44 44),(R Z2160 u44 44)⟩,Z2958⟩,⟨⟨Z554,(R (R Z5323 u20 20) u84 84),Z554,Z554⟩,⟨(R u93 Z1495 93),Z6248,(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u109 Z2358 109),(R (R Z7275 u44 44) u108 108),(R u109 Z2358 109),(R u109 Z2358 109)⟩,(R (R Z3101 u108 108) u128 128)⟩,⟨⟨(R Z934 u81 81),(R (R (R (R Z5414 u20 20) u63 63) u84 84) u127 127),(R Z934 u81 81),(R Z934 u81 81)⟩,⟨(R Z1762 u97 97),Z6586,(R Z1762 u97 97),(R Z1762 u97 97)⟩,⟨(R u49 Z2589 49),Z7706,(R u49 Z2589 49),(R u49 Z2589 49)⟩,Z3496⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3868,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R u8 Z1209 8),Z5745,(R u8 Z1209 8),(R u8 Z1209 8)⟩,⟨(R u39 Z1990 39),Z6853,(R u39 Z1990 39),(R u39 Z1990 39)⟩,(R Z2836 u103 103)⟩,⟨⟨(R (R Z351 u72 72) u103 103),(R (R Z5194 u20 20) u84 84),(R (R Z351 u72 72) u103 103),(R (R Z351 u72 72) u103 103)⟩,⟨Z1402,Z6016,Z1402,Z1402⟩,⟨(R Z2212 u44 44),Z7055,(R Z2212 u44 44),(R Z2212 u44 44)⟩,Z2985⟩,⟨⟨(R (R (R u12 Z590 12) u16 16) u44 44),(R (R Z5345 u20 20) u84 84),(R (R (R u12 Z590 12) u16 16) u44 44),(R (R (R u12 Z590 12) u16 16) u44 44)⟩,⟨(R u93 Z1527 93),Z6416,(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u109 Z2409 109),Z7349,(R u109 Z2409 109),(R u109 Z2409 109)⟩,(R Z3206 u128 128)⟩,⟨⟨(R u93 Z1076 93),(R (R Z5463 u63 63) u127 127),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1821,(R (R Z6640 u44 44) u108 108),Z1821,Z1821⟩,⟨Z2645,(R (R Z7741 u44 44) u108 108),Z2645,Z2645⟩,Z3570⟩⟩,⟨⟨⟨(R u65 Z128 65),(R (R Z5077 u20 20) u84 84),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R u29 Z1255 29),(R (R Z5810 u63 63) u127 127),(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨(R u8 Z2043 8),Z6890,(R u8 Z2043 8),(R u8 Z2043 8)⟩,Z2853⟩,⟨⟨(R (R u8 Z379 8) u16 16),(R (R Z5234 u63 63) u127 127),(R (R u8 Z379 8) u16 16),(R (R u8 Z379 8) u16 16)⟩,⟨(R u12 Z1425 12),Z6081,(R u12 Z1425 12),(R u12 Z1425 12)⟩,⟨(R u45 Z2302 45),Z7129,(R u45 Z2302 45),(R u45 Z2302 45)⟩,(R Z3022 u63 63)⟩,⟨⟨(R u80 Z709 80),(R (R Z5364 u20 20) u84 84),(R u80 Z709 80),(R u80 Z709 80)⟩,⟨(R u29 Z1567 29),Z6472,(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u113 Z2511 113),(R (R Z7539 u44 44) u108 108),(R u113 Z2511 113),(R u113 Z2511 113)⟩,Z3318⟩,⟨⟨Z1128,(R (R Z5541 u63 63) u127 127),Z1128,Z1128⟩,⟨Z1856,Z6719,Z1856,Z1856⟩,⟨(R Z2677 u84 84),(R (R Z7780 u44 44) u108 108),(R Z2677 u84 84),(R Z2677 u84 84)⟩,Z3642⟩⟩,⟨⟨⟨(R u65 Z233 65),Z5104,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1341,(R (R Z5868 u63 63) u127 127),Z1341,Z1341⟩,⟨(R Z2082 u72 72),Z6950,(R Z2082 u72 72),(R Z2082 u72 72)⟩,Z2885⟩,⟨⟨Z502,(R (R Z5297 u63 63) u127 127),Z502,Z502⟩,⟨(R u29 Z1473 29),(R (R Z6142 u44 44) u108 108),(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u109 Z2325 109),(R (R Z7231 u44 44) u108 108),(R u109 Z2325 109),(R u109 Z2325 109)⟩,(R u64 Z3053 64)⟩,⟨⟨(R u80 (R (R Z824 u72 72) u76 76) 80),(R (R Z5386 u20 20) u84 84),(R u80 (R (R Z824 u72 72) u76 76) 80),(R u80 (R (R Z824 u72 72) u76 76) 80)⟩,⟨Z1712,Z6538,Z1712,Z1712⟩,⟨(R u113 Z2552 113),(R (R Z7653 u44 44) u108 108),(R u113 Z2552 113),(R u113 Z2552 113)⟩,Z3451⟩,⟨⟨Z1148,Z5610,Z1148,Z1148⟩,⟨Z1924,Z6745,Z1924,Z1924⟩,Z2754,Z3715⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z20 65),Z3737,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1169,Z5634,Z1169,Z1169⟩,⟨Z1940,Z6761,Z1940,Z1940⟩,Z2764⟩,⟨⟨(R u8 Z262 8),Z5117,(R u8 Z262 8),(R u8 Z262 8)⟩,⟨Z1347,Z5883,Z1347,Z1347⟩,⟨(R u109 Z2115 109),(R (R Z6964 u44 44) u108 108),(R u109 Z2115 109),(R u109 Z2115 109)⟩,(R Z2891 u128 128)⟩,⟨⟨(R Z507 u76 76),Z5310,(R Z507 u76 76),(R Z507 u76 76)⟩,⟨(R u93 Z1484 93),Z6156,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u45 Z2331 45),Z7240,(R u45 Z2331 45),(R u45 Z2331 45)⟩,Z3061⟩,⟨⟨(R (R Z905 u17 17) u20 20),(R (R Z5399 u20 20) u84 84),(R (R Z905 u17 17) u20 20),(R (R Z905 u17 17) u20 20)⟩,⟨Z1749,Z6552,Z1749,Z1749⟩,⟨(R u113 Z2557 113),Z7673,(R u113 Z2557 113),(R u113 Z2557 113)⟩,Z3458⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3813,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1194,(R (R Z5697 u63 63) u127 127),Z1194,Z1194⟩,⟨Z1970,Z6830,Z1970,Z1970⟩,Z2783⟩,⟨⟨Z300,(R (R Z5164 u63 63) u127 127),Z300,Z300⟩,⟨Z1388,Z5992,Z1388,Z1388⟩,⟨Z2179,(R (R Z7009 u44 44) u108 108),Z2179,Z2179⟩,Z2969⟩,⟨⟨(R Z559 u76 76),(R (R Z5329 u20 20) u84 84),(R Z559 u76 76),(R Z559 u76 76)⟩,⟨Z1500,Z6276,Z1500,Z1500⟩,⟨(R u109 Z2363 109),Z7323,(R u109 Z2363 109),(R u109 Z2363 109)⟩,(R u45 (R u29 Z3115 29) 45)⟩,⟨⟨Z979,(R (R Z5430 u63 63) u127 127),Z979,Z979⟩,⟨Z1799,(R (R Z6602 u44 44) u108 108),Z1799,Z1799⟩,⟨(R u113 Z2604 113),(R (R Z7713 u44 44) u108 108),(R u113 Z2604 113),(R u113 Z2604 113)⟩,Z3506⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3889,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R Z1223 u20 20),Z5750,(R Z1223 u20 20),(R Z1223 u20 20)⟩,⟨(R u39 Z2001 39),Z6860,(R u39 Z2001 39),(R u39 Z2001 39)⟩,Z2841⟩,⟨⟨(R u8 Z359 8),(R (R Z5201 u20 20) u84 84),(R u8 Z359 8),(R u8 Z359 8)⟩,⟨Z1407,Z6032,Z1407,Z1407⟩,⟨Z2231,Z7064,Z2231,Z2231⟩,Z2990⟩,⟨⟨(R u109 (R u93 Z654 93) 109),(R (R (R (R Z5351 u20 20) u63 63) u84 84) u127 127),(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨(R u93 Z1532 93),Z6432,(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u80 Z2470 80),Z7371,(R u80 Z2470 80),(R u80 Z2470 80)⟩,(R u64 Z3276 64)⟩,⟨⟨(R Z1091 u81 81),Z5490,(R Z1091 u81 81),(R Z1091 u81 81)⟩,⟨Z1830,Z6664,Z1830,Z1830⟩,⟨(R Z2653 u20 20),(R (R Z7749 u44 44) u108 108),(R Z2653 u20 20),(R Z2653 u20 20)⟩,Z3614⟩⟩,⟨⟨⟨(R u12 (R u8 Z152 8) 12),(R (R Z5084 u20 20) u84 84),(R u12 (R u8 Z152 8) 12),(R u12 (R u8 Z152 8) 12)⟩,⟨(R u93 Z1293 93),(R (R Z5842 u63 63) u127 127),(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨(R u8 Z2048 8),Z6896,(R u8 Z2048 8),(R u8 Z2048 8)⟩,Z2859⟩,⟨⟨(R u65 Z447 65),Z5254,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1443,Z6106,Z1443,Z1443⟩,⟨(R u109 Z2314 109),(R (R Z7152 u44 44) u108 108),(R u109 Z2314 109),(R u109 Z2314 109)⟩,Z3034⟩,⟨⟨(R Z746 u16 16),(R (R Z5370 u20 20) u84 84),(R Z746 u16 16),(R Z746 u16 16)⟩,⟨(R u93 Z1591 93),Z6494,(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u49 Z2523 49),(R (R Z7590 u44 44) u108 108),(R u49 Z2523 49),(R u49 Z2523 49)⟩,Z3339⟩,⟨⟨Z1135,(R (R Z5583 u63 63) u127 127),Z1135,Z1135⟩,⟨(R Z1866 u108 108),Z6727,(R Z1866 u108 108),(R Z1866 u108 108)⟩,⟨(R u113 Z2708 113),(R (R Z7801 u44 44) u108 108),(R u113 Z2708 113),(R u113 Z2708 113)⟩,Z3671⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3759,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1178,Z5647,Z1178,Z1178⟩,⟨Z1946,Z6770,Z1946,Z1946⟩,Z2771⟩,⟨⟨Z282,Z5125,Z282,Z282⟩,⟨Z1353,Z5954,Z1353,Z1353⟩,⟨(R u109 Z2128 109),(R (R Z6975 u44 44) u108 108),(R u109 Z2128 109),(R u109 Z2128 109)⟩,(R u113 Z2927 113)⟩,⟨⟨Z512,(R (R Z5314 u20 20) u84 84),Z512,Z512⟩,⟨(R u93 Z1488 93),Z6186,(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u45 Z2335 45),(R (R Z7258 u44 44) u108 108),(R u45 Z2335 45),(R u45 Z2335 45)⟩,(R u64 Z3070 64)⟩,⟨⟨Z926,(R (R Z5406 u20 20) u84 84),Z926,Z926⟩,⟨Z1753,Z6564,Z1753,Z1753⟩,⟨(R u49 Z2576 49),(R (R Z7690 u44 44) u108 108),(R u49 Z2576 49),(R u49 Z2576 49)⟩,Z3464⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3830,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1198,Z5722,Z1198,Z1198⟩,⟨Z1974,Z6837,Z1974,Z1974⟩,Z2787⟩,⟨⟨(R u39 Z320 39),Z5176,(R u39 Z320 39),(R u39 Z320 39)⟩,⟨Z1392,Z6000,Z1392,Z1392⟩,⟨(R Z2184 u108 108),(R (R Z7019 u44 44) u108 108),(R Z2184 u108 108),(R Z2184 u108 108)⟩,Z2975⟩,⟨⟨(R Z563 u76 76),(R (R Z5337 u20 20) u84 84),(R Z563 u76 76),(R Z563 u76 76)⟩,⟨(R u29 Z1504 29),Z6362,(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨Z2382,(R (R Z7336 u44 44) u108 108),Z2382,Z2382⟩,(R u109 (R u93 Z3150 93) 109)⟩,⟨⟨(R (R Z984 u81 81) u84 84),(R (R Z5442 u63 63) u127 127),(R (R Z984 u81 81) u84 84),(R (R Z984 u81 81) u84 84)⟩,⟨(R (R Z1812 u97 97) u103 103),Z6614,(R (R Z1812 u97 97) u103 103),(R (R Z1812 u97 97) u103 103)⟩,⟨(R u113 Z2614 113),Z7718,(R u113 Z2614 113),(R u113 Z2614 113)⟩,Z3533⟩⟩,⟨⟨⟨(R u65 Z115 65),Z5061,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1242,(R (R Z5782 u63 63) u127 127),Z1242,Z1242⟩,⟨(R u39 Z2033 39),(R (R Z6865 u44 44) u108 108),(R u39 Z2033 39),(R u39 Z2033 39)⟩,(R u64 Z2845 64)⟩,⟨⟨(R u8 Z366 8),Z5213,(R u8 Z366 8),(R u8 Z366 8)⟩,⟨Z1411,Z6060,Z1411,Z1411⟩,⟨(R Z2237 u108 108),Z7110,(R Z2237 u108 108),(R Z2237 u108 108)⟩,Z2994⟩,⟨⟨Z671,(R (R Z5357 u20 20) u84 84),Z671,Z671⟩,⟨(R u93 Z1536 93),Z6456,(R u93 Z1536 93),(R u93 Z1536 93)⟩,⟨(R u49 Z2492 49),(R (R Z7380 u44 44) u108 108),(R u49 Z2492 49),(R u49 Z2492 49)⟩,(R u64 Z3280 64)⟩,⟨⟨Z1111,(R (R Z5505 u63 63) u127 127),Z1111,Z1111⟩,⟨(R Z1844 u44 44),Z6692,(R Z1844 u44 44),(R Z1844 u44 44)⟩,⟨Z2662,Z7770,Z2662,Z2662⟩,Z3618⟩⟩,⟨⟨⟨(R (R Z190 u72 72) u84 84),Z5088,(R (R Z190 u72 72) u84 84),(R (R Z190 u72 72) u84 84)⟩,⟨Z1321,(R (R Z5861 u63 63) u127 127),Z1321,Z1321⟩,⟨Z2068,Z6908,Z2068,Z2068⟩,Z2870⟩,⟨⟨(R u12 Z471 12),(R (R Z5267 u63 63) u127 127),(R u12 Z471 12),(R u12 Z471 12)⟩,⟨(R Z1462 u76 76),Z6124,(R Z1462 u76 76),(R Z1462 u76 76)⟩,⟨(R u109 Z2318 109),Z7176,(R u109 Z2318 109),(R u109 Z2318 109)⟩,(R Z3046 u127 127)⟩,⟨⟨(R u80 Z756 80),(R (R Z5375 u20 20) u84 84),(R u80 Z756 80),(R u80 Z756 80)⟩,⟨(R Z1627 u16 16),Z6512,(R Z1627 u16 16),(R Z1627 u16 16)⟩,⟨(R u49 Z2528 49),(R (R Z7614 u44 44) u108 108),(R u49 Z2528 49),(R u49 Z2528 49)⟩,Z3395⟩,⟨⟨Z1140,Z5589,Z1140,Z1140⟩,⟨(R Z1870 u108 108),Z6737,(R Z1870 u108 108),(R Z1870 u108 108)⟩,⟨(R u113 Z2720 113),(R (R Z7821 u44 44) u108 108),(R u113 Z2720 113),(R u113 Z2720 113)⟩,Z3679⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z3763,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1182,Z5660,Z1182,Z1182⟩,⟨Z1954,(R (R Z6799 u44 44) u108 108),Z1954,Z1954⟩,Z2775⟩,⟨⟨Z292,Z5141,Z292,Z292⟩,⟨Z1357,Z5962,Z1357,Z1357⟩,⟨Z2156,Z6990,Z2156,Z2156⟩,(R u113 Z2939 113)⟩,⟨⟨Z531,(R (R Z5318 u20 20) u84 84),Z531,Z531⟩,⟨(R u93 Z1492 93),(R (R Z6206 u44 44) u108 108),(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u45 Z2339 45),(R (R Z7272 u44 44) u108 108),(R u45 Z2339 45),(R u45 Z2339 45)⟩,Z3093⟩,⟨⟨(R (R Z931 u81 81) u84 84),(R (R (R (R Z5411 u20 20) u63 63) u84 84) u127 127),(R (R Z931 u81 81) u84 84),(R (R Z931 u81 81) u84 84)⟩,⟨(R Z1759 u97 97),(R (R Z6576 u44 44) u108 108),(R Z1759 u97 97),(R Z1759 u97 97)⟩,⟨(R u49 Z2586 49),Z7701,(R u49 Z2586 49),(R u49 Z2586 49)⟩,Z3491⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3855,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1203,(R (R Z5742 u63 63) u127 127),Z1203,Z1203⟩,⟨(R u39 Z1984 39),Z6846,(R u39 Z1984 39),(R u39 Z1984 39)⟩,Z2820⟩,⟨⟨(R (R Z348 u72 72) u103 103),(R (R Z5191 u63 63) u127 127),(R (R Z348 u72 72) u103 103),(R (R Z348 u72 72) u103 103)⟩,⟨Z1396,Z6008,Z1396,Z1396⟩,⟨(R Z2188 u108 108),Z7045,(R Z2188 u108 108),(R Z2188 u108 108)⟩,Z2982⟩,⟨⟨(R u12 Z579 12),(R (R Z5341 u20 20) u84 84),(R u12 Z579 12),(R u12 Z579 12)⟩,⟨(R u29 Z1508 29),Z6408,(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u45 (R u39 Z2393 39) 45),Z7345,(R u45 (R u39 Z2393 39) 45),(R u45 (R u39 Z2393 39) 45)⟩,Z3183⟩,⟨⟨Z1042,Z5457,Z1042,Z1042⟩,⟨(R (R Z1817 u97 97) u103 103),(R (R Z6632 u44 44) u108 108),(R (R Z1817 u97 97) u103 103),(R (R Z1817 u97 97) u103 103)⟩,⟨Z2626,Z7733,Z2626,Z2626⟩,Z3547⟩⟩,⟨⟨⟨(R u65 Z125 65),(R (R Z5074 u20 20) u84 84),(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R (R Z1252 u72 72) u84 84),Z5800,(R (R Z1252 u72 72) u84 84),(R (R Z1252 u72 72) u84 84)⟩,⟨(R u39 (R u8 Z2039 8) 39),Z6884,(R u39 (R u8 Z2039 8) 39),(R u39 (R u8 Z2039 8) 39)⟩,(R u64 Z2849 64)⟩,⟨⟨(R (R u8 Z375 8) u16 16),Z5224,(R (R u8 Z375 8) u16 16),(R (R u8 Z375 8) u16 16)⟩,⟨(R u12 Z1416 12),(R (R Z6074 u44 44) u108 108),(R u12 Z1416 12),(R u12 Z1416 12)⟩,⟨Z2241,(R (R Z7121 u44 44) u108 108),Z2241,Z2241⟩,Z2998⟩,⟨⟨(R Z695 u16 16),(R (R Z5361 u20 20) u84 84),(R Z695 u16 16),(R Z695 u16 16)⟩,⟨(R u29 Z1556 29),Z6464,(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u113 Z2506 113),(R (R Z7515 u44 44) u108 108),(R u113 Z2506 113),(R u113 Z2506 113)⟩,(R u64 Z3284 64)⟩,⟨⟨Z1124,Z5523,Z1124,Z1124⟩,⟨Z1850,Z6714,Z1850,Z1850⟩,⟨Z2671,(R (R Z7777 u44 44) u108 108),Z2671,Z2671⟩,Z3633⟩⟩,⟨⟨⟨(R u65 Z226 65),Z5093,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1335,(R (R Z5865 u63 63) u127 127),Z1335,Z1335⟩,⟨(R (R Z2079 u72 72) u103 103),(R (R Z6925 u44 44) u108 108),(R (R Z2079 u72 72) u103 103),(R (R Z2079 u72 72) u103 103)⟩,Z2878⟩,⟨⟨Z491,Z5281,Z491,Z491⟩,⟨(R u29 Z1468 29),Z6136,(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u109 Z2322 109),Z7227,(R u109 Z2322 109),(R u109 Z2322 109)⟩,(R Z3050 u127 127)⟩,⟨⟨(R u80 Z807 80),(R (R Z5380 u20 20) u84 84),(R u80 Z807 80),(R u80 Z807 80)⟩,⟨(R u80 Z1646 80),Z6528,(R u80 Z1646 80),(R u80 Z1646 80)⟩,⟨(R u113 Z2549 113),(R (R Z7645 u44 44) u108 108),(R u113 Z2549 113),(R u113 Z2549 113)⟩,Z3434⟩,⟨⟨Z1145,Z5604,Z1145,Z1145⟩,⟨(R u109 Z1906 109),Z6742,(R u109 Z1906 109),(R u109 Z1906 109)⟩,Z2748,Z3707⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),Z3794,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1187,Z5674,Z1187,Z1187⟩,⟨Z1963,Z6818,Z1963,Z1963⟩,Z2779⟩,⟨⟨(R Z296 u72 72),Z5150,(R Z296 u72 72),(R Z296 u72 72)⟩,⟨Z1368,Z5980,Z1368,Z1368⟩,⟨(R Z2162 u44 44),Z6996,(R Z2162 u44 44),(R Z2162 u44 44)⟩,Z2959⟩,⟨⟨Z555,(R (R Z5324 u20 20) u84 84),Z555,Z555⟩,⟨(R u93 Z1496 93),Z6250,(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u109 Z2359 109),Z7309,(R u109 Z2359 109),(R u109 Z2359 109)⟩,(R Z3102 u108 108)⟩,⟨⟨Z936,(R (R Z5415 u20 20) u84 84),Z936,Z936⟩,⟨(R Z1763 u97 97),Z6588,(R Z1763 u97 97),(R Z1763 u97 97)⟩,⟨(R u49 Z2590 49),Z7707,(R u49 Z2590 49),(R u49 Z2590 49)⟩,Z3498⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3875,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R u8 Z1211 8),(R (R Z5746 u63 63) u127 127),(R u8 Z1211 8),(R u8 Z1211 8)⟩,⟨(R u39 Z1994 39),Z6854,(R u39 Z1994 39),(R u39 Z1994 39)⟩,(R (R Z2837 u103 103) u127 127)⟩,⟨⟨(R Z352 u103 103),(R (R Z5195 u20 20) u84 84),(R Z352 u103 103),(R Z352 u103 103)⟩,⟨Z1403,Z6018,Z1403,Z1403⟩,⟨(R Z2213 u44 44),Z7056,(R Z2213 u44 44),(R Z2213 u44 44)⟩,Z2986⟩,⟨⟨(R (R (R u12 Z591 12) u16 16) u44 44),(R (R Z5347 u20 20) u84 84),(R (R (R u12 Z591 12) u16 16) u44 44),(R (R (R u12 Z591 12) u16 16) u44 44)⟩,⟨(R u93 Z1528 93),Z6418,(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u109 Z2412 109),Z7351,(R u109 Z2412 109),(R u109 Z2412 109)⟩,(R Z3207 u128 128)⟩,⟨⟨(R u93 Z1077 93),Z5464,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1822,(R (R Z6644 u44 44) u108 108),Z1822,Z1822⟩,⟨Z2649,Z7742,Z2649,Z2649⟩,Z3575⟩⟩,⟨⟨⟨(R u65 Z129 65),(R (R Z5078 u20 20) u84 84),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R u93 Z1281 93),Z5811,(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z2044,Z6892,Z2044,Z2044⟩,(R u64 Z2854 64)⟩,⟨⟨(R u65 Z434 65),Z5235,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1426,Z6088,Z1426,Z1426⟩,⟨(R u45 Z2303 45),(R (R Z7130 u44 44) u108 108),(R u45 Z2303 45),(R u45 Z2303 45)⟩,(R Z3024 u63 63)⟩,⟨⟨(R u80 Z711 80),(R (R Z5366 u20 20) u84 84),(R u80 Z711 80),(R u80 Z711 80)⟩,⟨(R u93 Z1580 93),Z6476,(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u113 Z2512 113),(R (R Z7546 u44 44) u108 108),(R u113 Z2512 113),(R u113 Z2512 113)⟩,Z3328⟩,⟨⟨Z1131,(R (R Z5550 u63 63) u127 127),Z1131,Z1131⟩,⟨Z1857,Z6720,Z1857,Z1857⟩,⟨(R Z2678 u84 84),(R (R Z7797 u44 44) u108 108),(R Z2678 u84 84),(R Z2678 u84 84)⟩,Z3644⟩⟩,⟨⟨⟨(R u65 Z239 65),Z5113,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1342,Z5869,Z1342,Z1342⟩,⟨Z2083,(R (R Z6952 u44 44) u108 108),Z2083,Z2083⟩,(R Z2887 u128 128)⟩,⟨⟨Z503,Z5299,Z503,Z503⟩,⟨(R u29 Z1474 29),(R (R Z6144 u44 44) u108 108),(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R u109 Z2326 109),Z7232,(R u109 Z2326 109),(R u109 Z2326 109)⟩,Z3054⟩,⟨⟨(R u80 (R (R Z825 u72 72) u76 76) 80),(R (R Z5388 u20 20) u84 84),(R u80 (R (R Z825 u72 72) u76 76) 80),(R u80 (R (R Z825 u72 72) u76 76) 80)⟩,⟨Z1723,Z6540,Z1723,Z1723⟩,⟨(R u113 Z2553 113),(R (R Z7660 u44 44) u108 108),(R u113 Z2553 113),(R u113 Z2553 113)⟩,Z3452⟩,⟨⟨Z1154,Z5618,Z1154,Z1154⟩,⟨Z1930,Z6752,Z1930,Z1930⟩,Z2757,Z3716⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z3738,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1172,Z5636,Z1172,Z1172⟩,⟨Z1941,Z6766,Z1941,Z1941⟩,Z2768⟩,⟨⟨(R u8 Z263 8),Z5118,(R u8 Z263 8),(R u8 Z263 8)⟩,⟨Z1348,Z5902,Z1348,Z1348⟩,⟨(R u109 Z2116 109),Z6966,(R u109 Z2116 109),(R u109 Z2116 109)⟩,(R Z2892 u128 128)⟩,⟨⟨(R Z508 u76 76),(R (R Z5311 u63 63) u127 127),(R Z508 u76 76),(R Z508 u76 76)⟩,⟨(R u93 Z1485 93),Z6160,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u45 Z2332 45),(R (R Z7241 u44 44) u108 108),(R u45 Z2332 45),(R u45 Z2332 45)⟩,(R u64 Z3063 64)⟩,⟨⟨(R (R Z906 u17 17) u20 20),(R (R Z5400 u20 20) u84 84),(R (R Z906 u17 17) u20 20),(R (R Z906 u17 17) u20 20)⟩,⟨Z1750,Z6554,Z1750,Z1750⟩,⟨(R u113 Z2558 113),Z7674,(R u113 Z2558 113),(R u113 Z2558 113)⟩,Z3460⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3818,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1195,(R (R Z5704 u63 63) u127 127),Z1195,Z1195⟩,⟨Z1971,Z6831,Z1971,Z1971⟩,Z2784⟩,⟨⟨(R u8 Z308 8),Z5172,(R u8 Z308 8),(R u8 Z308 8)⟩,⟨Z1389,Z5994,Z1389,Z1389⟩,⟨Z2180,Z7013,Z2180,Z2180⟩,Z2970⟩,⟨⟨(R Z560 u76 76),(R (R Z5330 u20 20) u84 84),(R Z560 u76 76),(R Z560 u76 76)⟩,⟨(R u29 Z1501 29),Z6278,(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u109 Z2364 109),Z7328,(R u109 Z2364 109),(R u109 Z2364 109)⟩,(R u45 (R u29 Z3124 29) 45)⟩,⟨⟨Z980,Z5432,Z980,Z980⟩,⟨Z1800,(R (R Z6603 u44 44) u108 108),Z1800,Z1800⟩,⟨(R u113 Z2605 113),(R (R Z7714 u44 44) u108 108),(R u113 Z2605 113),(R u113 Z2605 113)⟩,Z3528⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3890,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨Z1229,(R (R Z5751 u63 63) u127 127),Z1229,Z1229⟩,⟨(R u39 Z2002 39),Z6861,(R u39 Z2002 39),(R u39 Z2002 39)⟩,(R u64 Z2842 64)⟩,⟨⟨(R u8 Z360 8),(R (R Z5204 u20 20) u84 84),(R u8 Z360 8),(R u8 Z360 8)⟩,⟨Z1408,Z6038,Z1408,Z1408⟩,⟨Z2232,(R (R Z7088 u44 44) u108 108),Z2232,Z2232⟩,Z2991⟩,⟨⟨(R u109 (R u93 Z660 93) 109),(R (R Z5352 u20 20) u84 84),(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u93 Z1533 93),Z6436,(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u80 Z2476 80),(R (R Z7377 u44 44) u108 108),(R u80 Z2476 80),(R u80 Z2476 80)⟩,(R u64 Z3277 64)⟩,⟨⟨Z1095,(R (R Z5493 u63 63) u127 127),Z1095,Z1095⟩,⟨Z1831,Z6668,Z1831,Z1831⟩,⟨(R Z2654 u20 20),(R (R Z7750 u44 44) u108 108),(R Z2654 u20 20),(R Z2654 u20 20)⟩,Z3615⟩⟩,⟨⟨⟨(R u12 (R u8 Z159 8) 12),(R (R Z5085 u20 20) u84 84),(R u12 (R u8 Z159 8) 12),(R u12 (R u8 Z159 8) 12)⟩,⟨(R u93 Z1299 93),(R (R Z5849 u63 63) u127 127),(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨(R u8 Z2049 8),Z6901,(R u8 Z2049 8),(R u8 Z2049 8)⟩,(R u64 Z2860 64)⟩,⟨⟨(R u65 Z452 65),(R (R Z5257 u63 63) u127 127),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1446,Z6114,Z1446,Z1446⟩,⟨(R u109 Z2315 109),(R (R Z7154 u44 44) u108 108),(R u109 Z2315 109),(R u109 Z2315 109)⟩,Z3035⟩,⟨⟨(R Z747 u16 16),(R (R Z5371 u20 20) u84 84),(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R u93 Z1593 93),Z6496,(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u49 Z2524 49),(R (R Z7598 u44 44) u108 108),(R u49 Z2524 49),(R u49 Z2524 49)⟩,Z3392⟩,⟨⟨Z1136,(R (R Z5585 u63 63) u127 127),Z1136,Z1136⟩,⟨Z1867,Z6732,Z1867,Z1867⟩,⟨(R u113 Z2713 113),(R (R Z7818 u44 44) u108 108),(R u113 Z2713 113),(R u113 Z2713 113)⟩,Z3672⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u81 81) u97 97),Z3760,(R (R (R u65 Z34 65) u81 81) u97 97),(R (R (R u65 Z34 65) u81 81) u97 97)⟩,⟨Z1179,(R (R Z5649 u63 63) u127 127),Z1179,Z1179⟩,⟨Z1948,Z6771,Z1948,Z1948⟩,Z2772⟩,⟨⟨Z283,(R (R Z5126 u63 63) u127 127),Z283,Z283⟩,⟨Z1354,Z5956,Z1354,Z1354⟩,⟨(R Z2133 u97 97),Z6976,(R Z2133 u97 97),(R Z2133 u97 97)⟩,(R u113 Z2928 113)⟩,⟨⟨(R u12 Z518 12),(R (R Z5315 u20 20) u84 84),(R u12 Z518 12),(R u12 Z518 12)⟩,⟨(R u93 Z1489 93),Z6194,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u45 Z2336 45),(R (R Z7265 u44 44) u108 108),(R u45 Z2336 45),(R u45 Z2336 45)⟩,Z3080⟩,⟨⟨Z927,(R (R (R (R Z5407 u20 20) u63 63) u84 84) u127 127),Z927,Z927⟩,⟨Z1754,Z6570,Z1754,Z1754⟩,⟨(R u49 Z2577 49),Z7691,(R u49 Z2577 49),(R u49 Z2577 49)⟩,Z3465⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3847,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1199,(R (R Z5724 u63 63) u127 127),Z1199,Z1199⟩,⟨Z1975,Z6840,Z1975,Z1975⟩,(R u39 Z2797 39)⟩,⟨⟨Z340,(R (R Z5177 u63 63) u127 127),Z340,Z340⟩,⟨Z1393,(R (R Z6002 u44 44) u108 108),Z1393,Z1393⟩,⟨(R Z2185 u108 108),(R (R Z7020 u44 44) u108 108),(R Z2185 u108 108),(R Z2185 u108 108)⟩,Z2976⟩,⟨⟨(R u12 Z567 12),(R (R Z5338 u20 20) u84 84),(R u12 Z567 12),(R u12 Z567 12)⟩,⟨(R u29 Z1505 29),Z6366,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u45 Z2383 45),Z7337,(R u45 Z2383 45),(R u45 Z2383 45)⟩,(R u109 (R u93 Z3151 93) 109)⟩,⟨⟨(R (R Z985 u81 81) u84 84),Z5445,(R (R Z985 u81 81) u84 84),(R (R Z985 u81 81) u84 84)⟩,⟨(R (R Z1813 u97 97) u103 103),Z6616,(R (R Z1813 u97 97) u103 103),(R (R Z1813 u97 97) u103 103)⟩,⟨(R u113 Z2615 113),Z7719,(R u113 Z2615 113),(R u113 Z2615 113)⟩,Z3534⟩⟩,⟨⟨⟨(R u65 Z116 65),Z5064,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R (R Z1248 u72 72) u84 84),Z5784,(R (R Z1248 u72 72) u84 84),(R (R Z1248 u72 72) u84 84)⟩,⟨(R u39 (R u8 Z2034 8) 39),(R (R Z6866 u44 44) u108 108),(R u39 (R u8 Z2034 8) 39),(R u39 (R u8 Z2034 8) 39)⟩,Z2846⟩,⟨⟨(R u8 Z369 8),Z5218,(R u8 Z369 8),(R u8 Z369 8)⟩,⟨Z1412,Z6064,Z1412,Z1412⟩,⟨(R Z2238 u108 108),(R (R Z7111 u44 44) u108 108),(R Z2238 u108 108),(R Z2238 u108 108)⟩,Z2995⟩,⟨⟨(R Z692 u16 16),(R (R Z5358 u20 20) u84 84),(R Z692 u16 16),(R Z692 u16 16)⟩,⟨Z1553,Z6458,Z1553,Z1553⟩,⟨(R u49 Z2496 49),(R (R Z7381 u44 44) u108 108),(R u49 Z2496 49),(R u49 Z2496 49)⟩,(R u64 Z3281 64)⟩,⟨⟨Z1114,(R (R Z5507 u63 63) u127 127),Z1114,Z1114⟩,⟨Z1845,Z6696,Z1845,Z1845⟩,⟨Z2665,Z7773,Z2665,Z2665⟩,Z3619⟩⟩,⟨⟨⟨(R (R (R Z192 u72 72) u76 76) u84 84),Z5090,(R (R (R Z192 u72 72) u76 76) u84 84),(R (R (R Z192 u72 72) u76 76) u84 84)⟩,⟨Z1322,(R (R Z5862 u63 63) u127 127),Z1322,Z1322⟩,⟨Z2070,Z6909,Z2070,Z2070⟩,Z2872⟩,⟨⟨(R u12 Z472 12),Z5271,(R u12 Z472 12),(R u12 Z472 12)⟩,⟨(R (R Z1463 u76 76) u84 84),Z6130,(R (R Z1463 u76 76) u84 84),(R (R Z1463 u76 76) u84 84)⟩,⟨(R u109 Z2319 109),Z7180,(R u109 Z2319 109),(R u109 Z2319 109)⟩,(R Z3047 u127 127)⟩,⟨⟨Z767,(R (R Z5377 u20 20) u84 84),Z767,Z767⟩,⟨(R u80 Z1638 80),Z6516,(R u80 Z1638 80),(R u80 Z1638 80)⟩,⟨(R u49 Z2530 49),Z7635,(R u49 Z2530 49),(R u49 Z2530 49)⟩,Z3397⟩,⟨⟨Z1142,Z5591,Z1142,Z1142⟩,⟨Z1871,Z6738,Z1871,Z1871⟩,⟨(R u113 Z2726 113),(R (R Z7830 u44 44) u108 108),(R u113 Z2726 113),(R u113 Z2726 113)⟩,Z3680⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z3764,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1183,(R (R Z5662 u63 63) u127 127),Z1183,Z1183⟩,⟨Z1960,Z6809,Z1960,Z1960⟩,Z2776⟩,⟨⟨Z293,Z5144,Z293,Z293⟩,⟨Z1358,Z5964,Z1358,Z1358⟩,⟨(R Z2158 u44 44),Z6992,(R Z2158 u44 44),(R Z2158 u44 44)⟩,Z2942⟩,⟨⟨Z550,(R (R Z5320 u20 20) u84 84),Z550,Z550⟩,⟨(R u93 Z1493 93),(R (R Z6208 u44 44) u108 108),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u109 Z2356 109),(R (R Z7273 u44 44) u108 108),(R u109 Z2356 109),(R u109 Z2356 109)⟩,(R (R Z3099 u108 108) u128 128)⟩,⟨⟨(R (R Z932 u81 81) u84 84),(R (R Z5412 u20 20) u84 84),(R (R Z932 u81 81) u84 84),(R (R Z932 u81 81) u84 84)⟩,⟨(R Z1760 u97 97),Z6580,(R Z1760 u97 97),(R Z1760 u97 97)⟩,⟨(R u49 Z2587 49),Z7703,(R u49 Z2587 49),(R u49 Z2587 49)⟩,Z3493⟩⟩,⟨⟨⟨Z87,Z3861,Z87,Z87⟩,⟨(R u8 Z1204 8),Z5743,(R u8 Z1204 8),(R u8 Z1204 8)⟩,⟨(R u39 Z1987 39),Z6848,(R u39 Z1987 39),(R u39 Z1987 39)⟩,(R (R Z2834 u103 103) u127 127)⟩,⟨⟨(R (R Z349 u72 72) u103 103),(R (R Z5192 u63 63) u127 127),(R (R Z349 u72 72) u103 103),(R (R Z349 u72 72) u103 103)⟩,⟨Z1400,Z6012,Z1400,Z1400⟩,⟨Z2189,(R (R Z7046 u44 44) u108 108),Z2189,Z2189⟩,Z2983⟩,⟨⟨(R (R (R u12 Z587 12) u16 16) u44 44),(R (R Z5342 u20 20) u84 84),(R (R (R u12 Z587 12) u16 16) u44 44),(R (R (R u12 Z587 12) u16 16) u44 44)⟩,⟨(R u29 Z1509 29),Z6412,(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u45 Z2395 45),(R (R Z7346 u44 44) u108 108),(R u45 Z2395 45),(R u45 Z2395 45)⟩,Z3202⟩,⟨⟨(R u29 Z1044 29),Z5460,(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z1818,(R (R Z6634 u44 44) u108 108),Z1818,Z1818⟩,⟨Z2628,(R (R Z7734 u44 44) u108 108),Z2628,Z2628⟩,Z3564⟩⟩,⟨⟨⟨(R u65 Z126 65),(R (R Z5075 u20 20) u84 84),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R (R Z1253 u72 72) u84 84),(R (R Z5801 u63 63) u127 127),(R (R Z1253 u72 72) u84 84),(R (R Z1253 u72 72) u84 84)⟩,⟨(R u39 (R u8 Z2040 8) 39),Z6885,(R u39 (R u8 Z2040 8) 39),(R u39 (R u8 Z2040 8) 39)⟩,(R u64 Z2851 64)⟩,⟨⟨(R (R u8 Z377 8) u16 16),Z5231,(R (R u8 Z377 8) u16 16),(R (R u8 Z377 8) u16 16)⟩,⟨(R u12 Z1419 12),(R (R Z6076 u44 44) u108 108),(R u12 Z1419 12),(R u12 Z1419 12)⟩,⟨(R u45 Z2298 45),Z7124,(R u45 Z2298 45),(R u45 Z2298 45)⟩,Z2999⟩,⟨⟨Z696,(R (R (R (R Z5362 u20 20) u63 63) u84 84) u127 127),Z696,Z696⟩,⟨(R u29 Z1564 29),(R (R Z6466 u44 44) u108 108),(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u113 Z2507 113),(R (R Z7532 u44 44) u108 108),(R u113 Z2507 113),(R u113 Z2507 113)⟩,(R u64 (R Z3287 u63 63) 64)⟩,⟨⟨Z1125,(R (R Z5531 u63 63) u127 127),Z1125,Z1125⟩,⟨Z1851,Z6717,Z1851,Z1851⟩,⟨Z2675,(R (R Z7778 u44 44) u108 108),Z2675,Z2675⟩,Z3639⟩⟩,⟨⟨⟨(R u65 Z227 65),Z5098,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1336,Z5866,Z1336,Z1336⟩,⟨(R (R Z2080 u72 72) u103 103),Z6928,(R (R Z2080 u72 72) u103 103),(R (R Z2080 u72 72) u103 103)⟩,Z2879⟩,⟨⟨Z492,Z5283,Z492,Z492⟩,⟨(R u29 Z1470 29),Z6138,(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R u109 Z2323 109),Z7228,(R u109 Z2323 109),(R u109 Z2323 109)⟩,(R Z3051 u127 127)⟩,⟨⟨(R u80 Z813 80),(R (R (R (R Z5381 u20 20) u63 63) u84 84) u127 127),(R u80 Z813 80),(R u80 Z813 80)⟩,⟨(R u80 Z1649 80),Z6534,(R u80 Z1649 80),(R u80 Z1649 80)⟩,⟨(R u113 Z2550 113),Z7649,(R u113 Z2550 113),(R u113 Z2550 113)⟩,Z3436⟩,⟨⟨Z1146,Z5605,Z1146,Z1146⟩,⟨(R u109 Z1917 109),Z6743,(R u109 Z1917 109),(R u109 Z1917 109)⟩,Z2749,Z3708⟩⟩⟩,⟨⟨⟨⟨(R u1 Z44 1),Z3795,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1190,(R (R Z5679 u63 63) u127 127),Z1190,Z1190⟩,⟨Z1966,Z6821,Z1966,Z1966⟩,Z2780⟩,⟨⟨(R Z297 u72 72),Z5158,(R Z297 u72 72),(R Z297 u72 72)⟩,⟨Z1369,Z5984,Z1369,Z1369⟩,⟨Z2170,(R (R Z7002 u44 44) u108 108),Z2170,Z2170⟩,Z2962⟩,⟨⟨Z556,(R (R Z5325 u20 20) u84 84),Z556,Z556⟩,⟨(R u93 Z1497 93),Z6254,(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u109 Z2360 109),(R (R Z7313 u44 44) u108 108),(R u109 Z2360 109),(R u109 Z2360 109)⟩,(R (R Z3103 u108 108) u128 128)⟩,⟨⟨(R (R Z959 u17 17) u20 20),(R (R (R (R Z5416 u20 20) u63 63) u84 84) u127 127),(R (R Z959 u17 17) u20 20),(R (R Z959 u17 17) u20 20)⟩,⟨Z1765,Z6592,Z1765,Z1765⟩,⟨(R u49 Z2591 49),Z7708,(R u49 Z2591 49),(R u49 Z2591 49)⟩,Z3500⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3876,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u8 Z1215 8),Z5747,(R u8 Z1215 8),(R u8 Z1215 8)⟩,⟨(R u39 Z1995 39),(R (R Z6856 u44 44) u108 108),(R u39 Z1995 39),(R u39 Z1995 39)⟩,(R (R Z2838 u103 103) u127 127)⟩,⟨⟨(R u8 Z354 8),(R (R Z5196 u20 20) u84 84),(R u8 Z354 8),(R u8 Z354 8)⟩,⟨Z1404,Z6020,Z1404,Z1404⟩,⟨(R Z2214 u44 44),Z7057,(R Z2214 u44 44),(R Z2214 u44 44)⟩,Z2987⟩,⟨⟨Z618,(R (R Z5348 u20 20) u84 84),Z618,Z618⟩,⟨(R u93 Z1529 93),Z6420,(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨(R u109 Z2421 109),(R (R Z7355 u44 44) u108 108),(R u109 Z2421 109),(R u109 Z2421 109)⟩,(R Z3208 u128 128)⟩,⟨⟨(R u93 Z1082 93),Z5474,(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1824,(R (R Z6648 u44 44) u108 108),Z1824,Z1824⟩,⟨(R Z2650 u20 20),Z7745,(R Z2650 u20 20),(R Z2650 u20 20)⟩,Z3591⟩⟩,⟨⟨⟨(R u65 Z130 65),(R (R Z5079 u20 20) u84 84),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u93 Z1286 93),(R (R Z5813 u63 63) u127 127),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R u8 Z2045 8),Z6893,(R u8 Z2045 8),(R u8 Z2045 8)⟩,(R u64 Z2855 64)⟩,⟨⟨(R u65 Z440 65),(R (R Z5246 u63 63) u127 127),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u12 Z1429 12),Z6092,(R u12 Z1429 12),(R u12 Z1429 12)⟩,⟨(R u45 Z2306 45),(R (R Z7138 u44 44) u108 108),(R u45 Z2306 45),(R u45 Z2306 45)⟩,Z3028⟩,⟨⟨Z722,(R (R Z5367 u20 20) u84 84),Z722,Z722⟩,⟨(R u93 Z1581 93),Z6478,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u113 Z2515 113),(R (R Z7547 u44 44) u108 108),(R u113 Z2515 113),(R u113 Z2515 113)⟩,Z3333⟩,⟨⟨Z1132,(R (R Z5558 u63 63) u127 127),Z1132,Z1132⟩,⟨Z1860,Z6723,Z1860,Z1860⟩,⟨(R Z2679 u84 84),(R (R Z7798 u44 44) u108 108),(R Z2679 u84 84),(R Z2679 u84 84)⟩,Z3649⟩⟩,⟨⟨⟨Z244,(R (R Z5114 u63 63) u127 127),Z244,Z244⟩,⟨Z1344,(R (R Z5870 u63 63) u127 127),Z1344,Z1344⟩,⟨(R u45 Z2084 45),Z6954,(R u45 Z2084 45),(R u45 Z2084 45)⟩,(R Z2888 u128 128)⟩,⟨⟨Z504,(R (R Z5302 u63 63) u127 127),Z504,Z504⟩,⟨(R u29 Z1477 29),Z6146,(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u109 Z2328 109),Z7235,(R u109 Z2328 109),(R u109 Z2328 109)⟩,Z3056⟩,⟨⟨(R u80 (R Z826 u76 76) 80),(R (R (R (R Z5389 u20 20) u63 63) u84 84) u127 127),(R u80 (R Z826 u76 76) 80),(R u80 (R Z826 u76 76) 80)⟩,⟨Z1730,(R (R Z6542 u44 44) u108 108),Z1730,Z1730⟩,⟨(R u113 Z2554 113),(R (R Z7667 u44 44) u108 108),(R u113 Z2554 113),(R u113 Z2554 113)⟩,Z3454⟩,⟨⟨Z1155,(R (R Z5624 u63 63) u127 127),Z1155,Z1155⟩,⟨Z1931,Z6753,Z1931,Z1931⟩,Z2759,Z3719⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),Z3756,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1175,(R (R Z5637 u63 63) u127 127),Z1175,Z1175⟩,⟨Z1943,Z6767,Z1943,Z1943⟩,Z2769⟩,⟨⟨Z267,Z5121,Z267,Z267⟩,⟨Z1349,Z5907,Z1349,Z1349⟩,⟨(R u109 Z2121 109),Z6971,(R u109 Z2121 109),(R u109 Z2121 109)⟩,(R u49 Z2895 49)⟩,⟨⟨(R Z509 u76 76),(R (R Z5312 u63 63) u127 127),(R Z509 u76 76),(R Z509 u76 76)⟩,⟨(R u93 Z1486 93),Z6182,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u45 Z2333 45),Z7242,(R u45 Z2333 45),(R u45 Z2333 45)⟩,(R u64 Z3065 64)⟩,⟨⟨(R (R Z907 u17 17) u20 20),(R (R Z5401 u20 20) u84 84),(R (R Z907 u17 17) u20 20),(R (R Z907 u17 17) u20 20)⟩,⟨Z1751,Z6556,Z1751,Z1751⟩,⟨Z2574,Z7678,Z2574,Z2574⟩,Z3462⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3822,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1196,(R (R Z5707 u63 63) u127 127),Z1196,Z1196⟩,⟨Z1972,(R (R Z6832 u44 44) u108 108),Z1972,Z1972⟩,Z2785⟩,⟨⟨(R u39 (R u8 Z309 8) 39),Z5173,(R u39 (R u8 Z309 8) 39),(R u39 (R u8 Z309 8) 39)⟩,⟨Z1390,Z5996,Z1390,Z1390⟩,⟨Z2182,(R (R Z7016 u44 44) u108 108),Z2182,Z2182⟩,Z2972⟩,⟨⟨(R Z561 u76 76),(R (R Z5335 u20 20) u84 84),(R Z561 u76 76),(R Z561 u76 76)⟩,⟨(R u29 Z1502 29),Z6282,(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u109 Z2365 109),Z7332,(R u109 Z2365 109),(R u109 Z2365 109)⟩,(R u45 (R u29 Z3125 29) 45)⟩,⟨⟨Z981,Z5438,Z981,Z981⟩,⟨Z1801,(R (R Z6604 u44 44) u108 108),Z1801,Z1801⟩,⟨(R u113 Z2612 113),(R (R Z7715 u44 44) u108 108),(R u113 Z2612 113),(R u113 Z2612 113)⟩,Z3530⟩⟩,⟨⟨⟨(R u1 Z103 1),(R (R Z5057 u20 20) u84 84),(R u1 Z103 1),(R u1 Z103 1)⟩,⟨Z1231,(R (R Z5752 u63 63) u127 127),Z1231,Z1231⟩,⟨Z2030,(R (R Z6863 u44 44) u108 108),Z2030,Z2030⟩,Z2843⟩,⟨⟨(R u8 Z363 8),(R (R Z5206 u20 20) u84 84),(R u8 Z363 8),(R u8 Z363 8)⟩,⟨Z1409,Z6052,Z1409,Z1409⟩,⟨Z2235,Z7099,Z2235,Z2235⟩,Z2992⟩,⟨⟨(R u109 (R u93 Z663 93) 109),(R (R Z5354 u20 20) u84 84),(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u93 Z1534 93),Z6440,(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R (R Z2482 u108 108) u128 128),(R (R Z7378 u44 44) u108 108),(R (R Z2482 u108 108) u128 128),(R (R Z2482 u108 108) u128 128)⟩,(R u64 Z3278 64)⟩,⟨⟨Z1107,(R (R Z5498 u63 63) u127 127),Z1107,Z1107⟩,⟨Z1834,Z6676,Z1834,Z1834⟩,⟨Z2659,(R (R Z7752 u44 44) u108 108),Z2659,Z2659⟩,Z3616⟩⟩,⟨⟨⟨(R (R (R Z188 u72 72) u76 76) u84 84),(R (R Z5086 u20 20) u84 84),(R (R (R Z188 u72 72) u76 76) u84 84),(R (R (R Z188 u72 72) u76 76) u84 84)⟩,⟨(R Z1304 u81 81),(R (R Z5852 u63 63) u127 127),(R Z1304 u81 81),(R Z1304 u81 81)⟩,⟨(R u8 Z2050 8),Z6905,(R u8 Z2050 8),(R u8 Z2050 8)⟩,Z2867⟩,⟨⟨Z455,Z5264,Z455,Z455⟩,⟨Z1452,Z6118,Z1452,Z1452⟩,⟨(R u109 Z2316 109),(R (R Z7155 u44 44) u108 108),(R u109 Z2316 109),(R u109 Z2316 109)⟩,Z3041⟩,⟨⟨(R Z748 u16 16),(R (R (R (R Z5372 u20 20) u63 63) u84 84) u127 127),(R Z748 u16 16),(R Z748 u16 16)⟩,⟨Z1606,(R (R Z6508 u44 44) u108 108),Z1606,Z1606⟩,⟨(R u49 Z2525 49),Z7601,(R u49 Z2525 49),(R u49 Z2525 49)⟩,Z3393⟩,⟨⟨Z1137,(R (R Z5586 u63 63) u127 127),Z1137,Z1137⟩,⟨(R Z1868 u108 108),Z6735,(R Z1868 u108 108),(R Z1868 u108 108)⟩,⟨(R u113 Z2714 113),(R (R Z7819 u44 44) u108 108),(R u113 Z2714 113),(R u113 Z2714 113)⟩,Z3675⟩⟩⟩,⟨⟨⟨⟨Z35,Z3761,Z35,Z35⟩,⟨Z1180,(R (R Z5651 u63 63) u127 127),Z1180,Z1180⟩,⟨Z1951,(R (R Z6772 u44 44) u108 108),Z1951,Z1951⟩,Z2773⟩,⟨⟨Z290,Z5129,Z290,Z290⟩,⟨Z1355,Z5958,Z1355,Z1355⟩,⟨Z2136,Z6984,Z2136,Z2136⟩,(R u113 Z2933 113)⟩,⟨⟨(R u12 Z519 12),(R (R Z5316 u20 20) u84 84),(R u12 Z519 12),(R u12 Z519 12)⟩,⟨(R u93 Z1490 93),Z6198,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u45 Z2337 45),Z7266,(R u45 Z2337 45),(R u45 Z2337 45)⟩,Z3082⟩,⟨⟨Z928,(R (R Z5408 u20 20) u84 84),Z928,Z928⟩,⟨Z1755,Z6572,Z1755,Z1755⟩,⟨(R u49 Z2578 49),Z7697,(R u49 Z2578 49),(R u49 Z2578 49)⟩,Z3488⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3853,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1200,Z5734,Z1200,Z1200⟩,⟨Z1976,(R (R Z6841 u44 44) u108 108),Z1976,Z1976⟩,(R Z2809 u63 63)⟩,⟨⟨Z343,(R (R Z5182 u63 63) u127 127),Z343,Z343⟩,⟨Z1394,(R (R Z6004 u44 44) u108 108),Z1394,Z1394⟩,⟨(R Z2186 u108 108),Z7028,(R Z2186 u108 108),(R Z2186 u108 108)⟩,Z2978⟩,⟨⟨(R u12 Z568 12),(R (R (R (R Z5339 u20 20) u63 63) u84 84) u127 127),(R u12 Z568 12),(R u12 Z568 12)⟩,⟨(R u29 Z1506 29),(R (R Z6374 u44 44) u108 108),(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u45 (R u39 Z2384 39) 45),Z7339,(R u45 (R u39 Z2384 39) 45),(R u45 (R u39 Z2384 39) 45)⟩,Z3158⟩,⟨⟨(R (R Z986 u81 81) u84 84),(R (R Z5453 u63 63) u127 127),(R (R Z986 u81 81) u84 84),(R (R Z986 u81 81) u84 84)⟩,⟨(R (R Z1814 u97 97) u103 103),Z6620,(R (R Z1814 u97 97) u103 103),(R (R Z1814 u97 97) u103 103)⟩,⟨(R u113 Z2616 113),Z7723,(R u113 Z2616 113),(R u113 Z2616 113)⟩,Z3540⟩⟩,⟨⟨⟨(R u65 Z117 65),(R (R Z5072 u63 63) u127 127),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R (R Z1250 u72 72) u84 84),(R (R Z5787 u63 63) u127 127),(R (R Z1250 u72 72) u84 84),(R (R Z1250 u72 72) u84 84)⟩,⟨(R u39 (R u8 Z2037 8) 39),(R (R Z6867 u44 44) u108 108),(R u39 (R u8 Z2037 8) 39),(R u39 (R u8 Z2037 8) 39)⟩,Z2847⟩,⟨⟨(R u8 Z372 8),Z5220,(R u8 Z372 8),(R u8 Z372 8)⟩,⟨Z1413,Z6068,Z1413,Z1413⟩,⟨(R Z2239 u108 108),Z7119,(R Z2239 u108 108),(R Z2239 u108 108)⟩,Z2996⟩,⟨⟨(R Z693 u16 16),(R (R Z5359 u20 20) u84 84),(R Z693 u16 16),(R Z693 u16 16)⟩,⟨(R u29 Z1554 29),Z6460,(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u49 Z2499 49),Z7384,(R u49 Z2499 49),(R u49 Z2499 49)⟩,(R u64 Z3282 64)⟩,⟨⟨Z1119,(R (R Z5508 u63 63) u127 127),Z1119,Z1119⟩,⟨Z1847,Z6704,Z1847,Z1847⟩,⟨Z2666,Z7774,Z2666,Z2666⟩,Z3620⟩⟩,⟨⟨⟨(R (R (R Z193 u72 72) u76 76) u84 84),Z5091,(R (R (R Z193 u72 72) u76 76) u84 84),(R (R (R Z193 u72 72) u76 76) u84 84)⟩,⟨Z1327,Z5863,Z1327,Z1327⟩,⟨Z2073,(R (R Z6910 u44 44) u108 108),Z2073,Z2073⟩,Z2873⟩,⟨⟨(R u12 Z475 12),(R (R Z5276 u63 63) u127 127),(R u12 Z475 12),(R u12 Z475 12)⟩,⟨(R (R Z1464 u76 76) u84 84),Z6132,(R (R Z1464 u76 76) u84 84),(R (R Z1464 u76 76) u84 84)⟩,⟨(R u109 Z2320 109),(R (R Z7181 u44 44) u108 108),(R u109 Z2320 109),(R u109 Z2320 109)⟩,(R Z3048 u127 127)⟩,⟨⟨Z776,(R (R Z5378 u20 20) u84 84),Z776,Z776⟩,⟨(R u80 Z1640 80),Z6518,(R u80 Z1640 80),(R u80 Z1640 80)⟩,⟨(R u49 Z2531 49),(R (R Z7636 u44 44) u108 108),(R u49 Z2531 49),(R u49 Z2531 49)⟩,Z3399⟩,⟨⟨Z1143,Z5595,Z1143,Z1143⟩,⟨(R u45 (R u39 Z1873 39) 45),Z6740,(R u45 (R u39 Z1873 39) 45),(R u45 (R u39 Z1873 39) 45)⟩,⟨Z2731,Z7833,Z2731,Z2731⟩,Z3682⟩⟩⟩,⟨⟨⟨⟨(R u1 Z41 1),Z3765,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1184,Z5666,Z1184,Z1184⟩,⟨Z1961,Z6810,Z1961,Z1961⟩,Z2777⟩,⟨⟨(R Z294 u72 72),Z5145,(R Z294 u72 72),(R Z294 u72 72)⟩,⟨Z1359,Z5968,Z1359,Z1359⟩,⟨(R Z2159 u44 44),Z6993,(R Z2159 u44 44),(R Z2159 u44 44)⟩,Z2946⟩,⟨⟨Z551,(R (R Z5322 u20 20) u84 84),Z551,Z551⟩,⟨(R u93 Z1494 93),Z6210,(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u109 Z2357 109),(R (R Z7274 u44 44) u108 108),(R u109 Z2357 109),(R u109 Z2357 109)⟩,(R Z3100 u128 128)⟩,⟨⟨(R (R Z933 u81 81) u84 84),(R (R Z5413 u20 20) u84 84),(R (R Z933 u81 81) u84 84),(R (R Z933 u81 81) u84 84)⟩,⟨(R Z1761 u97 97),Z6584,(R Z1761 u97 97),(R Z1761 u97 97)⟩,⟨(R u49 Z2588 49),(R (R Z7705 u44 44) u108 108),(R u49 Z2588 49),(R u49 Z2588 49)⟩,Z3495⟩⟩,⟨⟨⟨Z88,Z3866,Z88,Z88⟩,⟨Z1205,Z5744,Z1205,Z1205⟩,⟨(R u39 Z1989 39),(R (R Z6849 u44 44) u108 108),(R u39 Z1989 39),(R u39 Z1989 39)⟩,(R Z2835 u127 127)⟩,⟨⟨(R (R Z350 u72 72) u103 103),(R (R Z5193 u20 20) u84 84),(R (R Z350 u72 72) u103 103),(R (R Z350 u72 72) u103 103)⟩,⟨Z1401,Z6014,Z1401,Z1401⟩,⟨Z2209,Z7050,Z2209,Z2209⟩,Z2984⟩,⟨⟨(R (R (R u12 Z588 12) u16 16) u44 44),(R (R Z5343 u20 20) u84 84),(R (R (R u12 Z588 12) u16 16) u44 44),(R (R (R u12 Z588 12) u16 16) u44 44)⟩,⟨(R u29 Z1510 29),Z6414,(R u29 Z1510 29),(R u29 Z1510 29)⟩,⟨(R u45 (R u39 Z2397 39) 45),Z7347,(R u45 (R u39 Z2397 39) 45),(R u45 (R u39 Z2397 39) 45)⟩,(R Z3205 u128 128)⟩,⟨⟨(R u93 Z1070 93),Z5462,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1819,(R (R Z6636 u44 44) u108 108),Z1819,Z1819⟩,⟨Z2642,Z7739,Z2642,Z2642⟩,Z3566⟩⟩,⟨⟨⟨(R u65 Z127 65),(R (R Z5076 u20 20) u84 84),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1254,Z5808,Z1254,Z1254⟩,⟨Z2041,Z6889,Z2041,Z2041⟩,Z2852⟩,⟨⟨(R (R u8 Z378 8) u16 16),Z5233,(R (R u8 Z378 8) u16 16),(R (R u8 Z378 8) u16 16)⟩,⟨(R u12 Z1423 12),Z6080,(R u12 Z1423 12),(R u12 Z1423 12)⟩,⟨(R u45 Z2299 45),Z7126,(R u45 Z2299 45),(R u45 Z2299 45)⟩,Z3009⟩,⟨⟨(R u80 Z708 80),(R (R Z5363 u20 20) u84 84),(R u80 Z708 80),(R u80 Z708 80)⟩,⟨(R u29 Z1565 29),(R (R Z6468 u44 44) u108 108),(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u113 Z2508 113),Z7533,(R u113 Z2508 113),(R u113 Z2508 113)⟩,(R u64 (R Z3289 u63 63) 64)⟩,⟨⟨Z1127,Z5532,Z1127,Z1127⟩,⟨Z1854,Z6718,Z1854,Z1854⟩,⟨(R Z2676 u84 84),(R (R Z7779 u44 44) u108 108),(R Z2676 u84 84),(R Z2676 u84 84)⟩,Z3641⟩⟩,⟨⟨⟨(R u65 Z232 65),(R (R Z5101 u63 63) u127 127),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1337,(R (R Z5867 u63 63) u127 127),Z1337,Z1337⟩,⟨(R (R Z2081 u72 72) u103 103),Z6946,(R (R Z2081 u72 72) u103 103),(R (R Z2081 u72 72) u103 103)⟩,Z2882⟩,⟨⟨Z495,(R (R Z5284 u63 63) u127 127),Z495,Z495⟩,⟨(R u29 Z1472 29),Z6140,(R u29 Z1472 29),(R u29 Z1472 29)⟩,⟨(R u109 Z2324 109),Z7230,(R u109 Z2324 109),(R u109 Z2324 109)⟩,Z3052⟩,⟨⟨(R u80 Z819 80),(R (R Z5383 u20 20) u84 84),(R u80 Z819 80),(R u80 Z819 80)⟩,⟨(R Z1654 u128 128),Z6536,(R Z1654 u128 128),(R Z1654 u128 128)⟩,⟨(R u113 Z2551 113),Z7652,(R u113 Z2551 113),(R u113 Z2551 113)⟩,Z3439⟩,⟨⟨Z1147,(R (R Z5607 u63 63) u127 127),Z1147,Z1147⟩,⟨(R (R Z1920 u97 97) u103 103),Z6744,(R (R Z1920 u97 97) u103 103),(R (R Z1920 u97 97) u103 103)⟩,Z2750,Z3710⟩⟩⟩,⟨⟨⟨⟨(R u1 Z45 1),Z3800,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1191,(R (R Z5692 u63 63) u127 127),Z1191,Z1191⟩,⟨Z1967,(R (R Z6822 u44 44) u108 108),Z1967,Z1967⟩,Z2781⟩,⟨⟨Z298,Z5160,Z298,Z298⟩,⟨Z1380,Z5988,Z1380,Z1380⟩,⟨Z2171,Z7003,Z2171,Z2171⟩,Z2965⟩,⟨⟨Z557,(R (R (R (R Z5326 u20 20) u63 63) u84 84) u127 127),Z557,Z557⟩,⟨(R u93 Z1498 93),(R (R Z6268 u44 44) u108 108),(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u109 Z2361 109),Z7320,(R u109 Z2361 109),(R u109 Z2361 109)⟩,(R (R Z3104 u108 108) u128 128)⟩,⟨⟨(R (R Z960 u17 17) u20 20),(R (R (R (R Z5417 u20 20) u63 63) u84 84) u127 127),(R (R Z960 u17 17) u20 20),(R (R Z960 u17 17) u20 20)⟩,⟨(R u39 Z1770 39),Z6596,(R u39 Z1770 39),(R u39 Z1770 39)⟩,⟨(R u113 Z2602 113),Z7710,(R u113 Z2602 113),(R u113 Z2602 113)⟩,Z3501⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3878,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R u8 Z1217 8),Z5748,(R u8 Z1217 8),(R u8 Z1217 8)⟩,⟨(R u39 Z1996 39),Z6857,(R u39 Z1996 39),(R u39 Z1996 39)⟩,(R (R Z2839 u103 103) u127 127)⟩,⟨⟨(R u8 Z356 8),(R (R Z5197 u20 20) u84 84),(R u8 Z356 8),(R u8 Z356 8)⟩,⟨Z1405,Z6024,Z1405,Z1405⟩,⟨Z2229,Z7060,Z2229,Z2229⟩,Z2988⟩,⟨⟨(R u45 (R u29 Z628 29) 45),(R (R Z5349 u20 20) u84 84),(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨(R u93 Z1530 93),(R (R Z6424 u44 44) u108 108),(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨Z2435,(R (R Z7363 u44 44) u108 108),Z2435,Z2435⟩,Z3209⟩,⟨⟨(R u93 Z1083 93),Z5476,(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z1825,Z6656,Z1825,Z1825⟩,⟨(R Z2651 u20 20),Z7746,(R Z2651 u20 20),(R Z2651 u20 20)⟩,Z3595⟩⟩,⟨⟨⟨Z139,(R (R Z5081 u20 20) u84 84),Z139,Z139⟩,⟨(R u93 Z1287 93),(R (R Z5815 u63 63) u127 127),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R u8 Z2046 8),(R (R Z6894 u44 44) u108 108),(R u8 Z2046 8),(R u8 Z2046 8)⟩,(R u64 Z2857 64)⟩,⟨⟨(R u65 Z441 65),Z5248,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u12 Z1432 12),Z6096,(R u12 Z1432 12),(R u12 Z1432 12)⟩,⟨(R u45 Z2312 45),(R (R Z7145 u44 44) u108 108),(R u45 Z2312 45),(R u45 Z2312 45)⟩,Z3029⟩,⟨⟨Z724,(R (R Z5368 u20 20) u84 84),Z724,Z724⟩,⟨(R u93 Z1582 93),Z6480,(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u113 (R (R Z2521 u81 81) u97 97) 113),(R (R Z7548 u44 44) u108 108),(R u113 (R (R Z2521 u81 81) u97 97) 113),(R u113 (R (R Z2521 u81 81) u97 97) 113)⟩,Z3335⟩,⟨⟨Z1133,(R (R Z5571 u63 63) u127 127),Z1133,Z1133⟩,⟨Z1863,(R (R Z6724 u44 44) u108 108),Z1863,Z1863⟩,⟨(R Z2680 u84 84),(R (R Z7799 u44 44) u108 108),(R Z2680 u84 84),(R Z2680 u84 84)⟩,Z3651⟩⟩,⟨⟨⟨Z247,Z5115,Z247,Z247⟩,⟨Z1345,(R (R Z5871 u63 63) u127 127),Z1345,Z1345⟩,⟨(R u45 Z2089 45),Z6956,(R u45 Z2089 45),(R u45 Z2089 45)⟩,Z2889⟩,⟨⟨Z505,Z5308,Z505,Z505⟩,⟨(R u29 Z1481 29),Z6148,(R u29 Z1481 29),(R u29 Z1481 29)⟩,⟨Z2329,Z7238,Z2329,Z2329⟩,(R u64 Z3057 64)⟩,⟨⟨(R u80 (R (R Z828 u72 72) u76 76) 80),(R (R Z5397 u20 20) u84 84),(R u80 (R (R Z828 u72 72) u76 76) 80),(R u80 (R (R Z828 u72 72) u76 76) 80)⟩,⟨(R Z1735 u33 33),(R (R Z6544 u44 44) u108 108),(R Z1735 u33 33),(R Z1735 u33 33)⟩,⟨(R u113 Z2555 113),(R (R Z7668 u44 44) u108 108),(R u113 Z2555 113),(R u113 Z2555 113)⟩,Z3455⟩,⟨⟨Z1158,Z5632,Z1158,Z1158⟩,⟨Z1936,Z6756,Z1936,Z1936⟩,Z2762,Z3733⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p30939 ok30939)
