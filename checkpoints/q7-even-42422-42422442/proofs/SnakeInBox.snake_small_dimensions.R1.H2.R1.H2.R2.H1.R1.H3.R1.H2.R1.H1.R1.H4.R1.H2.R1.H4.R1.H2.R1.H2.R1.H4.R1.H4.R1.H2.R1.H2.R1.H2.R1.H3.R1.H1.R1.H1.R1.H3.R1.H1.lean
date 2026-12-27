import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H3_R1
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
private def s38342 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 17248821441) (lf 8560262135479863541828) (lf 155653)) (node (lf 3288653833) (lf 94568469331996) (lf 3288653833) (lf 3288653833)) (node (lf 1153027620231119024) (lf 1062939682415673380) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 1153045214564909264) (lf 7674674278363839266836) (lf 1153045214564909264) (lf 1153045214564909264))) (node (node (lf 1155085) (lf 3506497) (lf 1155085) (lf 1155085)) (node (lf 131403519221903) (lf 9371909854331165917228) (lf 131403519221903) (lf 131403519221903)) (node (lf 130306155323533) (lf 1107993270875504708) (lf 130306155323533) (lf 130306155323533)) (node (lf 16040943819) (lf 108862791794726) (lf 16040943819) (lf 16040943819))) (node (node (lf 117110136348821) (lf 3441023) (lf 117110136348821) (lf 117110136348821)) (node (lf 9002857885867424759972) (lf 116561923440716) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 134705007206597) (lf 108860778528776) (lf 134705007206597) (lf 134705007206597)) (node (lf 111225898279995991998988336) (lf 7969741127546529169444) (lf 111225898279995991998988336) (lf 111225898279995991998988336))) (node (node (lf 828746454143238280) (lf 1474612) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 1548459) (lf 698140415546802196) (lf 1548459) (lf 1548459)) (node (lf 1827037) (lf 8707836055084459556872) (lf 1827037) (lf 1827037)) (node (lf 17114783959) (lf 8781532981377116962864) (lf 17114783959) (lf 17114783959)))) (node (node (node (lf 2483200005) (lf 3162383) (lf 9445705852119044259910) (lf 2483200005)) (node (lf 3154485291) (lf 131951865233436) (lf 3154485291) (lf 3154485291)) (node (lf 1630279) (lf 1130517866820010022) (lf 1630279) (lf 1630279)) (node (lf 7315693637) (lf 96767089967126) (lf 7315693637) (lf 7315693637))) (node (node (lf 918820095354028164) (lf 3424599) (lf 918820095354028164) (lf 918820095354028164)) (node (lf 7583703087) (lf 116559910174766) (lf 7583703087) (lf 7583703087)) (node (lf 14966988943) (lf 1153059507275825232) (lf 14966988943) (lf 14966988943)) (node (lf 132507057823917) (lf 107764488110136) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 47832447049751) (lf 1245208) (lf 47832447049751) (lf 47832447049751)) (node (lf 93696104730989123407855638) (lf 698139315229851656) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 103367511432038939215151126) (lf 6494001586253917896712) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 141303419347121) (lf 9445561718239270469668) (lf 141303419347121) (lf 141303419347121))) (node (node (lf 85837127663780156267462668) (lf 1671244) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 4362575917) (lf 1130504671606538262) (lf 4362575917) (lf 4362575917)) (node (lf 6510321749) (lf 8707529812508821061644) (lf 6510321749) (lf 6510321749)) (node (lf 16577798361) (lf 9445669811227397324848) (lf 16577798361) (lf 16577798361)))) (node (node (node (lf 4764803079) (lf 3522845) (lf 9445804941206451241048) (lf 4764803079)) (node (lf 97318390292645) (lf 7822338308443889827870) (lf 97318390292645) (lf 97318390292645)) (node (lf 5973270537) (lf 972874286937866288) (lf 5973270537) (lf 5973270537)) (node (lf 1892455) (lf 7305739397988488773654) (lf 1892455) (lf 1892455))) (node (node (lf 1204243) (lf 3309923) (lf 1204243) (lf 1204243)) (node (lf 3691421747) (lf 112162266251316) (lf 3691421747) (lf 3691421747)) (node (lf 62128917192781) (lf 5534653800828964536328) (lf 62128917192781) (lf 62128917192781)) (node (lf 132507192090799) (lf 135253084520516) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 118209782210711) (lf 98966650126366) (lf 118209782210711) (lf 118209782210711)) (node (lf 9076653869361651826838) (lf 891797947497889800) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 8191327264458147414166) (lf 9002803816279254106120) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 16443662515) (lf 8560081975002093977638) (lf 16443662515) (lf 16443662515))) (node (node (lf 999903581552459918) (lf 86871619387416) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 8523358271) (lf 16845766704) (lf 8523358271) (lf 8523358271)) (node (lf 6510338079) (lf 8707908114877520871436) (lf 6510338079) (lf 6510338079)) (node (lf 1108019664322756792) (lf 8560172056890246201400) (lf 1108019664322756792) (lf 1108019664322756792)))) (node (node (node (lf 7305658333200028598407) (lf 3359023) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 8707709974640019669132) (lf 7896017206044386557996) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 15772262603) (lf 1130531062167699512) (lf 15772262603) (lf 15772262603)) (node (lf 16577781959) (lf 9445705825730765193238) (lf 16577781959) (lf 16577781959))) (node (node (lf 46732801187861) (lf 3277173) (lf 46732801187861) (lf 46732801187861)) (node (lf 64325255864341) (lf 117659958689846) (lf 64325255864341) (lf 64325255864341)) (node (lf 1744981) (lf 8781316786604770230280) (lf 1744981) (lf 1744981)) (node (lf 62129856946281) (lf 129756868477016) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 48929945329673) (lf 1409068) (lf 48929945329673) (lf 48929945329673)) (node (lf 106115288719513) (lf 698139315498287116) (lf 106115288719513) (lf 106115288719513)) (node (lf 12691792317210438565912) (lf 9002893888271801679880) (lf 12691792317210438565912) (lf 12691792317210438565912)) (node (lf 16443416757) (lf 8707908129171172032550) (lf 16443416757) (lf 16443416757))) (node (node (lf 1368103) (lf 7822284261949826400280) (lf 1368103) (lf 1368103)) (node (lf 17114325151) (lf 16846323828) (lf 17114325151) (lf 17114325151)) (node (lf 70925010280529) (lf 90169885884436) (lf 70925010280529) (lf 70925010280529)) (node (lf 9445881521099733975230) (lf 8781695115361749106744) (lf 9445881521099733975230) (lf 9445881521099733975230))))) (node (node (node (node (lf 1204357) (lf 3227907) (lf 9445705851019532632132) (lf 1204357)) (node (lf 7046750217) (lf 7822230220953321111580) (lf 7046750217) (lf 7046750217)) (node (lf 55531042086981) (lf 1107975678689460260) (lf 55531042086981) (lf 55531042086981)) (node (lf 942183) (lf 7969876226739257507860) (lf 942183) (lf 942183))) (node (node (lf 42333143932933) (lf 3260741) (lf 42333143932933) (lf 42333143932933)) (node (lf 131403384938639) (lf 7822230230848925761582) (lf 131403384938639) (lf 131403384938639)) (node (lf 8707854109071898132676) (lf 972886381565771846) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 62129722712141) (lf 135251071254566) (lf 62129722712141) (lf 62129722712141))) (node (node (lf 7822230220957885309074) (lf 3211649) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 9002857885867424645268) (lf 139651667968076) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 8117540287063797563540) (lf 129751499767816) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 132507192107217) (lf 6789194542823244169252) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 972878684850667656) (lf 116560447045686) (lf 972878684850667656) (lf 972878684850667656)) (node (lf 1564843) (lf 792718756500865044) (lf 1564843) (lf 1564843)) (node (lf 1810587) (lf 8781695088973470040072) (lf 1810587) (lf 1810587)) (node (lf 16577650871) (lf 7674737344151785357360) (lf 16577650871) (lf 16577650871)))) (node (node (node (lf 10000343173) (lf 3178773) (lf 9445804931310846591046) (lf 10000343173)) (node (lf 11745452171) (lf 94568603549726) (lf 11745452171) (lf 11745452171)) (node (lf 15503909063) (lf 1130533259983028262) (lf 15503909063) (lf 15503909063)) (node (lf 6778560549) (lf 114359276273686) (lf 6778560549) (lf 6778560549))) (node (node (lf 1171471) (lf 3359067) (lf 1171471) (lf 1171471)) (node (lf 62126769446957) (lf 139649654702126) (lf 62126769446957) (lf 62126769446957)) (node (lf 16040681615) (lf 1130537661385048152) (lf 16040681615) (lf 16040681615)) (node (lf 1080994218402152620) (lf 127555697705016) (lf 1080994218402152620) (lf 1080994218402152620))) (node (node (lf 118207768879251) (lf 95667980976156) (lf 118207768879251) (lf 118207768879251)) (node (lf 101717107859607) (lf 10402988040) (lf 101717107859607) (lf 101717107859607)) (node (lf 119311441748119) (lf 7969741112153366380552) (lf 119311441748119) (lf 119311441748119)) (node (lf 132506789224625) (lf 7969885242734605287460) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 990878240020267148) (lf 1736788) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 4094009373) (lf 972862741730230294) (lf 4094009373) (lf 4094009373)) (node (lf 6241820701) (lf 107761535320076) (lf 6241820701) (lf 6241820701)) (node (lf 17248985305) (lf 9445705840024416354352) (lf 17248985305) (lf 17248985305)))) (node (node (node (lf 4764917767) (lf 3473695) (lf 9003074085033454960744) (lf 4764917767)) (node (lf 130303739125925) (lf 9371900839435329765406) (lf 130303739125925) (lf 130303739125925)) (node (lf 5436383241) (lf 1130533260654116912) (lf 5436383241) (lf 5436383241)) (node (lf 7449927751) (lf 7674728322658879438870) (lf 7449927751) (lf 7449927751))) (node (node (lf 14161191059) (lf 3260781) (lf 14161191059) (lf 14161191059)) (node (lf 12282405043) (lf 117659824472116) (lf 12282405043) (lf 12282405043)) (node (lf 16175079633) (lf 9445363544462503018504) (lf 16175079633) (lf 16175079633)) (node (lf 17114734831) (lf 127556637229126) (lf 17114734831) (lf 17114734831))) (node (node (lf 7896026205551489900690) (lf 116558836432926) (lf 7896026205551489900690) (lf 7896026205551489900690)) (node (lf 3825655861) (lf 972862740790706184) (lf 3825655861) (lf 3825655861)) (node (lf 9076798001593970114710) (lf 7305739390291907379208) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 9224480056519836713138) (lf 7969822193439333613606) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 3020201989) (lf 8855211858086892765208) (lf 3020201989) (lf 3020201989)) (node (lf 4228243487) (lf 16845930564) (lf 4228243487) (lf 4228243487)) (node (lf 15101321431) (lf 135249460641806) (lf 15101321431) (lf 15101321431)) (node (lf 2089211) (lf 9445615772429915291704) (lf 2089211) (lf 2089211)))) (node (node (node (lf 83572078723204) (lf 3359031) (lf 83572078723204) (lf 83572078723204)) (node (lf 61026184060967) (lf 7896026213243641315372) (lf 61026184060967) (lf 61026184060967)) (node (lf 1679437) (lf 891820488761327684) (lf 1679437) (lf 1679437)) (node (lf 1908841) (lf 96768029491236) (lf 1908841) (lf 1908841))) (node (node (lf 117108257235091) (lf 3228023) (lf 117108257235091) (lf 117108257235091)) (node (lf 101716973740197) (lf 139650191573046) (lf 101716973740197) (lf 101716973740197)) (node (lf 64327135043605) (lf 6493929528659879837704) (lf 64327135043605) (lf 64327135043605)) (node (lf 70926084202601) (lf 140751984918616) (lf 70926084202601) (lf 70926084202601))) (node (node (lf 10330573028832560988180) (lf 105564793733166) (lf 10330573028832560988180) (lf 10330573028832560988180)) (node (lf 12953526453) (lf 747682759690207244) (lf 12953526453) (lf 12953526453)) (node (lf 15101272279) (lf 7969885227341442498568) (lf 15101272279) (lf 15101272279)) (node (lf 69826975260759) (lf 7305739412282139934768) (lf 69826975260759) (lf 69826975260759))) (node (node (lf 127005875364007) (lf 7822338305145354944536) (lf 127005875364007) (lf 127005875364007)) (node (lf 11806208975238779568176) (lf 17180917883) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 12987084341976450695248) (lf 108861583835156) (lf 12987084341976450695248) (lf 12987084341976450695248)) (node (lf 70927023743073) (lf 9445831945212029468728) (lf 70927023743073) (lf 70927023743073))))) (node (node (node (node (lf 80273610948740) (lf 3326211) (lf 9076870048736472842308) (lf 80273610948740)) (node (lf 3825508361) (lf 7822338307344378200092) (lf 3825508361) (lf 3825508361)) (node (lf 117111747289221) (lf 792724804284579878) (lf 117111747289221) (lf 117111747289221)) (node (lf 1990885) (lf 8560181044298291658772) (lf 1990885) (lf 1990885))) (node (node (lf 95118293049483) (lf 3293511) (lf 95118293049483) (lf 95118293049483)) (node (lf 8781505959783715651726) (lf 7896026214343152943150) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 8707854107422429315212) (lf 1071965573368102982) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 110016382146554406048989228) (lf 108863462883376) (lf 110016382146554406048989228) (lf 110016382146554406048989228))) (node (node (lf 1237015) (lf 95667712540696) (lf 1237015) (lf 1237015)) (node (lf 65424767508519) (lf 139652204838996) (lf 65424767508519) (lf 65424767508519)) (node (lf 9003002018649834291348) (lf 140746616209416) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 132507192074417) (lf 8560081973902582349860) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 1286299) (lf 139650191573046) (lf 1286299) (lf 1286299)) (node (lf 1466523) (lf 1044920335634071572) (lf 1466523) (lf 1466523)) (node (lf 1826971) (lf 8781713103371979554824) (lf 1826971) (lf 1826971)) (node (lf 9372058511608756486326) (lf 8781541988576371720240) (lf 9372058511608756486326) (lf 9372058511608756486326)))) (node (node (node (lf 11074117765) (lf 3326231) (lf 8707836094666878156880) (lf 11074117765)) (node (lf 26941055131661) (lf 98966650126366) (lf 26941055131661) (lf 26941055131661)) (node (lf 5436399685) (lf 1130538757541249062) (lf 5436399685) (lf 5436399685)) (node (lf 15638241445) (lf 130851950936086) (lf 15638241445) (lf 15638241445))) (node (node (lf 96217938911371) (lf 3408225) (lf 96217938911371) (lf 96217938911371)) (node (lf 132504104607919) (lf 8264961099116549947444) (lf 132504104607919) (lf 132504104607919)) (node (lf 999913480043151502) (lf 1130533264412213352) (lf 999913480043151502) (lf 999913480043151502)) (node (lf 1080994217999302828) (lf 140749837434936) (lf 1080994217999302828) (lf 1080994217999302828))) (node (node (lf 100615582834823) (lf 112160655638556) (lf 100615582834823) (lf 100615582834823)) (node (lf 135801968418983) (lf 747682759421771784) (lf 135801968418983) (lf 135801968418983)) (node (lf 119311441649815) (lf 6789194527430081380360) (lf 119311441649815) (lf 119311441649815)) (node (lf 8892402629997261095088) (lf 9445705833427346587684) (lf 8892402629997261095088) (lf 8892402629997261095088))) (node (node (lf 1302559) (lf 1835104) (lf 1302559) (lf 1302559)) (node (lf 12685058221) (lf 1153006726825377814) (lf 12685058221) (lf 12685058221)) (node (lf 15101304989) (lf 140746884644876) (lf 15101304989) (lf 15101304989)) (node (lf 16443449529) (lf 8781713125362212110384) (lf 16443449529) (lf 16443449529)))) (node (node (node (lf 11208302727) (lf 3260709) (lf 9445840978799563292776) (lf 11208302727)) (node (lf 103915728511117) (lf 139648580960286) (lf 103915728511117) (lf 103915728511117)) (node (lf 7047159889) (lf 1130538758212337712) (lf 7047159889) (lf 7047159889)) (node (lf 6912794663) (lf 8781532967083465801750) (lf 6912794663) (lf 6912794663))) (node (node (lf 1220629) (lf 3211631) (lf 1220629) (lf 1220629)) (node (lf 16308953267) (lf 7527136373262611120182) (lf 16308953267) (lf 16308953267)) (node (lf 5839167571) (lf 8559928836122088685576) (lf 5839167571) (lf 5839167571)) (node (lf 140203773485231) (lf 140750776959046) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 1253401) (lf 139648580960286) (lf 1253401) (lf 1253401)) (node (lf 3825655833) (lf 1130533257969762312) (lf 3825655833) (lf 3825655833)) (node (lf 48934106603545) (lf 8707691939896383438856) (lf 48934106603545) (lf 48934106603545)) (node (lf 1675403390463148084) (lf 9445615762534310641702) (lf 1675403390463148084) (lf 1675403390463148084))) (node (node (lf 125906229502117) (lf 9371729699350954491928) (lf 125906229502117) (lf 125906229502117)) (node (lf 12953575599) (lf 13959913552) (lf 12953575599) (lf 12953575599)) (node (lf 1827031) (lf 9445705821332718682126) (lf 1827031) (lf 1827031)) (node (lf 70927023792239) (lf 9002902921859335503928) (lf 70927023792239) (lf 70927023792239)))) (node (node (node (lf 10201669764) (lf 3391803) (lf 10201669764) (lf 10201669764)) (node (lf 91277957943850287122169894) (lf 105564659515436) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 59928551661581) (lf 972885282054144068) (lf 59928551661581) (lf 59928551661581)) (node (lf 16175145191) (lf 114360215797796) (lf 16175145191) (lf 16175145191))) (node (node (lf 86321931657349) (lf 3342711) (lf 86321931657349) (lf 86321931657349)) (node (lf 134702322573461) (lf 8855392024062220468288) (lf 134702322573461) (lf 134702322573461)) (node (lf 119311307530437) (lf 8559964864919107715080) (lf 119311307530437) (lf 119311307530437)) (node (lf 70926084186217) (lf 140753058660456) (lf 70926084186217) (lf 70926084186217))) (node (node (lf 101715094462613) (lf 131953073193006) (lf 101715094462613) (lf 101715094462613)) (node (lf 516157) (lf 891797947766325260) (lf 516157) (lf 516157)) (node (lf 123709622493337) (lf 9445624753240890982408) (lf 123709622493337) (lf 123709622493337)) (node (lf 13798732086116386390070) (lf 8707691961886615994416) (lf 13798732086116386390070) (lf 13798732086116386390070))) (node (node (lf 126455515504774) (lf 9371900836136794882072) (lf 126455515504774) (lf 126455515504774)) (node (lf 11806492703664705568816) (lf 1130500274499485732) (lf 11806492703664705568816) (lf 11806492703664705568816)) (node (lf 141302345490649) (lf 129752305074196) (lf 141302345490649) (lf 141302345490649)) (node (lf 1729453183866896480) (lf 8781541999571487998020) (lf 1729453183866896480) (lf 1729453183866896480))))) (node (node (node (node (lf 2483101701) (lf 3547567) (lf 9076734941847163109446) (lf 2483101701)) (node (lf 7046897713) (lf 9371900838335818137628) (lf 7046897713) (lf 7046897713)) (node (lf 116561924366468) (lf 882796796832153638) (lf 116561924366468) (lf 116561924366468)) (node (lf 133056612319460) (lf 9445705824631253565460) (lf 133056612319460) (lf 133056612319460))) (node (node (lf 112710479093893) (lf 3391829) (lf 112710479093893) (lf 112710479093893)) (node (lf 3288719405) (lf 7527136368864564609070) (lf 3288719405) (lf 3288719405)) (node (lf 14027415695) (lf 1130533262801600592) (lf 14027415695) (lf 14027415695)) (node (lf 132507057873101) (lf 129754184122416) (lf 132507057873101) (lf 132507057873101))) (node (node (lf 47832447000599) (lf 112160387203096) (lf 47832447000599) (lf 47832447000599)) (node (lf 65424633258007) (lf 131956428636256) (lf 65424633258007) (lf 65424633258007)) (node (lf 65426915254295) (lf 7969732104954111623176) (lf 65426915254295) (lf 65426915254295)) (node (lf 141303419347177) (lf 7231952429390097743908) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 1286173) (lf 1572928) (lf 1286173) (lf 1286173)) (node (lf 2056347) (lf 738675561106538518) (lf 2056347) (lf 2056347)) (node (lf 2056395) (lf 9445840926023005159432) (lf 2056395) (lf 2056395)) (node (lf 16577896633) (lf 7969930285327948841008) (lf 16577896633) (lf 16577896633)))) (node (node (node (lf 13221798021) (lf 3391773) (lf 9445777915210640457808) (lf 13221798021)) (node (lf 59926403915789) (lf 9371765731446508404766) (lf 59926403915789) (lf 59926403915789)) (node (lf 5973352519) (lf 1130511270421233712) (lf 5973352519) (lf 5973352519)) (node (lf 16443547845) (lf 6789149499130388987926) (lf 16443547845) (lf 16443547845))) (node (node (lf 10671480967) (lf 3514795) (lf 10671480967) (lf 10671480967)) (node (lf 1080969475564880044) (lf 8265006135112823734324) (lf 1080969475564880044) (lf 1080969475564880044)) (node (lf 1071978770662473870) (lf 1130538761970434152) (lf 1071978770662473870) (lf 1071978770662473870)) (node (lf 69826438291503) (lf 127556503011396) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 118208171532435) (lf 1277980) (lf 118208171532435) (lf 118208171532435)) (node (lf 7010591510958326464662) (lf 828747552714588168) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 135804116164759) (lf 7969786148149640167432) (lf 135804116164759) (lf 135804116164759)) (node (lf 1990771) (lf 6789194543922755797030) (lf 1990771) (lf 1990771))) (node (node (lf 105014031999119) (lf 6420169582758764707864) (lf 105014031999119) (lf 105014031999119)) (node (lf 1564735) (lf 11141341222) (lf 1564735) (lf 1564735)) (node (lf 1008927826794610844) (lf 9445561705045130936332) (lf 1008927826794610844) (lf 1008927826794610844)) (node (lf 15638143161) (lf 9445840948013237714992) (lf 15638143161) (lf 15638143161)))) (node (node (node (lf 13355835527) (lf 3309863) (lf 13355835527) (lf 13355835527)) (node (lf 6936768500368374268044) (lf 9371729710346070769708) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 12101460473105837752328) (lf 1130512370469748792) (lf 12101460473105837752328) (lf 12101460473105837752328)) (node (lf 15638257831) (lf 9445624760937472376854) (lf 15638257831) (lf 15638257831))) (node (node (lf 46731190542357) (lf 3457393) (lf 46731190542357) (lf 46731190542357)) (node (lf 64325255864371) (lf 7896125297933001785398) (lf 64325255864371) (lf 64325255864371)) (node (lf 16309215443) (lf 7305577260705321746440) (lf 16309215443) (lf 16309215443)) (node (lf 16040911023) (lf 134154378182736) (lf 16040911023) (lf 16040911023))) (node (node (lf 31337759301641) (lf 112161729380396) (lf 31337759301641) (lf 31337759301641)) (node (lf 4362543129) (lf 1130537656016338952) (lf 4362543129) (lf 4362543129)) (node (lf 6510288981) (lf 7674728314962298044424) (lf 6510288981) (lf 6510288981)) (node (lf 16443662517) (lf 8560262118987189125158) (lf 16443662517) (lf 16443662517))) (node (node (lf 125356406571173) (lf 7084369463003828371480) (lf 125356406571173) (lf 125356406571173)) (node (lf 12819292319) (lf 15570526312) (lf 12819292319) (lf 12819292319)) (node (lf 1826975) (lf 7305586274501646270484) (lf 1826975) (lf 1826975)) (node (lf 115457101795695841518534718) (lf 8707800052675719594040) (lf 115457101795695841518534718) (lf 115457101795695841518534718)))) (node (node (node (lf 13624254603) (lf 3375425) (lf 13624254603) (lf 13624254603)) (node (lf 97318524477583) (lf 112161729380396) (lf 97318524477583) (lf 97318524477583)) (node (lf 112713566560397) (lf 1130533261996294212) (lf 112713566560397) (lf 112713566560397)) (node (lf 7449976939) (lf 140748495257636) (lf 7449976939) (lf 7449976939))) (node (node (lf 117108257235077) (lf 3416479) (lf 117108257235077) (lf 117108257235077)) (node (lf 134702591025317) (lf 9371909865326282195008) (lf 134702591025317) (lf 134702591025317)) (node (lf 117112149942421) (lf 91268592222216) (lf 117112149942421) (lf 117112149942421)) (node (lf 70926084186161) (lf 135256305746036) (lf 70926084186161) (lf 70926084186161))) (node (node (lf 119309428007063) (lf 105565196386356) (lf 119309428007063) (lf 119309428007063)) (node (lf 417835) (lf 1062934733606715404) (lf 417835) (lf 417835)) (node (lf 778333) (lf 8781587002582412951560) (lf 778333) (lf 778333)) (node (lf 17114783987) (lf 7674728336952530599984) (lf 17114783987) (lf 17114783987))) (node (node (lf 3825524773) (lf 139648178307096) (lf 3825524773) (lf 3825524773)) (node (lf 869299194305118384) (lf 1130511269615927332) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 9445746397716005191888) (lf 6789140490831622602772) (lf 9445746397716005191888) (lf 9445746397716005191888)) (node (lf 141304358904001) (lf 8560226106682844512324) (lf 141304358904001) (lf 141304358904001)))))) (node (node (node (node (node (lf 1161938600137375748) (lf 141303419248833) (lf 8707836088069808390212) (lf 1161938600137375748)) (node (lf 7046832167) (lf 8855220867485170778140) (lf 7046832167) (lf 7046832167)) (node (lf 1153027620096901296) (lf 1130533259848810532) (lf 1153027620096901296) (lf 1153027620096901296)) (node (lf 1153045214430691536) (lf 8707691946493453205524) (lf 1153045214430691536) (lf 1153045214430691536))) (node (node (lf 24740957888523) (lf 3522881) (lf 24740957888523) (lf 24740957888523)) (node (lf 96218744414351) (lf 123156845821996) (lf 96218744414351) (lf 96218744414351)) (node (lf 130306960629957) (lf 1130538759554515012) (lf 130306960629957) (lf 130306960629957)) (node (lf 16040943787) (lf 114360350015526) (lf 16040943787) (lf 16040943787))) (node (node (lf 117110136283269) (lf 3473791) (lf 117110136283269) (lf 117110136283269)) (node (lf 9002857885867424759956) (lf 117661435084876) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 121510330671253) (lf 114358336749576) (lf 121510330671253) (lf 121510330671253)) (node (lf 111225898279994892218925104) (lf 8560036937906308562980) (lf 111225898279994892218925104) (lf 111225898279994892218925104))) (node (node (lf 972861642219094152) (lf 139650057355316) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 1548443) (lf 10403086356) (lf 1548443) (lf 1548443)) (node (lf 1810643) (lf 8781623031379431981064) (lf 1810643) (lf 1810643)) (node (lf 17114783927) (lf 9002893910262034235440) (lf 17114783927) (lf 17114783927)))) (node (node (node (lf 4630683653) (lf 3244303) (lf 8707908146763358076998) (lf 4630683653)) (node (lf 11745468587) (lf 139648446742556) (lf 11745468587) (lf 11745468587)) (node (lf 6912925767) (lf 1130522264866586662) (lf 6912925767) (lf 6912925767)) (node (lf 7315693605) (lf 101165136543766) (lf 7315693605) (lf 7315693605))) (node (node (lf 918828891447050372) (lf 3490135) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 62126769446959) (lf 117659421818926) (lf 62126769446959) (lf 62126769446959)) (node (lf 16040730767) (lf 1044953871208480856) (lf 16040730767) (lf 16040730767)) (node (lf 132507057627309) (lf 108863999754296) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 84023517546404981246148614) (lf 139648178307096) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 93696104703966975552176150) (lf 1130484879457419272) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 103367511432038939215052822) (lf 6789149491433807593480) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 132507057660081) (lf 7305793448880598712356) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 103914386137229) (lf 139651667968076) (lf 103914386137229) (lf 103914386137229)) (node (lf 4362575901) (lf 882790749182656534) (lf 4362575901) (lf 4362575901)) (node (lf 6510321741) (lf 82472767504396) (lf 6510321741) (lf 6510321741)) (node (lf 16577798329) (lf 8560262124484747264048) (lf 16577798329) (lf 16577798329)))) (node (node (node (lf 1543626759) (lf 3359007) (lf 9445831962804215513176) (lf 1543626759)) (node (lf 97318390292621) (lf 7896125284738862252062) (lf 97318390292621) (lf 97318390292621)) (node (lf 7047012361) (lf 1130522265537675312) (lf 7047012361) (lf 7047012361)) (node (lf 7986815079) (lf 7674674279463350894614) (lf 7986815079) (lf 7986815079))) (node (node (lf 1543675923) (lf 3178861) (lf 1543675923) (lf 1543675923)) (node (lf 3557187603) (lf 8855392017465150701620) (lf 3557187603) (lf 3557187603)) (node (lf 7584096337) (lf 76974940848136) (lf 7584096337) (lf 7584096337)) (node (lf 140203907735783) (lf 140750642741316) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 118209782145159) (lf 100066161770526) (lf 118209782145159) (lf 118209782145159)) (node (lf 9076653868811560468630) (lf 1130512367248523272) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 9076798002144061571222) (lf 9076590792574226530312) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 16577880275) (lf 8707655927592038826022) (lf 16577880275) (lf 16577880275))) (node (node (lf 8191210140077751713934) (lf 6715389545532692463640) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 4228309039) (lf 12349300792) (lf 4228309039) (lf 4228309039)) (node (lf 8523604055) (lf 9445777877827245113356) (lf 8523604055) (lf 8523604055)) (node (lf 1153056760108089528) (lf 8707746009480191049784) (lf 1153056760108089528) (lf 1153056760108089528)))) (node (node (node (lf 1122313) (lf 3457327) (lf 1122313) (lf 1122313)) (node (lf 8707709976289488437388) (lf 98967589650476) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 13758980235) (lf 1071957876786708536) (lf 13758980235) (lf 13758980235)) (node (lf 16577781927) (lf 8707908120375079010326) (lf 16577781927) (lf 16577781927))) (node (node (lf 83418980840614172431630340) (lf 3309941) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 64324987297813) (lf 9371909859828724056118) (lf 64324987297813) (lf 64324987297813)) (node (lf 64327403610181) (lf 9076464691784659927048) (lf 64327403610181) (lf 64327403610181)) (node (lf 70926084202605) (lf 130856380121176) (lf 70926084202605) (lf 70926084202605))) (node (node (lf 48932092846101) (lf 139649520484396) (lf 48932092846101) (lf 48932092846101)) (node (lf 12953526455) (lf 10403020812) (lf 12953526455) (lf 12953526455)) (node (lf 123709622509781) (lf 9076680864566774104072) (lf 123709622509781) (lf 123709622509781)) (node (lf 134705544077493) (lf 9445777892120896274470) (lf 134705544077493) (lf 134705544077493))) (node (node (lf 3691372583) (lf 7896071238244798824472) (lf 3691372583) (lf 3691372583)) (node (lf 9371810785588483047582) (lf 16510050422) (lf 9371810785588483047582) (lf 9371810785588483047582)) (node (lf 106390194929471084095537232) (lf 91269397528596) (lf 106390194929471084095537232) (lf 106390194929471084095537232)) (node (lf 9445881521099197104318) (lf 9445777902016500924472) (lf 9445881521099197104318) (lf 9445881521099197104318))))) (node (node (node (node (lf 1138823) (lf 3260675) (lf 8707908145663846449220) (lf 1138823)) (node (lf 3825606693) (lf 98966515908636) (lf 3825606693) (lf 3825606693)) (node (lf 46734412128261) (lf 1153011673150554139) (lf 46734412128261) (lf 46734412128261)) (node (lf 1594336947366314084) (lf 8560172037099036901396) (lf 1594336947366314084) (lf 1594336947366314084))) (node (node (lf 42334217805837) (lf 3293509) (lf 42334217805837) (lf 42334217805837)) (node (lf 7010555477762724118670) (lf 8855247898978539700270) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 8117504253868195217548) (lf 1130522267014070342) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 62129722662989) (lf 140748629475366) (lf 62129722662989) (lf 62129722662989))) (node (node (lf 7822230218758660702340) (lf 85772107743256) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 1499191) (lf 8265105231896812109908) (lf 1499191) (lf 1499191)) (node (lf 9003002018649834406036) (lf 130851011411976) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 132507192107185) (lf 7231916400593078714404) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 972878684850651272) (lf 117659958689846) (lf 972878684850651272) (lf 972878684850651272)) (node (lf 1564827) (lf 828747553519894548) (lf 1564827) (lf 1564827)) (node (lf 1827027) (lf 9003056017858387312648) (lf 1827027) (lf 1827027)) (node (lf 140204310421687) (lf 7969885249331675054128) (lf 140204310421687) (lf 140204310421687)))) (node (node (node (lf 11074084997) (lf 3227925) (lf 9445831952908610863174) (lf 11074084997)) (node (lf 15772016811) (lf 6715398556030482104350) (lf 15772016811) (lf 15772016811)) (node (lf 14430036103) (lf 1130534359494672422) (lf 14430036103) (lf 14430036103)) (node (lf 15906709733) (lf 118757322850326) (lf 15906709733) (lf 15906709733))) (node (node (lf 25840603750411) (lf 3391835) (lf 25840603750411) (lf 25840603750411)) (node (lf 7583834161) (lf 7084369478396991160372) (lf 7583834161) (lf 7583834161)) (node (lf 14966907023) (lf 1130538760896692312) (lf 14966907023) (lf 14966907023)) (node (lf 8855504637150434525356) (lf 129754720993336) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 87421443301511) (lf 98966515908636) (lf 87421443301511) (lf 87421443301511)) (node (lf 135802102669479) (lf 16845438984) (lf 135802102669479) (lf 135802102669479)) (node (lf 122610110881991) (lf 8560036922513145774088) (lf 122610110881991) (lf 122610110881991)) (node (lf 141303419117745) (lf 9445624768634053771300) (lf 141303419117745) (lf 141303419117745))) (node (node (lf 990895282651873428) (lf 139652204838996) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 12953559221) (lf 1044920335768289302) (lf 12953559221) (lf 12953559221)) (node (lf 6241755165) (lf 114358605185036) (lf 6241755165) (lf 6241755165)) (node (lf 17248985273) (lf 8707908134668730171440) (lf 17248985273) (lf 17248985273)))) (node (node (node (lf 4765048839) (lf 3490079) (lf 9445795942803289505896) (lf 4765048839)) (node (lf 103915728511141) (lf 117658348077086) (lf 103915728511141) (lf 103915728511141)) (node (lf 7047159877) (lf 1071953478740197424) (lf 7047159877) (lf 7047159877)) (node (lf 7449927719) (lf 7969876227838769135638) (lf 7449927719) (lf 7449927719))) (node (node (lf 12013723795) (lf 3309933) (lf 12013723795) (lf 12013723795)) (node (lf 12148170899) (lf 123157382692916) (lf 12148170899) (lf 12148170899)) (node (lf 132506252353741) (lf 5460875831733246869512) (lf 132506252353741) (lf 132506252353741)) (node (lf 140203907735727) (lf 129755660517446) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 7896026202252887867526) (lf 117658348077086) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 31339772813337) (lf 1130522262853320712) (lf 31339772813337) (lf 31339772813337)) (node (lf 1777753) (lf 7674674271766769500168) (lf 1777753) (lf 1777753)) (node (lf 2007157) (lf 8560118003799113007142) (lf 2007157) (lf 2007157))) (node (node (lf 29140078338053) (lf 94568200896536) (lf 29140078338053) (lf 29140078338053)) (node (lf 8523341871) (lf 13288824902) (lf 8523341871) (lf 8523341871)) (node (lf 1843423) (lf 9445480641351349747726) (lf 1843423) (lf 1843423)) (node (lf 2056435) (lf 7674737348549831868472) (lf 2056435) (lf 2056435)))) (node (node (node (lf 9195012228) (lf 3424567) (lf 9195012228) (lf 9195012228)) (node (lf 61026184060943) (lf 100067101294636) (lf 61026184060943) (lf 61026184060943)) (node (lf 59928820162629) (lf 1130512371275055172) (lf 59928820162629) (lf 59928820162629)) (node (lf 860263) (lf 101166076067876) (lf 860263) (lf 860263))) (node (node (lf 99516339626131) (lf 3252619) (lf 99516339626131) (lf 99516339626131)) (node (lf 101716973740181) (lf 112163071557696) (lf 101716973740181) (lf 101716973740181)) (node (lf 102762974726248130400632900) (lf 7231799291609604079624) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 62129856913457) (lf 129757942218856) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 10330573028832560988168) (lf 112161863598126) (lf 10330573028832560988168) (lf 10330573028832560988168)) (node (lf 12416622745) (lf 1130500272888872972) (lf 12416622745) (lf 12416622745)) (node (lf 123709622509721) (lf 8560181037701221892104) (lf 123709622509721) (lf 123709622509721)) (node (lf 69826975162455) (lf 7674674293757002055728) (lf 69826975162455) (lf 69826975162455))) (node (node (lf 127005338427527) (lf 112160387203096) (lf 127005338427527) (lf 127005338427527)) (node (lf 96718788228421268288241712) (lf 17181925504) (lf 96718788228421268288241712) (lf 96718788228421268288241712)) (node (lf 12987084341976450662480) (lf 114359142055956) (lf 12987084341976450662480) (lf 12987084341976450662480)) (node (lf 70927023743041) (lf 7674737355146901635140) (lf 70927023743041) (lf 70927023743041))))) (node (node (node (node (lf 1089541) (lf 3350935) (lf 9445840959008353992772) (lf 1089541)) (node (lf 7046897701) (lf 112160655638556) (lf 7046897701) (lf 7046897701)) (node (lf 125907840311429) (lf 1130500274633703462) (lf 125907840311429) (lf 125907840311429)) (node (lf 1925351) (lf 7969930269934786052116) (lf 1925351) (lf 1925351))) (node (node (lf 112710479093899) (lf 3342663) (lf 112710479093899) (lf 112710479093899)) (node (lf 8781505959783715618958) (lf 8855256906177794457646) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 8707854109071898083468) (lf 972891879123910736) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 13429734148749316948012) (lf 114361021104176) (lf 13429734148749316948012) (lf 13429734148749316948012))) (node (node (lf 17044108140551) (lf 98966247473176) (lf 17044108140551) (lf 17044108140551)) (node (lf 65424767508503) (lf 9371954913417183887446) (lf 65424767508503) (lf 65424767508503)) (node (lf 1761367) (lf 6125057697579801018376) (lf 1761367) (lf 1761367)) (node (lf 141303419363537) (lf 8707655926492527198244) (lf 141303419363537) (lf 141303419363537))) (node (node (lf 1302683) (lf 112163071557696) (lf 1302683) (lf 1302683)) (node (lf 2056371) (lf 1130537656821645332) (lf 2056371) (lf 2056371)) (node (lf 1728715) (lf 9445795890026731372552) (lf 1728715) (lf 1728715)) (node (lf 17249001717) (lf 9002902917461288992816) (lf 17249001717) (lf 17249001717)))) (node (node (node (lf 13221601413) (lf 3424537) (lf 8781623070961850581072) (lf 13221601413)) (node (lf 26941055082509) (lf 7084369466302363254814) (lf 26941055082509) (lf 26941055082509)) (node (lf 5973270597) (lf 828759098861748272) (lf 5973270597) (lf 5973270597)) (node (lf 16443613413) (lf 134150485868566) (lf 16443613413) (lf 16443613413))) (node (node (lf 10671480971) (lf 3440993) (lf 10671480971) (lf 10671480971)) (node (lf 132504104607917) (lf 100067638165556) (lf 132504104607917) (lf 132504104607917)) (node (lf 1071971074081079438) (lf 1071984265065775208) (lf 1071971074081079438) (lf 1071971074081079438)) (node (lf 1957999) (lf 108864805060676) (lf 1957999) (lf 1957999))) (node (node (lf 118207768879239) (lf 116558702215196) (lf 118207768879239) (lf 118207768879239)) (node (lf 135801968418967) (lf 1130494775062216712) (lf 135801968418967) (lf 135801968418967)) (node (lf 135804250415255) (lf 7231916385199915925512) (lf 135804250415255) (lf 135804250415255)) (node (lf 9445818464107209818288) (lf 8707908128071660404772) (lf 9445818464107209818288) (lf 9445818464107209818288))) (node (node (lf 10551960965571011592206) (lf 1966192) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 12685058205) (lf 1153059503383511062) (lf 12685058205) (lf 12685058205)) (node (lf 14832804045) (lf 6789149493632830849036) (lf 14832804045) (lf 14832804045)) (node (lf 17248887001) (lf 9445795912016963928112) (lf 17248887001) (lf 17248887001)))) (node (node (node (lf 13355786375) (lf 3309861) (lf 9445804952201567518828) (lf 13355786375)) (node (lf 130304812916909) (lf 8264925065921484406828) (lf 130304812916909) (lf 130304812916909)) (node (lf 5973352457) (lf 1153018272033013808) (lf 5973352457) (lf 5973352457)) (node (lf 16040927463) (lf 9445615753738217619478) (lf 16040927463) (lf 16040927463))) (node (node (lf 29139004465171) (lf 3244399) (lf 29139004465171) (lf 29139004465171)) (node (lf 1089971177462849682) (lf 7822284278442500816950) (lf 1089971177462849682) (lf 1089971177462849682)) (node (lf 14430150867) (lf 5534689829625983565832) (lf 14430150867) (lf 14430150867)) (node (lf 16040943791) (lf 118761215164496) (lf 16040943791) (lf 16040943791))) (node (node (lf 13745439023113) (lf 95669054717996) (lf 13745439023113) (lf 13745439023113)) (node (lf 4362543157) (lf 1071941932593037320) (lf 4362543157) (lf 4362543157)) (node (lf 6510288983) (lf 8781478916191355863048) (lf 6510288983) (lf 6510288983)) (node (lf 13724904574675183108148) (lf 9445624769733565399078) (lf 13724904574675183108148) (lf 13724904574675183108148))) (node (node (lf 125905692565637) (lf 6715425574329711493144) (lf 125905692565637) (lf 125905692565637)) (node (lf 12953575583) (lf 13959651408) (lf 12953575583) (lf 12953575583)) (node (lf 17114587351) (lf 8707908115977032499214) (lf 17114587351) (lf 17114587351)) (node (lf 115457138711704186634747966) (lf 9445624779629170049080) (lf 115457138711704186634747966) (lf 115457138711704186634747966)))) (node (node (node (lf 1006739467) (lf 3506491) (lf 1006739467) (lf 1006739467)) (node (lf 91277957943850287122169870) (lf 9371810775139363586092) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 114912724082885) (lf 1130522266879852612) (lf 114912724082885) (lf 114912724082885)) (node (lf 16175145189) (lf 118758262374436) (lf 16175145189) (lf 16175145189))) (node (node (lf 99516339658901) (lf 3449251) (lf 99516339658901) (lf 99516339658901)) (node (lf 103916265447589) (lf 116561118134336) (lf 103916265447589) (lf 103916265447589)) (node (lf 134704738771155) (lf 8707538817509052563464) (lf 134704738771155) (lf 134704738771155)) (node (lf 62129722695761) (lf 135255768875116) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 119307280507029) (lf 1425454) (lf 119307280507029) (lf 119307280507029)) (node (lf 499755) (lf 936833944040112140) (lf 499755) (lf 499755)) (node (lf 14564368537) (lf 7969930263337716285448) (lf 14564368537) (lf 14564368537)) (node (lf 13798732086116386258998) (lf 8781478938181588418608) (lf 13798732086116386258998) (lf 13798732086116386258998))) (node (node (lf 126456052375686) (lf 117657945423896) (lf 126456052375686) (lf 126456052375686)) (node (lf 11806492703664571351088) (lf 828752501791981604) (lf 11806492703664571351088) (lf 11806492703664571351088)) (node (lf 123709890961617) (lf 134150351650836) (lf 123709890961617) (lf 123709890961617)) (node (lf 17249067249) (lf 9076689904751377694788) (lf 17249067249) (lf 17249067249))))) (node (node (node (node (lf 4630585349) (lf 3178765) (lf 9445669823322025230406) (lf 4630585349)) (node (lf 7046832137) (lf 8855401011470265925660) (lf 7046832137) (lf 7046832137)) (node (lf 125358017388676) (lf 1130511269750145062) (lf 125358017388676) (lf 125358017388676)) (node (lf 1876069) (lf 8707908119275567382548) (lf 1876069) (lf 1876069))) (node (node (lf 112711552835717) (lf 3424597) (lf 112711552835717) (lf 112711552835717)) (node (lf 35737416622125) (lf 8265006131814288850990) (lf 35737416622125) (lf 35737416622125)) (node (lf 14966988999) (lf 1071971070926241872) (lf 14966988999) (lf 14966988999)) (node (lf 132507057873069) (lf 134152230699056) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 30238650327059) (lf 116558433779736) (lf 30238650327059) (lf 30238650327059)) (node (lf 65424633159703) (lf 139654083887216) (lf 65424633159703) (lf 65424633159703)) (node (lf 65426780905495) (lf 8560027915313891016712) (lf 65426780905495) (lf 65426780905495)) (node (lf 132507057856721) (lf 7305739405685070168100) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 10478164980977407000588) (lf 139650862661696) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 9224227824150015983770) (lf 1130494776001740822) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 1663131) (lf 5534689831825006821388) (lf 1663131) (lf 1663131)) (node (lf 17249001705) (lf 8560226095687728234544) (lf 17249001705) (lf 17249001705)))) (node (node (node (lf 1105927) (lf 3440925) (lf 8707908156658962727000) (lf 1105927)) (node (lf 90671650296583557193433100) (lf 8855301933377975222302) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 7047094343) (lf 891809493645049904) (lf 7047094343) (lf 7047094343)) (node (lf 16443547813) (lf 9445480645749396258838) (lf 16443547813) (lf 16443547813))) (node (node (lf 11745222791) (lf 3539297) (lf 11745222791) (lf 11745222791)) (node (lf 131954281685166) (lf 105565196386356) (lf 131954281685166) (lf 131954281685166)) (node (lf 1712209) (lf 1153049058358591592) (lf 1712209) (lf 1712209)) (node (lf 13503521126143666995246) (lf 129755526299716) (lf 13503521126143666995246) (lf 13503521126143666995246))) (node (node (lf 118209782145171) (lf 139648446742556) (lf 118209782145171) (lf 118209782145171)) (node (lf 9076653869361651925158) (lf 1130504670667014152) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 135804653068487) (lf 8560081958509419560968) (lf 135804653068487) (lf 135804653068487)) (node (lf 7986913395) (lf 7231916401692590342182) (lf 7986913395) (lf 7986913395))) (node (node (lf 855771350710796430) (lf 6715317487938654404632) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 4362592311) (lf 16845684774) (lf 4362592311) (lf 4362592311)) (node (lf 1826911) (lf 8707745985290935238668) (lf 1826911) (lf 1826911)) (node (lf 1153056760913527000) (lf 7305793459875714990136) (lf 1153056760913527000) (lf 1153056760913527000)))) (node (node (node (lf 11208417415) (lf 3326247) (lf 11208417415) (lf 11208417415)) (node (lf 8707709976289488486564) (lf 6715425585324827770924) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 5167996939) (lf 936849887965347896) (lf 5167996939) (lf 5167996939)) (node (lf 16577847527) (lf 7969930271034297679894) (lf 16577847527) (lf 16577847527))) (node (node (lf 46732801155093) (lf 3482023) (lf 46732801155093) (lf 46732801155093)) (node (lf 64324987412517) (lf 112162400469046) (lf 64324987412517) (lf 64324987412517)) (node (lf 14430134419) (lf 7674512142180183867400) (lf 14430134419) (lf 14430134419)) (node (lf 17114718383) (lf 135253889826896) (lf 17114718383) (lf 17114718383))) (node (node (lf 48929945346057) (lf 116559775957036) (lf 48929945346057) (lf 48929945346057)) (node (lf 106115288719541) (lf 1107970729612066824) (lf 106115288719541) (lf 106115288719541)) (node (lf 53332287332377) (lf 7969876220142187741192) (lf 53332287332377) (lf 53332287332377)) (node (lf 134706483601589) (lf 8707836071577133973542) (lf 134706483601589) (lf 134706483601589))) (node (node (lf 125355869642884) (lf 7822239225953552613400) (lf 125355869642884) (lf 125355869642884)) (node (lf 17114325175) (lf 16846225512) (lf 17114325175) (lf 17114325175)) (node (lf 17114587295) (lf 7674521155976508391444) (lf 17114587295) (lf 17114587295)) (node (lf 141304358953199) (lf 9445669815625443835960) (lf 141304358953199) (lf 141304358953199)))) (node (node (node (lf 11476787339) (lf 3408193) (lf 11476787339) (lf 11476787339)) (node (lf 131403519221927) (lf 116559775957036) (lf 131403519221927) (lf 131403519221927)) (node (lf 121510062301381) (lf 1071964473856475204) (lf 121510062301381) (lf 121510062301381)) (node (lf 7449960523) (lf 96768163708966) (lf 7449960523) (lf 7449960523))) (node (node (lf 117110136316053) (lf 3359103) (lf 117110136316053) (lf 117110136316053)) (node (lf 103915996881045) (lf 123158187999296) (lf 103915996881045) (lf 103915996881045)) (node (lf 121510599237781) (lf 96766150443016) (lf 121510599237781) (lf 121510599237781)) (node (lf 62129722499121) (lf 140753998184566) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 101715094446217) (lf 112162266251316) (lf 101715094446217) (lf 101715094446217)) (node (lf 94905178124558540946620442) (lf 1130533258238197772) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 761939) (lf 9076734907762302648328) (lf 761939) (lf 761939)) (node (lf 16577880279) (lf 7969876242132420296752) (lf 16577880279) (lf 16577880279))) (node (node (lf 2617548809) (lf 6715326497336932417564) (lf 2617548809) (lf 2617548809)) (node (lf 9445602264933595545776) (lf 972867689868099620) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 1013431976714764496) (lf 7674638249566820237332) (lf 1013431976714764496) (lf 1013431976714764496)) (node (lf 141304358772929) (lf 8707800059272789360708) (lf 141304358772929) (lf 141304358772929)))))) (node (node (node (node (node (lf 1106053) (lf 1157564758318907584) (lf 8781623064364780814404) (lf 1106053)) (node (lf 3825524745) (lf 95667980976156) (lf 3825524745) (lf 3825524745)) (node (lf 1613893) (lf 1071946881670430756) (lf 1613893) (lf 1613893)) (node (lf 876645) (lf 7305793440084505690132) (lf 876645) (lf 876645))) (node (node (lf 42333143932939) (lf 3547567) (lf 42333143932939) (lf 42333143932939)) (node (lf 131403384971407) (lf 131952938975276) (lf 131403384971407) (lf 131403384971407)) (node (lf 121509793800333) (lf 1153029267149291588) (lf 121509793800333) (lf 121509793800333)) (node (lf 9224444023324234301610) (lf 118758396592166) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 6641530511650192507012) (lf 3506559) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 9002839869819446395028) (lf 123158993305676) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 134704470204565) (lf 118756383326216) (lf 134704470204565) (lf 134704470204565)) (node (lf 132507192107241) (lf 8707610890496253411364) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 972878684850667668) (lf 105565330604086) (lf 972878684850667668) (lf 972878684850667668)) (node (lf 2056381) (lf 1130493676355878932) (lf 2056381) (lf 2056381)) (node (lf 1810635) (lf 9445705818034183798792) (lf 1810635) (lf 1810635)) (node (lf 16577781975) (lf 9076680886557006659632) (lf 16577781975) (lf 16577781975)))) (node (node (node (lf 4630814725) (lf 3293455) (lf 9445777909713082318918) (lf 4630814725)) (node (lf 11611234443) (lf 7084324430306089467934) (lf 11611234443) (lf 11611234443)) (node (lf 5839052807) (lf 1044926383417786406) (lf 5839052807) (lf 5839052807)) (node (lf 7852564549) (lf 107762206408726) (lf 7852564549) (lf 7852564549))) (node (node (lf 918828892453707914) (lf 3211609) (lf 918828892453707914) (lf 918828892453707914)) (node (lf 4362477613) (lf 123156980039726) (lf 4362477613) (lf 4362477613)) (node (lf 16040681671) (lf 1130531064315183192) (lf 16040681671) (lf 16040681671)) (node (lf 130307497500845) (lf 114361557975096) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 87421443301523) (lf 86871887822876) (lf 87421443301523) (lf 87421443301523)) (node (lf 93696104730989123407757334) (lf 698140414741495816) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 119311441748167) (lf 7231871349203642138632) (lf 119311441748167) (lf 119311441748167)) (node (lf 141303419314385) (lf 7969876235535350530084) (lf 141303419314385) (lf 141303419314385))) (node (node (lf 121506572181645) (lf 117661971955796) (lf 121506572181645) (lf 121506572181645)) (node (lf 4094074925) (lf 936833944711200790) (lf 4094074925) (lf 4094074925)) (node (lf 6510321693) (lf 7969669056758351577100) (lf 6510321693) (lf 6510321693)) (node (lf 16577667257) (lf 8707836077074692112432) (lf 16577667257) (lf 16577667257)))) (node (node (node (lf 4764852231) (lf 3408159) (lf 9445840970003470270552) (lf 4764852231)) (node (lf 130304007577771) (lf 112160789856286) (lf 130304007577771) (lf 130304007577771)) (node (lf 5973352517) (lf 1044931880975925296) (lf 5973352517) (lf 5973352517)) (node (lf 7047274535) (lf 8707691947592964833302) (lf 7047274535) (lf 7047274535))) (node (node (lf 10134659219) (lf 3195245) (lf 10134659219) (lf 10134659219)) (node (lf 7717953587) (lf 116560312827956) (lf 7717953587) (lf 7717953587)) (node (lf 15101206733) (lf 7231754255613330292744) (lf 15101206733) (lf 15101206733)) (node (lf 16175194343) (lf 114362497499206) (lf 16175194343) (lf 16175194343))) (node (node (lf 6715326495144419672198) (lf 105563719991326) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 1515577) (lf 936833943771676680) (lf 1515577) (lf 1515577)) (node (lf 9076770979996205891734) (lf 9445525674049088651272) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 16577880243) (lf 9445525690541763067942) (lf 16577880243) (lf 16577880243))) (node (node (lf 1351717) (lf 7084324427007554584600) (lf 1351717) (lf 1351717)) (node (lf 4228309023) (lf 16845832248) (lf 4228309023) (lf 4228309023)) (node (lf 6376054815) (lf 96766553096206) (lf 6376054815) (lf 6376054815)) (node (lf 1153055660596461752) (lf 8781532985775163473976) (lf 1153055660596461752) (lf 1153055660596461752)))) (node (node (node (lf 204809) (lf 3277107) (lf 204809) (lf 204809)) (node (lf 1433647) (lf 9371756731943835041836) (lf 1433647) (lf 1433647)) (node (lf 1925323) (lf 1130537659237564472) (lf 1925323) (lf 1925323)) (node (lf 15503777959) (lf 9445777883324803252246) (lf 15503777959) (lf 15503777959))) (node (node (lf 86321931657363) (lf 3162487) (lf 86321931657363) (lf 86321931657363)) (node (lf 93089501971846011145191444) (lf 123157516910646) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 48933972254741) (lf 9445399573259522048008) (lf 48933972254741) (lf 48933972254741)) (node (lf 62129856946257) (lf 134154915053656) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 48932092846089) (lf 98967723868206) (lf 48932092846089) (lf 48932092846089)) (node (lf 12416639129) (lf 738675560435449868) (lf 12416639129) (lf 12416639129)) (node (lf 14564384981) (lf 9445615746041636225032) (lf 14564384981) (lf 14564384981)) (node (lf 1103514964915290292) (lf 9445804913718660546598) (lf 1103514964915290292) (lf 1103514964915290292))) (node (node (lf 10847144912193109417990) (lf 8855301930079440338968) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 1581121) (lf 16846340214) (lf 1581121) (lf 1581121)) (node (lf 12986944728738600517712) (lf 101165002326036) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 9408965512754617893054) (lf 9445795916415010439224) (lf 9408965512754617893054) (lf 9408965512754617893054))))) (node (node (node (node (lf 1204359) (lf 3293443) (lf 8781695121958818873412) (lf 1204359)) (node (lf 3288637449) (lf 100066027552796) (lf 3288637449) (lf 3288637449)) (node (lf 11953940565911115702276) (lf 1153011674963247140) (lf 11953940565911115702276) (lf 11953940565911115702276)) (node (lf 1892581) (lf 7674737328758622568468) (lf 1892581) (lf 1892581))) (node (node (lf 9887652997285959254020) (lf 3211591) (lf 9887652997285959254020) (lf 9887652997285959254020)) (node (lf 8781505959783715651750) (lf 98967723868206) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 8707800064226900869260) (lf 1044943975603830854) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 62129722466349) (lf 101166881374256) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 7822230220957683957892) (lf 86871619387416) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 31339772796951) (lf 117661971955796) (lf 31339772796951) (lf 31339772796951)) (node (lf 9002984002601856041108) (lf 134149546344456) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 141303419363561) (lf 7305703376888051138596) (lf 141303419363561) (lf 141303419363561))) (node (node (lf 237595) (lf 131953610063926) (lf 237595) (lf 237595)) (node (lf 2056383) (lf 1130504671472320532) (lf 2056383) (lf 2056383)) (node (lf 1827019) (lf 9076842994153359736840) (lf 1827019) (lf 1827019)) (node (lf 140204310323383) (lf 8560181059691454447664) (lf 140204310323383) (lf 140204310323383)))) (node (node (node (lf 13221568645) (lf 3277077) (lf 9445840960107865620550) (lf 13221568645)) (node (lf 1053937981860438154) (lf 8855220868584682405918) (lf 1053937981860438154) (lf 1053937981860438154)) (node (lf 15503777927) (lf 1098969578946330662) (lf 15503777927) (lf 15503777927)) (node (lf 16443580645) (lf 127553416003606) (lf 16443580645) (lf 16443580645))) (node (node (lf 25840603750407) (lf 3318163) (lf 25840603750407) (lf 25840603750407)) (node (lf 106114751783085) (lf 7822239241346715402292) (lf 106114751783085) (lf 106114751783085)) (node (lf 16040648847) (lf 1153040262265569368) (lf 16040648847) (lf 16040648847)) (node (lf 1080994218401956012) (lf 130854232637496) (lf 1080994218401956012) (lf 1080994218401956012))) (node (node (lf 100615985504407) (lf 100066027552796) (lf 100615985504407) (lf 100615985504407)) (node (lf 135802102669463) (lf 738675560167014408) (lf 135802102669463) (lf 135802102669463)) (node (lf 122610110881943) (lf 8707610875103090622472) (lf 122610110881943) (lf 122610110881943)) (node (lf 9445818464107210014928) (lf 8560262117887677497380) (lf 9445818464107210014928) (lf 9445818464107210014928))) (node (node (lf 990895282651873420) (lf 1753174) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 12953559213) (lf 1130531059885998102) (lf 12953559213) (lf 12953559213)) (node (lf 15101305045) (lf 129751768203276) (lf 15101305045) (lf 15101305045)) (node (lf 16443580633) (lf 8781695110963702595632) (lf 16443580633) (lf 16443580633)))) (node (node (node (lf 9597689991) (lf 3522847) (lf 9445804950002544263272) (lf 9597689991)) (node (lf 97318390243469) (lf 9371909846634584522782) (lf 97318390243469) (lf 97318390243469)) (node (lf 5973254153) (lf 1098975076504469552) (lf 5973254153) (lf 5973254153)) (node (lf 7986798663) (lf 8560172038198548529174) (lf 7986798663) (lf 7986798663))) (node (node (lf 14161207443) (lf 3342701) (lf 14161207443) (lf 14161207443)) (node (lf 16308936883) (lf 131953475846196) (lf 16308936883) (lf 16308936883)) (node (lf 131956429430988) (lf 78074452492296) (lf 131956429430988) (lf 131956429430988)) (node (lf 16175194287) (lf 130855172161606) (lf 16175194287) (lf 16175194287))) (node (node (lf 7896026205551489900678) (lf 131951999451166) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 4362543159) (lf 1044920334828765192) (lf 4362543159) (lf 4362543159)) (node (lf 53332287348821) (lf 7969822176946659196936) (lf 53332287348821) (lf 53332287348821)) (node (lf 1675403390463279188) (lf 9445561719338782097446) (lf 1675403390463279188) (lf 1675403390463279188))) (node (node (lf 10773348927599370608644) (lf 7527055291976643887128) (lf 10773348927599370608644) (lf 10773348927599370608644)) (node (lf 8523341855) (lf 16845946950) (lf 8523341855) (lf 8523341855)) (node (lf 17114603743) (lf 9445525677347623534606) (lf 17114603743) (lf 17114603743)) (node (lf 2056427) (lf 7969885253729721565240) (lf 2056427) (lf 2056427)))) (node (node (node (lf 83572078723204) (lf 3506487) (lf 83572078723204) (lf 83572078723204)) (node (lf 61026049777679) (lf 7822284272944942678060) (lf 61026049777679) (lf 61026049777679)) (node (lf 44535388872717) (lf 936856485035114564) (lf 44535388872717) (lf 44535388872717)) (node (lf 860261) (lf 107763145932836) (lf 860261) (lf 860261))) (node (node (lf 117108525670547) (lf 3277175) (lf 117108525670547) (lf 117108525670547)) (node (lf 99517816152213) (lf 9371864829330008408128) (lf 99517816152213) (lf 99517816152213)) (node (lf 102762089264516544363790356) (lf 7305586267904576503816) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 70926084202545) (lf 130857453863016) (lf 70926084202545) (lf 70926084202545))) (node (node (lf 10330573028832560971784) (lf 116559910174766) (lf 10330573028832560971784) (lf 10330573028832560971784)) (node (lf 12953526425) (lf 828747552983023628) (lf 12953526425) (lf 12953526425)) (node (lf 14564384921) (lf 8707754990291166740488) (lf 14564384921) (lf 14564384921)) (node (lf 69826975031351) (lf 7969822198936891752496) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 100067236438150) (lf 8855392002071987912728) (lf 100067236438150) (lf 100067236438150)) (node (lf 11806492703664705601592) (lf 747687708499165220) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 12987084341976316444752) (lf 118757188632596) (lf 12987084341976316444752) (lf 12987084341976316444752)) (node (lf 70927023611969) (lf 7969885260326791331908) (lf 70927023611969) (lf 70927023611969))))) (node (node (node (node (lf 872488965) (lf 3449251) (lf 7969930297422576746566) (lf 872488965)) (node (lf 7046733833) (lf 9371864809538799108124) (lf 7046733833) (lf 7046733833)) (node (lf 125908377182341) (lf 828753601303609382) (lf 125908377182341) (lf 125908377182341)) (node (lf 1990887) (lf 8560226080294565445652) (lf 1990887) (lf 1990887))) (node (node (lf 112711552835723) (lf 3457353) (lf 112711552835723) (lf 112711552835723)) (node (lf 8781505959233624260750) (lf 100067235512366) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 14027415751) (lf 1130522267685158992) (lf 14027415751) (lf 14027415751)) (node (lf 13429720636300764741676) (lf 118759067680816) (lf 13429720636300764741676) (lf 13429720636300764741676))) (node (node (lf 30238650343447) (lf 100065759117336) (lf 30238650343447) (lf 30238650343447)) (node (lf 30239992635415) (lf 131955757547606) (lf 30239992635415) (lf 30239992635415)) (node (lf 65426915254343) (lf 6493992579054663139336) (lf 65426915254343) (lf 65426915254343)) (node (lf 141303419363505) (lf 8781442902787499622436) (lf 141303419363505) (lf 141303419363505))) (node (node (lf 1269907) (lf 116561118134336) (lf 1269907) (lf 1269907)) (node (lf 1400987) (lf 1107970730417373204) (lf 1400987) (lf 1400987)) (node (lf 2056403) (lf 9445804897225986129928) (lf 2056403) (lf 2056403)) (node (lf 16577896681) (lf 9076689893756261417008) (lf 16577896681) (lf 16577896681)))) (node (node (node (lf 11074183301) (lf 3490073) (lf 9445705857616602398800) (lf 11074183301)) (node (lf 59926672416805) (lf 7527091324072197799966) (lf 59926672416805) (lf 59926672416805)) (node (lf 7047012421) (lf 1130504673351368752) (lf 7047012421) (lf 7047012421)) (node (lf 15906676933) (lf 135249997512726) (lf 15906676933) (lf 15906676933))) (node (node (lf 11745222795) (lf 3473761) (lf 11745222795) (lf 11745222795)) (node (lf 105564995961004) (lf 7822284277342989189172) (lf 105564995961004) (lf 105564995961004)) (node (lf 1071978771065159822) (lf 1130534363923857512) (lf 1071978771065159822) (lf 1071978771065159822)) (node (lf 69826572574767) (lf 114362363281476) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 118209782161559) (lf 117658213859356) (lf 118209782161559) (lf 118209782161559)) (node (lf 105015642742935) (lf 792718755695558664) (lf 105015642742935) (lf 105015642742935)) (node (lf 135804116164807) (lf 7305703361494888349704) (lf 135804116164807) (lf 135804116164807)) (node (lf 9445818464106941382832) (lf 9445777891021384646692) (lf 9445818464106941382832) (lf 9445818464106941382832))) (node (node (lf 10551960982613777399830) (lf 139654083887216) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 12684992669) (lf 11007123492) (lf 12684992669) (lf 12684992669)) (node (lf 14832803997) (lf 7231916387398939181068) (lf 14832803997) (lf 14832803997)) (node (lf 17248886969) (lf 9445804919216218685488) (lf 17248886969) (lf 17248886969)))) (node (node (node (lf 10134610055) (lf 3326245) (lf 10134610055) (lf 10134610055)) (node (lf 130304007577741) (lf 8855220876281263800364) (lf 130304007577741) (lf 130304007577741)) (node (lf 7047094281) (lf 882806692436803640) (lf 7047094281) (lf 7047094281)) (node (lf 16577798375) (lf 7674737329858134196246) (lf 16577798375) (lf 16577798375))) (node (node (lf 46731190509587) (lf 3285391) (lf 46731190509587) (lf 46731190509587)) (node (lf 1482805) (lf 8265006136212335362102) (lf 1482805) (lf 1482805)) (node (lf 16309199059) (lf 81372987424776) (lf 16309199059) (lf 16309199059)) (node (lf 17114718439) (lf 127557308317776) (lf 17114718439) (lf 17114718439))) (node (node (lf 31337759301653) (lf 98967589650476) (lf 31337759301653) (lf 31337759301653)) (node (lf 35737953542169) (lf 1130534357481406472) (lf 35737953542169) (lf 35737953542169)) (node (lf 53332287348761) (lf 9445561702846107680776) (lf 53332287348761) (lf 53332287348761)) (node (lf 1675403389523623988) (lf 8560226090190170095654) (lf 1675403389523623988) (lf 1675403389523623988))) (node (node (lf 125906229436549) (lf 7084360455804573614104) (lf 125906229436549) (lf 125906229436549)) (node (lf 17114341567) (lf 14496784472) (lf 17114341567) (lf 17114341567)) (node (lf 14967038111) (lf 9445804900524521013262) (lf 14967038111) (lf 14967038111)) (node (lf 115457138711704186634616894) (lf 7969930289725995352120) (lf 115457138711704186634616894) (lf 115457138711704186634616894)))) (node (node (node (lf 5033287691) (lf 3522875) (lf 5033287691) (lf 5033287691)) (node (lf 97318524510351) (lf 7822338316140471222316) (lf 97318524510351) (lf 97318524510351)) (node (lf 114912724082829) (lf 1044942876092203076) (lf 114912724082829) (lf 114912724082829)) (node (lf 131957033582820) (lf 127554355527716) (lf 131957033582820) (lf 131957033582820))) (node (node (lf 117108525703317) (lf 3187075) (lf 117108525703317) (lf 117108525703317)) (node (lf 103916265447573) (lf 9371900858127027437632) (lf 103916265447573) (lf 103916265447573)) (node (lf 119311307530389) (lf 9445408580458776805384) (lf 119311307530389) (lf 119311307530389)) (node (lf 62129722695729) (lf 140753327095916) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 101715094462601) (lf 139649654702126) (lf 101715094462601) (lf 101715094462601)) (node (lf 516147) (lf 972862741059141644) (lf 516147) (lf 516147)) (node (lf 15101272217) (lf 8560226073697495678984) (lf 15101272217) (lf 15101272217)) (node (lf 13798700558169410289718) (lf 9445561724836340236336) (lf 13798700558169410289718) (lf 13798700558169410289718))) (node (node (lf 1035927981531652230) (lf 8855446045267516456984) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 141300197744817) (lf 1130504672546062372) (lf 141300197744817) (lf 141300197744817)) (node (lf 141302345474257) (lf 135249863294996) (lf 141302345474257) (lf 141302345474257)) (node (lf 17249067233) (lf 9445624786226239815748) (lf 17249067233) (lf 17249067233))))) (node (node (node (node (lf 1409392645) (lf 3195149) (lf 8560262136579375169606) (lf 1409392645)) (node (lf 7046897673) (lf 117658213859356) (lf 7046897673) (lf 7046897673)) (node (lf 125358554259588) (lf 1130512369261789222) (lf 125358554259588) (lf 125358554259588)) (node (lf 7315726437) (lf 9445777882225291624468) (lf 7315726437) (lf 7315726437))) (node (node (lf 112711552966797) (lf 3539285) (lf 112711552966797) (lf 112711552966797)) (node (lf 62125695688749) (lf 105564793733166) (lf 62125695688749) (lf 62125695688749)) (node (lf 16040730823) (lf 1107999867945271376) (lf 16040730823) (lf 16040730823)) (node (lf 130307900154029) (lf 135251742343216) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 47830836371475) (lf 117657945423896) (lf 47830836371475) (lf 47830836371475)) (node (lf 93694038668630720082395158) (lf 698134917183275016) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 103367511432038939215151174) (lf 8707601867903835865096) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 132507057856689) (lf 7969822192339821985828) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 10478164998020038606868) (lf 116561923440716) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 1548349) (lf 792718756635082774) (lf 1548349) (lf 1548349)) (node (lf 9224371956932425629850) (lf 81373255860236) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 17249001689) (lf 8707800048277673082928) (lf 17249001689) (lf 17249001689)))) (node (node (node (lf 1006706695) (lf 3473693) (lf 8781695132953935151192) (lf 1006706695)) (node (lf 90673421238059478307651620) (lf 105563719991326) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 5436399625) (lf 1130512369932877872) (lf 5436399625) (lf 5436399625)) (node (lf 15369543845) (lf 7231916392896497319958) (lf 15369543845) (lf 15369543845))) (node (node (lf 11745353871) (lf 3162467) (lf 11745353871) (lf 11745353871)) (node (lf 131954281685164) (lf 9371810779537410097204) (lf 131954281685164) (lf 131954281685164)) (node (lf 6510223437) (lf 1130537662727225452) (lf 6510223437) (lf 6510223437)) (node (lf 140203907735787) (lf 130855037943876) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 100615985488007) (lf 94568603549726) (lf 100615985488007) (lf 100615985488007)) (node (lf 9076653869361651925142) (lf 882790748243132424) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 135804116066455) (lf 8707655911099364409352) (lf 135804116066455) (lf 135804116066455)) (node (lf 16577896691) (lf 7674638259462424887334) (lf 16577896691) (lf 16577896691))) (node (node (lf 999886538786652302) (lf 85772107743256) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 4362592303) (lf 11812429872) (lf 4362592303) (lf 4362592303)) (node (lf 6510338135) (lf 9445624755439914237964) (lf 6510338135) (lf 6510338135)) (node (lf 1153056760913526968) (lf 7674728341350577111096) (lf 1153056760913526968) (lf 1153056760913526968)))) (node (node (node (lf 13355901063) (lf 3391789) (lf 13355901063) (lf 13355901063)) (node (lf 8707655931444491223180) (lf 7527082324569524437036) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 1486246156249423882) (lf 1130522266074546232) (lf 1486246156249423882) (lf 1486246156249423882)) (node (lf 16040911047) (lf 8560226081394077073430) (lf 16040911047) (lf 16040911047))) (node (node (lf 29139004465157) (lf 3178869) (lf 29139004465157) (lf 29139004465157)) (node (lf 31339638464533) (lf 116560447045686) (lf 31339638464533) (lf 31339638464533)) (node (lf 16309182611) (lf 8559955857719852957704) (lf 16309182611) (lf 16309182611)) (node (lf 9372026984762366017710) (lf 140751448047696) (lf 9372026984762366017710) (lf 9372026984762366017710))) (node (node (lf 48932092846103) (lf 117659287601196) (lf 48932092846103) (lf 48932092846103)) (node (lf 101717107974297) (lf 1153006725885853704) (lf 101717107974297) (lf 101717107974297)) (node (lf 5973385241) (lf 8560172030501967134728) (lf 5973385241) (lf 5973385241)) (node (lf 16443547861) (lf 9002983976757023670310) (lf 16443547861) (lf 16443547861))) (node (node (lf 125356406513796) (lf 7896026202248525037592) (lf 125356406513796) (lf 125356406513796)) (node (lf 12819226783) (lf 15838961772) (lf 12819226783) (lf 12819226783)) (node (lf 1843297) (lf 8707538824106122330132) (lf 1843297) (lf 1843297)) (node (lf 9445881521099734106334) (lf 8560262128882793775160) (lf 9445881521099734106334) (lf 9445881521099734106334)))) (node (node (node (lf 13624270987) (lf 3440961) (lf 13624270987) (lf 13624270987)) (node (lf 105015240155279) (lf 9371900847131911159852) (lf 105015240155279) (lf 105015240155279)) (node (lf 130306155323589) (lf 1130534361507938372) (lf 130306155323589) (lf 130306155323589)) (node (lf 16040960235) (lf 101166210285606) (lf 16040960235) (lf 16040960235))) (node (node (lf 99516339626117) (lf 3383707) (lf 99516339626117) (lf 99516339626117)) (node (lf 134702322458773) (lf 131954281152576) (lf 134702322458773) (lf 134702322458773)) (node (lf 134704738771141) (lf 101164197019656) (lf 134704738771141) (lf 134704738771141)) (node (lf 70926084153393) (lf 6494001601647080685604) (lf 70926084153393) (lf 70926084153393))) (node (node (lf 119307280490633) (lf 116560312827956) (lf 119307280490633) (lf 119307280490633)) (node (lf 1564861) (lf 1098963530625744908) (lf 1564861) (lf 1564861)) (node (lf 761883) (lf 9445669789237164769288) (lf 761883) (lf 761883)) (node (lf 16577880247) (lf 8560172052492199690288) (lf 16577880247) (lf 16577880247))) (node (node (lf 7046750245) (lf 86871887822876) (lf 7046750245) (lf 7046750245)) (node (lf 1153027620231151800) (lf 1130522264732368932) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 1153045214564942040) (lf 7231952420594004721684) (lf 1153045214564942040) (lf 1153045214564942040)) (node (lf 17248952545) (lf 9076734940747651481668) (lf 17248952545) (lf 17248952545)))))) (node (node (node (node (node (lf 1138821) (lf 3187075) (lf 9076770969544670511172) (lf 1138821)) (node (lf 7046897703) (lf 9371729701549977747484) (lf 7046897703) (lf 7046897703)) (node (lf 5704884293) (lf 1130537657895387172) (lf 5704884293) (lf 5704884293)) (node (lf 942181) (lf 7674728321559367811092) (lf 942181) (lf 942181))) (node (node (lf 24740957888517) (lf 3227973) (lf 24740957888517) (lf 24740957888517)) (node (lf 105015105872015) (lf 139649520484396) (lf 105015105872015) (lf 105015105872015)) (node (lf 130305886822541) (lf 1130517868967493702) (lf 130305886822541) (lf 130305886822541)) (node (lf 1941613) (lf 127554489745446) (lf 1941613) (lf 1941613))) (node (node (lf 7822122132367603810436) (lf 3539327) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 9002857884217955877012) (lf 131955086458956) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 9003002018649834406084) (lf 127552476479496) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 141303419363565) (lf 9445480653445977653284) (lf 141303419363565) (lf 141303419363565))) (node (node (lf 7969822186296669536392) (lf 112162400469046) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 1564851) (lf 747682760227078164) (lf 1564851) (lf 1564851)) (node (lf 2056413) (lf 8707908112678497615880) (lf 2056413) (lf 2056413)) (node (lf 16577781943) (lf 9445615768031868780592) (lf 16577781943) (lf 16577781943)))) (node (node (node (lf 9463472261) (lf 3326223) (lf 9445795924111591833670) (lf 9463472261)) (node (lf 15772000427) (lf 8855211861385427648542) (lf 15772000427) (lf 15772000427)) (node (lf 1468229559387742214) (lf 1130531060959739942) (lf 1468229559387742214) (lf 1468229559387742214)) (node (lf 7852564517) (lf 108861718052886) (lf 7852564517) (lf 7852564517))) (node (node (lf 918828892453707908) (lf 3277145) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 7583703085) (lf 131953073193006) (lf 7583703085) (lf 7583703085)) (node (lf 13624729743) (lf 1130533263338471512) (lf 13624729743) (lf 13624729743)) (node (lf 1080994218402152652) (lf 118759604551736) (lf 1080994218402152652) (lf 1080994218402152652))) (node (node (lf 100615582834835) (lf 94568469331996) (lf 100615582834835) (lf 100615582834835)) (node (lf 101717107957911) (lf 1130485978969063432) (lf 101717107957911) (lf 101717107957911)) (node (lf 135804250415315) (lf 7674593206973476683784) (lf 135804250415315) (lf 135804250415315)) (node (lf 141303419314353) (lf 9445615761434799013924) (lf 141303419314353) (lf 141303419314353))) (node (node (lf 846763051944411276) (lf 131955623329876) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 4094074909) (lf 1130517865746268182) (lf 4094074909) (lf 4094074909)) (node (lf 6241820749) (lf 101164465455116) (lf 6241820749) (lf 6241820749)) (node (lf 17248985321) (lf 9002983982254581809200) (lf 17248985321) (lf 17248985321)))) (node (node (node (lf 2617434119) (lf 3440927) (lf 8781713156148537688168) (lf 2617434119)) (node (lf 95119232770189) (lf 116558836432926) (lf 95119232770189) (lf 95119232770189)) (node (lf 7047094341) (lf 1130531061630828592) (lf 7047094341) (lf 7047094341)) (node (lf 7986864231) (lf 7305793441184017317910) (lf 7986864231) (lf 7986864231))) (node (node (lf 12013707411) (lf 3244397) (lf 12013707411) (lf 12013707411)) (node (lf 11289920813158069854226) (lf 8855401024664405458996) (lf 11289920813158069854226) (lf 11289920813158069854226)) (node (lf 16174948557) (lf 7969624018563054534664) (lf 16174948557) (lf 16174948557)) (node (lf 132507192058031) (lf 118760544075846) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 7895918115861830975622) (lf 112160789856286) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 35737953558581) (lf 1130517864806744072) (lf 35737953558581) (lf 35737953558581)) (node (lf 9076798002144061472918) (lf 7231952413996934955016) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 16309182643) (lf 7231952430489609371686) (lf 16309182643) (lf 16309182643))) (node (node (lf 3557138469) (lf 7895981166252251250712) (lf 3557138469) (lf 3557138469)) (node (lf 8523341879) (lf 13154607172) (lf 8523341879) (lf 8523341879)) (node (lf 8523603999) (lf 101164599672846) (lf 8523603999) (lf 8523603999)) (node (lf 1040507) (lf 9002893914660080746552) (lf 1040507) (lf 1040507)))) (node (node (node (lf 83572078723204) (lf 3424565) (lf 83572078723204) (lf 83572078723204)) (node (lf 26941189316623) (lf 7084369473998944649260) (lf 26941189316623) (lf 26941189316623)) (node (lf 1663115) (lf 1130538758749208632) (lf 1663115) (lf 1663115)) (node (lf 9076870068535266164902) (lf 91270471270436) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 99516071190675) (lf 3211639) (lf 99516071190675) (lf 99516071190675)) (node (lf 93091568025198314593337364) (lf 131953610063926) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 64327403610133) (lf 82472499068936) (lf 64327403610133) (lf 64327403610133)) (node (lf 62129856946225) (lf 135254426697816) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 10330428896601853558792) (lf 100067235512366) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 106115288703129) (lf 1130493675819008012) (lf 106115288703129) (lf 106115288703129)) (node (lf 119311441764505) (lf 7674737322161552801800) (lf 119311441764505) (lf 119311441764505)) (node (lf 2023543) (lf 7231952435987167510576) (lf 2023543) (lf 2023543))) (node (node (lf 100617059360903) (lf 105563317338136) (lf 100617059360903) (lf 100617059360903)) (node (lf 70922862534705) (lf 17181139072) (lf 70922862534705) (lf 70922862534705)) (node (lf 12987084341976450695256) (lf 107762072190996) (lf 12987084341976450695256) (lf 12987084341976450695256)) (node (lf 2105473) (lf 9445804923614265196600) (lf 2105473) (lf 2105473))))) (node (node (node (node (lf 1204363) (lf 3318163) (lf 9445777908613570691140) (lf 1204363)) (node (lf 7046832165) (lf 105563585773596) (lf 7046832165) (lf 7046832165)) (node (lf 125908377247941) (lf 1153059504323035172) (lf 125908377247941) (lf 125908377247941)) (node (lf 1925349) (lf 7969885233938512265236) (lf 1925349) (lf 1925349))) (node (node (lf 9887797121270128132100) (lf 3260743) (lf 9887797121270128132100) (lf 9887797121270128132100)) (node (lf 8781442908838841073806) (lf 7084369475098456277038) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 8707854109071898132620) (lf 1130531063107223622) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 59930162339885) (lf 107763951239216) (lf 59930162339885) (lf 59930162339885))) (node (node (lf 7822230220957885309060) (lf 94568200896536) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 31339772698647) (lf 131955623329876) (lf 31339772698647) (lf 31339772698647)) (node (lf 9003002017000365523092) (lf 135249057988616) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 132507192074449) (lf 7969786163542802956324) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 253979) (lf 1490998) (lf 253979) (lf 253979)) (node (lf 1466539) (lf 936833944576983060) (lf 1466539) (lf 1466539)) (node (lf 2056415) (lf 9445777875628221857800) (lf 2056415) (lf 2056415)) (node (lf 140204310192311) (lf 8707755012281399296048) (lf 140204310192311) (lf 140204310192311)))) (node (node (node (lf 10000375941) (lf 3277079) (lf 8560262142076933308496) (lf 10000375941)) (node (lf 1417261) (lf 95668115193886) (lf 1417261) (lf 1417261)) (node (lf 126458200121478) (lf 1130537658029604902) (lf 126458200121478) (lf 126458200121478)) (node (lf 15638241477) (lf 129752439291926) (lf 15638241477) (lf 15638241477))) (node (node (lf 1215997189164187654) (lf 3375457) (lf 1215997189164187654) (lf 1215997189164187654)) (node (lf 132503030849709) (lf 7896026217641687826484) (lf 132503030849709) (lf 132503030849709)) (node (lf 1071978771065159878) (lf 1153059507812696152) (lf 1071978771065159878) (lf 1071978771065159878)) (node (lf 1067481769849749676) (lf 135252279214136) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 118208171548823) (lf 105563585773596) (lf 118208171548823) (lf 118208171548823)) (node (lf 100617327796375) (lf 1130493675550572552) (lf 100617327796375) (lf 100617327796375)) (node (lf 135804250415303) (lf 9445480638052814864392) (lf 135804250415303) (lf 135804250415303)) (node (lf 9445818464107210014896) (lf 8707836070477622345764) (lf 9445818464107210014896) (lf 9445818464107210014896))) (node (node (lf 8117414155484147122316) (lf 139652339056726) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 12953559197) (lf 1130533258909286422) (lf 12953559197) (lf 12953559197)) (node (lf 15101305037) (lf 135249326424076) (lf 15101305037) (lf 15101305037)) (node (lf 16443580601) (lf 9445777897618454413360) (lf 16443580601) (lf 16443580601)))) (node (node (node (lf 10134560903) (lf 3195173) (lf 9445831971600308535400) (lf 10134560903)) (node (lf 130304007577765) (lf 131951999451166) (lf 130304007577765) (lf 130304007577765)) (node (lf 7046995977) (lf 1107982275759226928) (lf 7046995977) (lf 7046995977)) (node (lf 7986798631) (lf 8707745990788493377558) (lf 7986798631) (lf 7986798631))) (node (node (lf 7748434236364146507923) (lf 3162479) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 12282388627) (lf 139650057355316) (lf 12282388627) (lf 12282388627)) (node (lf 1728595) (lf 6493893499862860808200) (lf 1728595) (lf 1728595)) (node (lf 17114718443) (lf 135253218738246) (lf 17114718443) (lf 17114718443))) (node (node (lf 7896026205551422750854) (lf 1294366) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 35737953558553) (lf 1130531058946473992) (lf 35737953558553) (lf 35737953558553)) (node (lf 5973401685) (lf 8560117987306438590472) (lf 5973401685) (lf 5973401685)) (node (lf 1675403390463279156) (lf 8781532975879558823974) (lf 1675403390463279156) (lf 1675403390463279156))) (node (node (lf 99517413499013) (lf 95667712540696) (lf 99517413499013) (lf 99517413499013)) (node (lf 12953575607) (lf 13959299099) (lf 12953575607) (lf 12953575607)) (node (lf 15101321375) (lf 8560117990604973473806) (lf 15101321375) (lf 15101321375)) (node (lf 2089087) (lf 8560181064089500958776) (lf 2089087) (lf 2089087)))) (node (node (node (lf 10201669766) (lf 3359035) (lf 10201669766) (lf 10201669766)) (node (lf 91276186993368266130636814) (lf 7896071249239915102252) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 59928820162573) (lf 1130517868833275972) (lf 59928820162573) (lf 59928820162573)) (node (lf 925801) (lf 108862657576996) (lf 925801) (lf 925801))) (node (node (lf 117110136283283) (lf 3309943) (lf 117110136283283) (lf 117110136283283)) (node (lf 134702322573477) (lf 7896161332227578953792) (lf 134702322573477) (lf 134702322573477)) (node (lf 102762974726248130400632852) (lf 7674521149379438624776) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 62129856716849) (lf 135255500439656) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 84122774184073) (lf 117659421818926) (lf 84122774184073) (lf 84122774184073)) (node (lf 864792845495992472) (lf 882790748511567884) (lf 864792845495992472) (lf 864792845495992472)) (node (lf 15101272277) (lf 9076689871766028861448) (lf 15101272277) (lf 15101272277)) (node (lf 13798732086116386390102) (lf 8560118009296671146032) (lf 13798732086116386390102) (lf 13798732086116386390102))) (node (node (lf 126456052433063) (lf 116558433779736) (lf 126456052433063) (lf 126456052433063)) (node (lf 11806492703664705601584) (lf 792723704772952100) (lf 11806492703664705601584) (lf 11806492703664705601584)) (node (lf 123710025179345) (lf 127553281785876) (lf 123710025179345) (lf 123710025179345)) (node (lf 70926084087873) (lf 8560181070686570725444) (lf 70926084087873) (lf 70926084087873))))) (node (node (node (node (lf 1409359877) (lf 3482023) (lf 8560226107782356140102) (lf 1409359877)) (node (lf 3825606665) (lf 116558702215196) (lf 3825606665) (lf 3825606665)) (node (lf 125358554316997) (lf 1130504672680280102) (lf 125358554316997) (lf 125358554316997)) (node (lf 1990891) (lf 8560262109091584475156) (lf 1990891) (lf 1990891))) (node (node (lf 95118293049477) (lf 3342667) (lf 95118293049477) (lf 95118293049477)) (node (lf 1450033) (lf 9371765740242601426990) (lf 1450033) (lf 1450033)) (node (lf 16040730827) (lf 1044949473161969744) (lf 16040730827) (lf 16040730827)) (node (lf 13429734148748914294828) (lf 127555160834096) (lf 13429734148748914294828) (lf 13429734148748914294828))) (node (node (lf 47830836387863) (lf 105563317338136) (lf 47830836387863) (lf 47830836387863)) (node (lf 65424633258023) (lf 139652339056726) (lf 65424633258023) (lf 65424633258023)) (node (lf 48934106488855) (lf 6789140484234552836104) (lf 48934106488855) (lf 48934106488855)) (node (lf 132507191877809) (lf 9445525689442251440164) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 1269899) (lf 131954281152576) (lf 1269899) (lf 1269899)) (node (lf 2056363) (lf 10403102742) (lf 2056363) (lf 2056363)) (node (lf 1728667) (lf 9445831918823750402056) (lf 1728667) (lf 1728667)) (node (lf 16577896665) (lf 9445624775231123537968) (lf 16577896665) (lf 16577896665)))) (node (node (node (lf 13221666949) (lf 3375389) (lf 8707908152260916215888) (lf 13221666949)) (node (lf 59926672416781) (lf 100066161770526) (lf 59926672416781) (lf 59926672416781)) (node (lf 4765294601) (lf 882802294390292528) (lf 4765294601) (lf 4765294601)) (node (lf 15906676901) (lf 140747555733526) (lf 15906676901) (lf 15906676901))) (node (node (lf 96217938911367) (lf 3490145) (lf 96217938911367) (lf 96217938911367)) (node (lf 131953275027628) (lf 7896071253637961613364) (lf 131953275027628) (lf 131953275027628)) (node (lf 1071978771065127054) (lf 1130537662458789992) (lf 1071978771065127054) (lf 1071978771065127054)) (node (lf 69826438324271) (lf 118760409858116) (lf 69826438324271) (lf 69826438324271))) (node (node (lf 100615985488019) (lf 131951865233436) (lf 100615985488019) (lf 100615985488019)) (node (lf 135801968320663) (lf 1130500272620437512) (lf 135801968320663) (lf 135801968320663)) (node (lf 118211661586583) (lf 7674638242969750470664) (lf 118211661586583) (lf 118211661586583)) (node (lf 9445818463007429755056) (lf 9445831934216913190948) (lf 9445818463007429755056) (lf 9445818463007429755056))) (node (node (lf 10551960982613777399822) (lf 2080894) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 864795044384964764) (lf 16845668388) (lf 864795044384964764) (lf 864795044384964764)) (node (lf 14832738461) (lf 9002803818478277361676) (lf 14832738461) (lf 14832738461)) (node (lf 17248755897) (lf 9445831940813982957616) (lf 17248755897) (lf 17248755897)))) (node (node (node (lf 11208351879) (lf 3211559) (lf 11208351879) (lf 11208351879)) (node (lf 130303739076749) (lf 95669054717996) (lf 130303739076749) (lf 130303739076749)) (node (lf 7047159817) (lf 1130511270958104632) (lf 7047159817) (lf 7047159817)) (node (lf 15638257863) (lf 8560181045397803286550) (lf 15638257863) (lf 15638257863))) (node (node (lf 29139004497941) (lf 3375473) (lf 29139004497941) (lf 29139004497941)) (node (lf 31339638579221) (lf 105565330604086) (lf 31339638579221) (lf 31339638579221)) (node (lf 14295916691) (lf 7231790284410349322248) (lf 14295916691) (lf 14295916691)) (node (lf 140203773452463) (lf 129756331606096) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 48929945346069) (lf 105564659515436) (lf 48929945346069) (lf 48929945346069)) (node (lf 3825639449) (lf 1098963530357309448) (lf 3825639449) (lf 3825639449)) (node (lf 5973401625) (lf 7305793433487435923464) (lf 5973401625) (lf 5973401625)) (node (lf 16443662549) (lf 9445669805729839185958) (lf 16443662549) (lf 16443662549))) (node (node (lf 98967590576260) (lf 98966247473176) (lf 98967590576260) (lf 98967590576260)) (node (lf 12819292335) (lf 16846094424) (lf 12819292335) (lf 12819292335)) (node (lf 2089183) (lf 82473304375316) (lf 2089183) (lf 2089183)) (node (lf 115457138711704186097745982) (lf 8560226100085774745656) (lf 115457138711704186097745982) (lf 115457138711704186097745982)))) (node (node (node (lf 9597722763) (lf 3350935) (lf 9597722763) (lf 9597722763)) (node (lf 105015240155303) (lf 7896125292435443646508) (lf 105015240155303) (lf 105015240155303)) (node (lf 130305886871749) (lf 1130531062973005892) (lf 130305886871749) (lf 130305886871749)) (node (lf 1925227) (lf 135250937036836) (lf 1925227) (lf 1925227))) (node (node (lf 99516071190661) (lf 3219847) (lf 99516071190661) (lf 99516071190661)) (node (lf 101716973625493) (lf 117660629778496) (lf 101716973625493) (lf 101716973625493)) (node (lf 134704470319301) (lf 90169080578056) (lf 134704470319301) (lf 134704470319301)) (node (lf 70926084186193) (lf 135255903092846) (lf 70926084186193) (lf 70926084186193))) (node (node (lf 119307280507017) (lf 100067638165556) (lf 119307280507017) (lf 119307280507017)) (node (lf 516139) (lf 1044920335097200652) (lf 516139) (lf 516139)) (node (lf 1008925627905638552) (lf 8707800026287440527368) (lf 1008925627905638552) (lf 1008925627905638552)) (node (lf 13798732086115580952630) (lf 7305793455477668479024) (lf 13798732086115580952630) (lf 13798732086115580952630))) (node (node (lf 3288653861) (lf 131951596797976) (lf 3288653861) (lf 3288653861)) (node (lf 141300197695665) (lf 882795697320525860) (lf 141300197695665) (lf 141300197695665)) (node (lf 141302345441489) (lf 140747421515796) (lf 141302345441489) (lf 141302345441489)) (node (lf 17249067201) (lf 7969930296323065118788) (lf 17249067201) (lf 17249067201))))) (node (node (node (node (lf 4630618117) (lf 3293453) (lf 8707836089169320017990) (lf 4630618117)) (node (lf 1400875) (lf 9371909845535072895004) (lf 1400875) (lf 1400875)) (node (lf 1026937276964839556) (lf 936839992360697894) (lf 1026937276964839556) (lf 1026937276964839556)) (node (lf 7852630117) (lf 90170020102166) (lf 7852630117) (lf 7852630117))) (node (node (lf 774704907278172292) (lf 3359063) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 4362477615) (lf 112161863598126) (lf 4362477615) (lf 4362477615)) (node (lf 14027382927) (lf 1153035864219058256) (lf 14027382927) (lf 14027382927)) (node (lf 132507057823949) (lf 140749300564016) (lf 132507057823949) (lf 132507057823949))) (node (node (lf 47832446984211) (lf 131951596797976) (lf 47832446984211) (lf 47832446984211)) (node (lf 93696104730989123407855654) (lf 698136016694919176) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 103366625961301253300994070) (lf 9445471630853560107016) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 141303419347153) (lf 8560118002699601379364) (lf 141303419347153) (lf 141303419347153))) (node (node (lf 10478164998020038606860) (lf 131955086458956) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 4362575925) (lf 1130500273559961622) (lf 4362575925) (lf 4362575925)) (node (lf 1810525) (lf 7969660049559096819724) (lf 1810525) (lf 1810525)) (node (lf 17249001657) (lf 9076734929752535203888) (lf 17249001657) (lf 17249001657)))) (node (node (node (lf 1543577607) (lf 3490077) (lf 9445777919608686968920) (lf 1543577607)) (node (lf 90673421238059478307651596) (lf 9371810767442782191646) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 7047159879) (lf 936845489918836784) (lf 7047159879) (lf 7047159879)) (node (lf 9003074085041038983332) (lf 7674638250666331865110) (lf 9003074085041038983332) (lf 9003074085041038983332))) (node (node (lf 783713206178758790) (lf 3195235) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 1466419) (lf 7822338320538517733428) (lf 1466419) (lf 1466419)) (node (lf 7583965261) (lf 5460866824533992112136) (lf 7583965261) (lf 7583965261)) (node (lf 16175194347) (lf 134153572876356) (lf 16175194347) (lf 16175194347))) (node (node (lf 118208171532423) (lf 95668115193886) (lf 118208171532423) (lf 118208171532423)) (node (lf 9076626847213796245654) (lf 1130511267736879112) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 9076798002144061571270) (lf 8781442887394336833544) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 16443662547) (lf 7969786164642314584102) (lf 16443662547) (lf 16443662547))) (node (node (lf 999903581552459926) (lf 6420178589958019465240) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 4362592287) (lf 11812167728) (lf 4362592287) (lf 4362592287)) (node (lf 8523620447) (lf 9445705820233207054348) (lf 8523620447) (lf 8523620447)) (node (lf 1153056760913395896) (lf 7969876246530466807864) (lf 1153056760913395896) (lf 1153056760913395896)))) (node (node (node (lf 13356032135) (lf 3457325) (lf 13356032135) (lf 13356032135)) (node (lf 8707709976289488486540) (lf 7822230229749414133804) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 1679563) (lf 1044936279022436408) (lf 1679563) (lf 1679563)) (node (lf 16040911015) (lf 9445669796933746163734) (lf 16040911015) (lf 16040911015))) (node (node (lf 46731190509573) (lf 3228021) (lf 46731190509573) (lf 46731190509573)) (node (lf 64325255864357) (lf 8855401025763917086774) (lf 64325255864357) (lf 64325255864357)) (node (lf 1089988771796639890) (lf 8707529810309797806088) (lf 1089988771796639890) (lf 1089988771796639890)) (node (lf 1974385) (lf 127557845188696) (lf 1974385) (lf 1974385))) (node (node (lf 31337759285257) (lf 131952938975276) (lf 31337759285257) (lf 31337759285257)) (node (lf 12416639157) (lf 1153059502443986952) (lf 12416639157) (lf 12416639157)) (node (lf 6510288921) (lf 8707745983091911983112) (lf 6510288921) (lf 6510288921)) (node (lf 16443547829) (lf 9445705834526858215462) (lf 16443547829) (lf 16443547829))) (node (node (lf 1026919682631049348) (lf 100065759117336) (lf 1026919682631049348) (lf 1026919682631049348)) (node (lf 17114325167) (lf 15973179502) (lf 17114325167) (lf 17114325167)) (node (lf 70925010329681) (lf 9445408587055846572052) (lf 70925010329681) (lf 70925010329681)) (node (lf 9445881521099734106302) (lf 9445705844422462865464) (lf 9445881521099734106302) (lf 9445881521099734106302)))) (node (node (node (lf 7453250302387237781643) (lf 3473729) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 131404458762415) (lf 117659287601196) (lf 131404458762415) (lf 131404458762415)) (node (lf 114912724033677) (lf 1130537660042870852) (lf 114912724033677) (lf 114912724033677)) (node (lf 15906726091) (lf 107763280150566) (lf 15906726091) (lf 15906726091))) (node (node (lf 117108525670533) (lf 3408255) (lf 117108525670533) (lf 117108525670533)) (node (lf 6936804533563976614036) (lf 139650862661696) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 119311307415701) (lf 107761266884616) (lf 119311307415701) (lf 119311307415701)) (node (lf 62129454063665) (lf 6789149506826970382372) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 119309428007049) (lf 131953475846196) (lf 119309428007049) (lf 119309428007049)) (node (lf 1548467) (lf 1044920335231418382) (lf 1548467) (lf 1548467)) (node (lf 104576584825608356753915930) (lf 8560262102494514708488) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 17114783975) (lf 8707746005082144538672) (lf 17114783975) (lf 17114783975))) (node (node (lf 3825606695) (lf 7527046286976412385308) (lf 3825606695) (lf 3825606695)) (node (lf 1153027620231151792) (lf 1044925283906158628) (lf 1153027620231151792) (lf 1153027620231151792)) (node (lf 1153045214564942032) (lf 7305739396888977145876) (lf 1153045214564942032) (lf 1153045214564942032)) (node (lf 17248952513) (lf 9445669822222513602628) (lf 17248952513) (lf 17248952513)))))))
set_option maxRecDepth 524288 in
private def p38342 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x182a407c80f1115239647a88e4a37b0cac0f950d782e2435a3bbc83910891dce115839a8c131ddc3048772a37700dc20e51b98cb243aa8dbc17f00dd46d61f085db220946ce002863909fa10728d8c4ff020d094612882430735151e2c684888a5b185c36e45298a5a14a42ce45458a8a162c2a351af8ace46b62698542a3571cf431c8618a35318e427e9130a34f05dc89251a58cc20d06029842e867f0cfc1c38340a347009c8ae51a182960024034482391d6208a8cfc61510a9467600480050289466e0028146905f235441743098f021e0c0a4430586120dfc1825199831e1f1c2df83cd0faa41a40da51978b5a17242fd50a980be42a28cac12f0baa150a8c9c0f50b6a142a8c8c4c9231f172c2ff518d8c161dbc45f88f711cd462e2eb86c90fb942be1ef90aea3130e7c1d08a62829b05346f281611d4d05360af81651bd905260a6800d029143a63c190e8a30f461c8c48e7504223aa28c4c215043a39aa8c3cd0719fa084c67b518599aa34341718cf6a30700c40eb5181877e170488449d986ae0d241a989d8a2ff117c258517d818a0412358c00f012641f2356c6b10c1e1ab242fc8db10bd45ee25b84af00fa02fa139c22104e5077e31e81dea2f313e42ce517780ee027a0e0c38306fa173c0e05175816600428b9c6b3095d45c61ec83dd03e945be1eb8338a2db03140a3516b8c1a183c36e5169900218028add033205e1b8481841bf8326444c0df485da2b621728b3c63521394596062810aa2c70404181516180ee02fa8afc5d10b39457603b80a2a2b723e447f508d832642342ce515181da45428acc66303e945562c09154a2af172c2fd91558b0a12ba301c5ad0b5e107a0dfc5d9037d180630185810c0121d6483837b110a21d28a9c32112032404435c8f310d545462da83f2a29f096c1318225014142c61ee90b0835b06440d6514d8b9e17ea8a5c0770141452626a8748a28f0894008514587a20fe28a1c85111c32354470514185920e6a89fc17721f944f601b8106a277197c30c5139819a14a426f51378b9612c289ac65f00a207c2899c22305152e4e63282dd1725226e479889aa26300b420e512f8c321f2c3a1859ca13f427c0e6512d877a0faa895c3a307d944a6894912b1d0e07dc73a512b841e080c73351299cd23a5c0fe8e7aa24f16242cd848aa24b013c034512380a612c2890c91d122a0484486511f80be12c288bc7cb222d447622f848aa23709141cd51198b9617ea88bc73f0b394456111807b017d444e0628106814f176c1f087e2814b029400380a6a0f30f6483c5109a212179a888c7c90ba61e3c3f0510f831e0f1408a81b4a21b0f543e487790fee1f82885c5e922130fbc883c8b711722202882c193037d44062e69100a20716842ac85e2a2031f243fd83d50fc543fe2908815108d043e23287cd0bae1b3c3f183890d0904260848009021d100e01584018c760be40ee407188060df4200406f80e2001403750fd809e01ba87dc037083111d603c8475014543e63e487790fc2162c3a450f78bd21f5c87ad067115d426e156909a906723cc41950f387be1f92878c62f082d43be3188674a1db19940f850eb865207ca874c3db0fbd1406297842e89ef13dc280859ca1cf19640f850e580f60a0c05f50e385a20e6a870c5b3091d437e3b087c0a1bb195c21750db85920cea86cc037021543160c890c4a1af03140a547e58f921f9286ac0390021434e269859ca1a318d42418416a19f18d4241841ea19b16cc2ce48cf91ea233a407c80f11c5432e24a849b0a6e1672864c63d0072106a863c8ad11152296452884f91ee213a42ac531085d204e409885480ff065c03f48a791aa229a862c59d070a06ba85bc5af08be1314245484d893e12741484819909a17a440c88ba908742dc42150c38d660a42860c7c903ea197c33187e4a17f198c0f950bd818a051282dc5b120b542ee05e8290a1730ed40d550b791fa22ba85ac0ff01da0042859c0e901f2004261fcc3f093e30ea0d5c5b5035537167498dc5093e3a42858c5d9032602f40e050a38322428a857c7c90bae1b6c3f150ad8cca07d2850c191214120b646a882c918f23ac46350ab8b5e122a854c66503e5227e47e889ea14f20e445848a391f22172450c8b91145205640a88a0a14b228c45c886ca14716dc850c3af0359427e44588ad10a541762db905c8fbf1f243ef509d8cfa1aa246bc8d70e0123ee111828c91af23ec47e88d691b3040c2088510902f205c46c509b875a0fe2832c36720c942661c78294a12f02640d650958446097a849c381051942460fe8e76a11f21ec41cc8f91071423606681bea117134429050898136073c13050878592421611183b10735420e0688168a103133c2ce507f876603cc1f9507d835a06a41d9810aa0f703ec0c55079832604b40df50778c72107283ad05f07e122f648383eb110720644414807900e22f4305486391b6218a430c8fd10c141ce0628010a0e3064c0e0506f89a6142a836c87920d723f44215069920a212e45c884aa0cf23f447d506587560fe2831c3b104b541861f7905f91f623f443c505d8322027482dc3b5035906ae0c880f503550fce0c881aa87e30fcc1b883f08bdb06342d283a3033917ae0c785c1077e06d22bcc5ed0af217aa82cc34f07760fc282bc685072a167282ac465095d) (ReplayFast.packedGroup 6 0x18c40ed515f89a6457a95cc58b0bf54ade3b0850ca56b013c03552b38cb218c4958c1f303e2077443981daa55f18f40ee52ad8e5219d2955c63d03b54aa612681daa54f00ac0eb52a58046030c41691d6902320444498426a54717448e452a18ba214fa94fc05300d54a762ec9104a5370134033529981e6124e1d985b707e51236246858509254a5e3518730a52b447422f8581095d0a26144865f03e923e614488f889f70f6419e44f589f613d2405c5e7101622c286cc0c521b14a4e16482fea523198c0f8528f84561862946c58b0b2612d2945c7610ebe107a944c5910b3612c2943c62b23e11416282841ea50b108425952838c261a9a940c3d307fd49fe2c58508a4fb0f4c46a527b8b5e17e293cc3db0735216642c81e4a4ef20e42f65275864e052a939c5dd100949c62ed9070a4df16bc244526d81de033a404c809015d49ae01692698c5e106a933c58d0bfd0b5e16b806ea4cb014c0365263875e0fca930c3d30375497e1ec81baa4bb12d422f807980f2028292dc2cb019d49660299257804e01aa92ac05100d53ca67948f1f1dfe080c78448238b6e06a216bce7105ae208c73784311cd9208e02990dd1cda111c73a480990462022929c5b30a1249462c9848aa49f16342fd513584f644d2926c5cf0379387e7378e730a2e387a925c635241d49262829076a48f014c922522b80a6437216bc02d05ae18bc20e8573248a014c9158e70a48b00b403552438bb6070a920c62f245b22a425942d79ce20b5c029922c85af39c416b922c91ef118c03f42d7805a23dc738842f234a183420e924102fe0b5a920c573030a14143e0523f8bb206f291bc62b243f1c1433a48f7809e48dc86e921f005200b40048e7111ee05dc0a3814b07b241c42c585810b9e15dc3d6850ea46f487c004804f11b2013c0ba92371cd548f643c83eca4731974217521fa472013c90f8e6a85af39d42288e72846308c416b837a8e7b1f1439e87c2a473013c73891a7246e437491552379cea48e4259923711fa0864734523b8c6a106a91cc8c11cea48de1038e66a46b031446c52338b16164c2585231896248be2338010a45b39d421d8e6ea45739cc21c8e6ea453200403851df900601c28d0c5cf20e1425e3fa8600a0fb16c40d450578b16142a794cf291e2207fc7814f29840e086477e48fd84f623e632f81f091ef23dc79484311e4923de22284391e4523ce3ff807091db172c8bf48db8bb20f84838482d905a000a46cc14702960f6446ac5d920e1234e46986ba9183199421748b980aa468245bc19120f922b63e690569157009c03348a98ca623d244bc6e723bd22562d988d8833b06340ce41b7831e06da442c5b7212d067e0c6819e834306340d0419b831a066a0dac18f036906ce0c781b28fa71f1c3e947d98f8e1f623eac7c70fa91f5e3e387d6908322144204877917222da41ac8b91069204643b8810904f21dc413480d915a2032448c8ad112120964568824903f22b440f487191b62252433c8f310cd202e47c880a86f723e41bd457f91fa15fa434c8fd10d10b1e46a82c690cb2354476481d91ee2072305c8c10c1515fe454857e901722ac2bf445d912e11721bdc87106f50b1e43282c68007202c00148099012000a406c80d000520464088002a39706448e551978ac6465a8cfc05d233d45263e59148a3171f248c5509b87a2426a875c05b21d5215602e8854a44f196487750e580ae439282dc19120b5033e0ca80ce8e931f2c3a447dd8f921f723f0c7c90fc11f8e3e487e2834f06440d341a9832206a20d7c191035d1a163e68684837b064c0de41c38326070a0ddc193037542fe02d90bea3df175c8f751e78cc2479a8dcc05b2371470e02b91c2a2230f6c88840a78f92029a856c05f2159489623f841aa4470e3c1c4833aa4430494008521f82ea01b287ec17521f9098e233859c84bb09741c08262a43b161425a521b8d9a1cc290cc00f013d485e29791a4a10f16042c284b0890f18d4243487387ae421a41fc83f06f622e4439521580a246f242dc87710b5484e2c1853ea42302fc15a9161057601ec3908260a41f117c247520d805a469a879c5d321e5482e028806ca17f0cdc85f52098b261522903c32b240b198c0f752038bb2480622f84ae8d6316dc35851ff89d622c444cc8f9113147f688b859d22f3033426f45038a0645e28fdc05b066e45628fcc0b5002147de19490a8a3eb01e42ce51bd8cc646f28f9c67f0b3947c633e86a6a3df1b6c87951ed8186055c09151eb82f6473a8e0c53b2381471602e91c489eb13d42ce51e9895616728f3c05d0a7a10ba8f2c5b30a15478e01b841d0836140c25b50f78b7e43da8f0c789215123d63888674918b23dc46244b788be1672259c4b30b1a12da475c62509d21d4a410c8f51041234e47588d2a3bf08dc3108471238d477631791baa3b717342ff51bb89fe46ea437c8fd10de0dea8ecc3d50ff20ffa8ebc0c302ae139401180e2906321dc41851d58c5619f438286aaa3a705f48e751d18f120cfa288c16f00d9143628685830a21473e014806ca39b1e242a251cb8b6a06a217ac5930b1a14fa175c2f505d60e6a8e4c45f0969471e33c8690a38b195c42a51c384f2439a243c033090e106a242c48508f216728e0c5350b39140632a8500a37f00bc05048bf8ef21862445c8f7117e)) (q (ReplayFast.packedGroup 6 0x83c105832b08e22ddc5b08b6d0f5e46dc5be850b060e204e27482e314bd0cae3108679032227fc34888c31196233446790c710261aec20681cd0c82191c07081f317160cac5ca544ba89600e40168b2ca8972cf40158bf6a88f0ca48ce544596de10dc5b78b710892127c5b9543598d2127ca1e4b6996d250d4a229446a8931704a045447965a50ec10d81f10cb22ffaa22d43516d250ec106820f03e219645a6543596c616242cd9437005a12441c1839504be2da45bc802d286a510c5fb5435805a083c0fb895908e231d48738c1896d316242cd8197032a4354248943700560e0c1ca825f286a2c741008b6903e2196410d8b76a86b08dca1a944388e22562a1acb3d040230640f88659043631d2600c52f06792de6600943516f130061198237180151060cb8193017d50fe1df83eca87b50f4237846b16dd50f65b9847118d950eea1d81f7041a2cc2a1dcbed04022cb2a1cd439041e080c5f6543997fe07dc6125437832a065c0085435846a2d92a19c66500be4ac2a18c2f903b150be045819ea85b1a6434f8618a85715644b654298c6a18cc28354278baa1e240a08542a84b21ac43e46818f9a1a042ce54238b4a4ca295bc103256d508609c813f0021507e1148290a83b0f642ea814122092be62de85bf15f1506e1ec812d037550662ea812f0379505e2ea812f220950561ec813d0375504e85385e8a823210c2bc540f8c72492420e940d813206baa05c5930b1a150aa04c1b7280f210c2f353db8ace4f6aa02d06720d60f349db81b70d6602a425c52098ba2482425c54038ece04448cc5401898e472251fc5bf0b8228fa9ffc45f09214ff67fc8d75086e405a9fdcf671eda113469853f9886211246a453f78892111c6c753f59ffe359422a900ea7e710ac00845278a4e16729f8c5c90ad217ea9f7c4d10aa213ba9f6c78307b64fae2eb87e0a7bb03cc1824f0587420a6c9ee4d1d9a3a3ccc1048f04a7d318cc35486170ec94f9e2e8842b09710a4e3c085d30fc10a3e1498389051d4f962e881290ada150a9f1c0f523954ec61d993b0a7c31fcc3c0918aa7bf1e048f753dd844208fa9ebc6cb27ad4ee63c793b8a7b703d428453d98b9a1fd49ebc3df0fc54f562d8907ea7a7136c06753d187a20ada9e7c42b22fd4f36014806aa797200498f53c987a20ebc9e2c36d27894f1e1b69396a78b20041fe53c387560d9c1fe53c180ae07b29dfd0a909654ef68f388c106754eee35a93b6a77304d419e53b7879a171c3eb53b58b9a17f29d9c46700fd4ec607981a6a75f18dc0ed452d8c2a14b29d6c0c927571d0c26f48d7853a235a8edc7fb23b5430e05490c2a7530f449d3c36907f94e9631b81d8a7471e0c3f053a183c609ba9cfc3af26594e763ff932ca73716c48c845a78b5a169a9ccc7f7215d4e5e1d783fca72b0f4415883fea727088414e823ea72317343fa85fca70f16c49c3538f88be12229c6c7f30d9643a2406c1e722dd182e406860aa7171a8434d8618a7130f043ea512d86a644b29c3c7fd23214e163fe84c90c014e0e1b69228a66f1ffc99b4521914214828ecc2b323b10fae1a982ab07d54e0635a87d6a6ff0b24181537d8b1a123a9bdc63508394de63b38111067d4dde2d8933ca6eb03ec28553738b62416c1f9802f01224dc60728010a6df21ac423536d8c72106a9b5c65f03dd4da602b8290a6cf172c26485faa6cb419c3eb53638b9a17ea9b0c4d7019d22760fd8f409083210444e535f86da0fe299fc5b1267d4d761ea87f7075a0db41fe535b8c6e07729acc0f306054c761d682ad26394d5e26985409203078c3ea8901063d4d562148618a6a7078c18f535185664d3e3ff934d86da01c29a5c5c90ad617f29a4c56b22314d1e07d8302a68b015c00848d78d6a235a9a1c4df03494c463089310a68316c4400933f8aea4cf62e585fca66316c4998533b8ffe0ffa99cc801266f0da403853358fee0ffa999c05d2179235e46b87d6a663200c8c8532f8b9e41e243ac7c70eda0b0443a532d879e0d8c1fe532b879a1f5483481b6a653035c0ce5327860e4c961c7825aa64704041f95321880e153c803531f8b9215a42fe487590ea1f6298ec3d107fd4c6e2d89262a6331db43ea531590024c5a2d3c5c9262906861d285a7011603840d053178ade16b42fe53158ac617f2450c8a112094c4e01b923aa623185c353530f806a075a986c11126171d9c19e53098c620762850c5b121414c1e2d881aca60b0f3c1b083fca60705bc8b653018c6200ac0ed41a5805e04340c881a50b394bfe31791e2a0e7015483952fd845a0e6a144c05705114bee2ea9104a5f317343f048f980ae23e297bc70f0ce94bd601881daa5e718ec0ec52f18c5e19d2970c63d25c14b6601a92d8a5df175483852ed800a07723a0c74105a54ac631e803925614bae01a863b05fa0772974c03308311a0e31e8039083d08b6341822ca5cf167406484dea5cb09e415b52e38a622302970c039083914ae29585250b394b7e27f90faa5bb18bc91252db80724aca924c037249148960199224a3d3129c8f452d98c624b5e17b81dca5ab118434252d38cae19d2968c2c906794b3e02d92b2a59b09041cd52cb82fe01b2964c02b234d4b1e31d81dca58b0b241eb833ca58716042a152c18c1a076a84ac3b121294afe09480cea57b00ac02892b2a577) (q (ReplayFast.packedGroup 6 0x294c461832b0b36164447c8a9b16ee12c628084b095372ef41f38195032e2e2c1078b6491872a6c1f38bbd032a065c4618c97002200ac5b7c20f1ce1230e1f38195032e2e2c5de83e715362dbc2cd85891902122c1ca838304b22e1c4618c75041e2fda5b7ca7716e632045b7844716ee08cc5ff4b8796ca083c5bb4a9b8b360f9c52985910cb207cc54d84ae96e72dcc1198e7096df307c5b74a9b87160e44915806f15330d9409a945094eb2ed41058bc294b300a40c24a5387ce2ef4195839507060e2c2c48bd1173209645ef8c55051a2e1ca1c862b14ea48ac33a93e127e21c641ff8a99054a296452987ed17cd2a662cd85891536320425e848b1531315663d8c6d19092f7e5cc8bbd287231545de8bb904d22f7a642c4ad179531ee1f38c7b190306540cb802d002131ee5de839507062e6412c832b0b3616442c4848b2872475425a4c6d88422e645de8b8728723156195867d07060e545cc82590c56315260fc23317ed2e660cb819507ce2e2e015801095db0e541c58197032602fc256828c94ef00aca1b43e7973229dc5a283e7177a166c2c884af0962080447c8c1e94ef0cac5c58b9907ce2bb4315859b032a16240cb8c7b18da2cb486a848b14ee2e1a636c3e71732166c2c884af07060e540e2825906562e2c5cc83e715da18ac6364c7b86562e2c5cc83e715da18ac1ca81950706065c21e844918d2435412c8c7b18da324263dc59b0b2245ca636c67d18ab1c143544aed969a325c21e8c8c87cf2e2c5ec8c9b17320cac1f385018c5619f438286650b361624978848b0d4d0f9e64d85910b2e0f9c8fb87b9237a150c86e43e7a89a2e641f387b318da2d245a2844516790f9ea268b990b22166c25a94450b12122c5de838307161f8c1fd8c55168a2d4c59e8b3916ba111423683e716922bb4280944298ab0e2c2c887e318f631b42808c550892316c64f94531939315662a8c851902514e1f387d1133531b66368c710892324a636c44d08a631b2a22d445163951463c4833ca89f1e8c2a1544d977a2e641958c9b07060e540cb819521aa0964a268197032a4354a27820d1ce1513e2298197032a43541068c2d0f722feaa26c8c1032e065400884050cca2c745a9944b046642a4978871927c21e245ae896328871f445ad543d8c560e442cb867d0c321ebc3d187489937489c32b8b990b360e542c8838b032e064ca1e828d017e12d263dcc9b089231eaa1ed2370655489e5c58bbd169a08046124c19842e317a5cccb8b17b230645cc859b0b22489c32b84b8a44f2d8c1954c1987060e5460c825906561c6c5cc838b244e0a34a2054358c564a0c33a54318b36164425c4c6398c632cc4ab829d132d32ce14d82a312bd318e4a98971055225a2616c20d042e2fca60cc32b0c561c6c35486130ce930161af830297330cac33e87091732301431586a898133024220843718e13026634844d191130165c58bd897332e2c5ec865306561c241c1839504b218dc33a4b95968210d459e4b8b977a086c5944b878b3616442574b7d806e45f25bcc67d22752dd6194814f23ee14fa5b8c195032614c40a34b6d8c6a2da623e841a96c71c6c5b0c62b0ce929de38291f094eb166c2c886530cae12ba4e3c6130d5d23360ca838b0722064c0a3814f02f20cea195c32b1779230e236895886570cac5ee481380e6023a195c383072a097ca1b832b11862ca4409802d178e16242cd802d092208dca2148138b36162458e802d005600a42488b7916ca083c5bb8813119a50f43d68b6116de16242cb8b750a12139453a48cd96de12745b887ad08662dd2409cb6116ca2dbc1c185890722165c5be83070a1e204a461cb63065650dc46188cd138e086c21b8c75007227fe1068bfe938f127410d8c8c919b166c2c4848f118608dc1c1839504be2564237821b192d230e10688c300c650ec11b943707060e5412f859b032a16242cb819721aa00d43188491042e2334a18850f040230645c38c2d08e213a453a48cd84023052461c2170656194c11b943707060e5412f81f1119a230c3609226919b194c0f98383072a097c2c8859717e646e48de8b9918121ee45fd85430a32056c1b289c691870e0c1c880350c624c2489d88c30eb20c0a461c3910b2e46f44ff432b87060e5412f859b0b220e2c2c483910b2e22b45b4828d0656083410d821714ee230c6028cb3119a318a53bc3910b2e2d945bb8b6d119b18c432c91bd14ed230e2c4859b286e16442cb88ad072a0e2c5b4828d0656083410d8217119a1244148838304be230c5c5847128692e2e11b89589187230c4aec43718e9230e32482370cf219644ae8bf318aa18c431088970c32230c39c880692bb19641c88597237246f44ae863114ef18644ffd4310e9125762c884210b2e15245fb8b99181211c428d8a76919b0e442cb803917fe25745f9432b872a0e2c5b4828d0b1216442cd8597115a50dc1c8832b119a1014a25820f04162d3459c895d8cb218bc8de86190f5e1d22466c32b163a08dc1c1839504be166c2c4849128862cf2195d43700562de40168383072a097c1c58b69051a2f7c2c885970656512c107820b18ea315490a91b9236e32045d18c710a8614644ae432b872a0e2c5b4943700562de42c4859b005a1244014828d04ca004c1c1825f0656510c5b2432b8dce0e0c2c483910b2e) (ReplayFast.packedGroup 6 0x16242cb87b90f46150c5a48b5b0fc214645b0871b0e0a2d142fc8b530bc21f4458946778962076432c867717de30b43dc8b6117f61c6c2298e708cef08441068c3313ba21343da8676909b0e541c5920726d246f233bc9dd18a6312c8dc8b9d0cb218ac1c88597189e21343d786470fa230ec62687490a361cec313867693bb1964a1e4677a31a19dc30c484d98a60e2c2c887af189e46e45ce8659072a16242cb842100be2e1c3dc8c89287a0cac1488c410a862134019802f187e2e2428c85e10bf2141c58541d9a87630445f781fb1669004e5ee801303b229dc4ee8a75976a07ec5dc49dd8c56093c38e91b114e9076653b81d8905b138c56241d989621c2c5a4838b0b120e442cb8b31105a2c940ec8b2102ae277459c8bed0672061c0fc830f22e62c7ca25850909ca276a4eecb2516422d240ab8b310b220e2c1c885970f46150c1a18b5b063614640c189dc83b312c44168b2516621c2c5a4871d072a16441c583910b2e2dd45f687a30a860d0c5ad831b0a322b7c0ec943715362d4c3f28ae30d6a2a4405d829483b312c401b81d8905b12c44168b5717da2dd601a917296af12c438587a302e22d5c0ec8195032200dc1af810496af16442cb8193217a052402e853e905b12c43858b49070616241c88597164220b458f8bed165a1ebc1838b570a162d062738b3d85c62b1258fc03922e520b625881d9967a12c43858b490866487c5a0401397ba1c2c2588c85038a45cc0098c1f28962d342258b4880272f746428637049e076416a8c5f0e1645cc01c8035006207142588b751716004c58f882d17322dfa58fcba3089a2ea258ec8e10ea520b64168b99194520b64168b99172120b64168b9916ed20b601e8073254a2e6463a40138026512c5a48b21163a2c9458f91d7018601cc021882c990b3214a264b8b80ae2e2a642c70b096230946428ca3223e017c2208c8ca23f1c2c62f84b1184a2dd46428ca30b22165c8de8543088223046464b75832a16442cb819300b642fc5ba4c85842a2ed262fc4b1190a30de88f8c3718bd447e59c91d516993216258870b22e600e45f9cb291732328c2268c748e1712c41c183912886447c5f9863722e6093c01a81d906061eb460a870b1909305660a8b4d1662081c59c4c858b36510c5f99173000a16446424bed97da2cb459881f91671447ea2184b1288a1ee488f54458b3616248b9824f006200e42459444a23f166c2c88c250e1632142c8859b223e3092a22c7090d592dce01b8b72984b3094a228b4c97e72fcca26c4b11651510e2588b290e462fcc31b9173049e00d40ec82bd06d20e0c1c883030f5a2f665e1821d17b13056a21944c97e7513c3dc8a7717db2fcc108820517d92fce60a81fb17e5513e5da821517b1317e62f821517e530de10e8c36984b513c61281fb17fd513e104821517d9513662f82091829511659881fd165925764ae8c8ca88708741028c24a3ab084c10e8b2c986f2d341088bfe977b04d40c24a778e3a29da5c5c197032609e405f42578c6e095c0ed4a778cb22d82258d1d517162ee432c84b114eb1c745b044b197162ee402884b1177a29dc53a4b8b89622f0c0ff81f917152e265c484e5186d47562588bc317b2084c10c8b8b976a489c5de44b18b22165c037817f02ea47545c591bd1902150ca2188c10961510e32c943986ca07ca5c5c06f02ea05fc2c8859728722e2ca27922aa8831e642a15439a3aa01bc0bf924517962f542198bc6a3ab0134028805328722e2e5c591d5244e2ed2a1cc5910b362a6c25c5227805645ca90fc71d0c564b4a8eacbb903fa2f628d8c6130d5145ce12793aea2471ee418150ed8c624ab264ec8a90971326e1ca83830322065c05080a50062096a648c295056d32260ca819700be0042642c8fd096931ee2cd8591032e064c05f8281095d31c62cd81910b12065c052809f00661222385c27900ae23f43854c6d85ee142a62dc5c7036d2f7e330842e8e17166c2c88c6c8e13166c2c887090e162f7c3918c5b04f231b65c384ae98b71c2c5ef871d183e2f645dc8b29009a29dc0fe8bb498ab2ca460fcbd904122ee25efc70b0e122f7a5fbd06d07d92f7e19580590b361644257832b00ae0134594871b16dd2f46622844318751c2e38587230e360cac0028bdf16522f445ec4bdf87ce014c037817f09612f46227821b16da30da5ccc44f08ae31c25c3c05f21d92da643d83e88e172da4384cb870e0a1c24385832b0b3616445cc8b29223e2dba5ccc59b0b22448a5c5cbbd17b2080c5dc4b878e161c141958057009a489a5b9c195032246c25b7cb6f1822086c6124b6f840208246224b698b36164425a4b65842e305254dc6532879294e3158653243d230e41680e28a032e545a644b18a0212c421a844b191114066348c75087e31c2258c4b119190f9e31a802d16d10cae1f3943700560cac54d8bbc896310cc651432b97b212c4195859b072a16441c5862b0e3619d432986590cae0a34a2084b889630cac52988c30a022d942588c9696cb0f9c52985011186197c5de832b03e62d9431b802b03ba08641af8c5a96cb14045b78bbc8a032ef428083e7032a065c008802b1537083c5da45018656294c2cd858907ce320424588c309622ef42808395032a0e0c0cb8c7508da0044015825917fe08cc4ac44b191f2166c2c884b08a03)))) (q (q (ReplayFast.packedGroup 6 0x4df62c0937ca92f1b6ca4b54cb8b3e41faa64c7cd044e0e6aa63c3b103a21d7c18054c58ba25002a61c1bd244304ac91054c1809a01aaa5fc7e70f064faa3c6c09d0f1952f60e8875f060952ee3f990e8a9730ad439954b7824a4d828bac0b922e90de6434886103c60d341bc54b58bae1f8a95ac18b256a06128c9c56709a6464a8fcc0bb23f142160ca82cb2109528605b94a0a967073c07b8304a81b03f4a064dc79b8e4f0473e485f83c639f241ec85f10790de69a9837904dd52c68b0800522b952be130872104b152b61d886a103a20982a55c05b03e152a62ed9078a94f03ac07e8010a94b423c1f75271825a0bc28b1c3b322c54306860805724e1528e1c78381060152860588010a93f4414846814aa93b52241c783812931526e1668748a9330c04181803503b520d641a8880a1f30b343ac90f8a92f0f7ca2d8223017a0bc485f8294a1e71e04879549588ca1a12a49c2cb002152463af87bca91f421416686188f1b16dc0d7478b8f1a1e2aa46c0eb0021522e2c984aea9130a34a3d8290a90f16242cd8c71091d521676a8e7103fa3a0aa3cc3f328f206b2a41d28f0735520601892baa8ff00c48bb547d80ae46f2a3dc05703e551e601780a2a8ef0ecca3ac1ad07e600bc8ae5473a11e0fc2a38c7f316ed51be166839aa7034e04183546d844e1862a35c05b218151a60e8825ca8cf2fdc8875465a0da0fa2966c3b105d24b32a31c00f0295518602881eca8bf0ae474f545d85d20e6aa2dc5db07c21f92a2cc101035d515e36b86188f171e2c30c4c8d8b6a3232a2ac7832315514e3f990aea8a3089c96a544f8f0647baa26c88307d9512e1da809d04bd511636892d4a8870f641cd543d80624aa292fc3b324bd50ee09085c5036950c61d88101013a06baa17c0fb0a19503e02e8010a7cb0d641f853db8c324ee63c381e906754e061c78260a6eb0974130822305751e1e3be87870c314dce0f18f48a6d31afc362861889f70b2427d535987660fca9a2c5d109691b1e1d882af03a2088c12d46c18d821b1c30c48d78796235a87bc7c721ed1ac600386b0980b1d846024c4d8c723132644c3cb270130ee22f8c3a973b16f45ce4b0b99122c2a995c3db27714ca626d93e4972b134c9ed4adf95be2e52991c5c726554c661d99358a6070e9c99452f18c5e4ab293ac0cb24e94b8e1d4911e98eb171c63a4c69878e31a2627c5cb189d2fee2e58bfa96cb175c5b24b618b5e2d825b8c05d16e14aae32b92f0a54b013c981525f8b6a4c8a925c63103b9490e02e92e2a46f0f4c8d051d78dce192413586790d7522160c88884988b0ebc0d542f18bb23112063c2f1018d141631c8504a3ab00e495548c180be23020efc03903bd45c61e6906b20ce45c28d8c3d3282d45c62e38c75036a1d9c0888542a277168c26085e8a23f16aca1750ffa192121c12c4c8d87e606b403b90b4990b03fc0d74c05859204046024c75879a1f52634c5c32631317e3be87872859314e2e683db0fc1313e22f84c50969313620b85b7281d312e2e3906b20ce06d418987d4988b0f7405e81c29883198429a842e987f1fb42df85e69877492c2454c33876a4dca616c2cb16e9307e08a85ea98331e0c19e4c118b7a16942f34c098d961fcc0534bff8282497a5fdc5af098a17e25f7d0ff03692f461a683f097730ecc0d548c380e600744614bb58b8a045c0da4bab8aaa15e25d4c5e7174743d43ea4b9d8a9a422a5ccc5db07c21f825c8c76126e92e2688385e896ff04b41ec833896ef1b240534b75851a0a4403b934496df0ec4992830096cb1b543bf87dc96c3117c262848e96b71e043df4b578f021f725a9c05722b12c9659284b4967300dc281937a96631b3c30c4b2d898e483a592d16100b212ba590c3df0d961f7a45fc77f117d120e1f085db014e1f8436188be88ef0f84921432588ee120c2ce4323864a0dd41914741a2e24412063c0c70e81141601b8504962748ac25bc5d10c5e44c493585b309a612da585c62f0836017c20e90dd15db16cc22f915e95c7014433192b0808306540cb804095bf110c2278c68919b01748f388cc95370174466c531119927fe02a814e93bb0164576469b8c561a9a33bc67712260364495467781c2036c48544b18cae2d8a020c0310021005623e90c880272f7400984b1289a2dbc02082570656017c258944d0082095c1958b6f00ae0052020c041188a08545f74041843627fa00ad44d0b36164425c867d09620e442cb8b6f0cbe19dc875869b043608346468b7f17562ffc020863704ae0cac5bb8005002a01cc89d81dd05ee0be45c887490186481c13288088d3712c45e846778cee087410d8c328cef306462244b18d36195491b867704ae0cac2588b291536277402b805f28612a6e3d1869b8d3612c433b825716520cac02d89dd15360cac02e859b0b22015425c4a9186be0dac0a4469b8d3619dc3158257065600140ee84b1165219644ee82f925b2195c2c485970f72142c9bd8c088d3719dc12b832b000a4aec31581dd0722165c54882f90d352a46315867704ae0cac00281dd09622ca41ca838b0722165c19e89dd00ae07bc148867d0c321d643a449dd93ba2d9460849dd84020814619469b8e92186434d8b6084af00c412b46778962076432c8677166a2cb41058b39237212c41058b390f6a2d7459285910716) (q (ReplayFast.packedGroup 6 0xfea56ac867108d2ae655c8ab106a62b5255cc349069a2ae2b10c3d1055a0feab0fc75d0c3158761a48f4cab3356647544755806200bc17f47518eee4b8a303c7550c0e1d42a2bc6d128ad54b6b0a952d0145586e33f84b8ac3300140835617860600d418056158016001405156138b8e0f340da4c4b879a312ab08c02724a9316e1e68c5aac1f16cc24885930a1d58361d99608ac1757cc01582feac1303cc97a93b0ac0f0fb483695149a2b345414a56058d9a5002b01c2071a5d58068f39558abff08a404988f6abfb0eec1f455fb8c6218b4182550d8ba25432afcc6b301520a3a9dfd3bf051d075607e81d50609568e33895a2a89b51343eb55f784524ecaa0fd1f9283d051626d8144abeb11948af431da6de0c72af9c2ff2ba2076aaf8c6370d5157be3b687d8abdb0b243af875927b51dce3e687728db31b4c36c8618abd757948bb55e9827a04dc008541f851e507c0f38010abcf16ccadf4319878e171c63a8319036951be3e5946eabcb00bc0188304ab27564c14850d38b66434aaf1cd0719f207f467b422d8b0a119ca3c407b80f608b2a06c5b707665032af0c4db0b391a5e2ec8696abbf0e841f755dd8ba25562aedc8472bb320cc0b4548da4be0ecc0c885b725322214358948d26b14d5625a84b308ca4d52aebc34f1d4d54761ec951ca2c71d848b155c78ec216d4ae352f5aba24bd417f4317862e09baaeac0a90d665312986c5c7079a41ac833930caba71c5459253a387b64e8aae8c2ff0c760c0aae7c7670a91573623384b8a9c31764a7055cb876603f41828031034d572602e814aaa83117c26384b50d7e5502a21c2c9288555ee2e285512af5571e08095be907b0c0431b949882cf211c4198166847f20f411f54558fce5152ae2c1e10675570e02a8144ab8303bc18147f987aa1fe2adfc56520dd56f61ea87f7278556ee8b0800522ed56e61e99070ab6f16cc24455b58ebe1d649b455b38bb25002ad8c5d920f108ee41e823aab5f084c7a055adaaa60cf2ad5c72320a9344e6918d13042634aaaa0c4c7096a1b1430c942d0c7212226e3d5411d52371c1048cfcab5316542c385088ff31fe4a5a55a7aa8233f473e82091d5156960c581810ada053aad1c6630f79568684783ecab3f133476e559b89a22fbe2e28beeaa4f16a4acd4f11a2c200148a54efd804e549a68ad0a9097104ae095923e913b3454788889d1a75345668a8209042a3bf2acec5a90746566e06c819cab3307f473e5597a7661b6400881eb0529565602680510515564e36c81f305155646098880caad30ec417495689a2b34540fe8d20aa3f0ec40e7951eaa670ec40e79532ab1f0f4c1fe558da9921b72ac5c58d2b13024403f5587842e086c1008f4aab0b016c91f55838ce21f0aac0c4d90ef61d64a4d557fa71655f6a4a8618aaf713445f754db879a171ca6d93b6aaf315b42a25577886a359a47dc3cd11f555d62568544aae734bc6a282031b1d55c61648338aadf160c0d7556d880e33faab5c15719c955a6124839aaacf1764ab2d10500aa41c2ab1c3b101fa025c0d35561a2ea06eaaadd55b167608645a7555f8b02161425c555da45e12e2aadcb37186a0874623555988be12e2609cc351826081459b5557a22a458412f5555843a3a5aa83d5071a5d522e2e8948aa86316d4a184bd997b22ca2aa9c66300ae07c2aa8c8ff18d15536026954d00cd553e026806b2a9b001c05f554b8fee0ff2aa4c4df0b39230e27388c2aa8f175c5b28b310fc555162e283cd18d20484a6d5543aa8608441028e66aa8733e40fc8cf6aa83550410382051a0d5506743821d19f10bb6176839aaa7721a441b4b7f825a54ec5bf553f9e9a34bc1088f06a9db176488294ed20e154f61098e66aa770cf433181f100ae06eaa9cc1e306a2348aa9bc2c90f060ceaa9ac56d031154ce0138258a0d3015488a48fb84460a2c47d80a90d6641a462d553183a22dbaa97d36b240a1f7aa96c009029554ae148828b0cbe54a602881f2aa4f002c050515980a24562834d069276d523e1ef948eaa4b1e0c5cc552389c63f22a90c40509d942ee11190ba8d8f1a8436350bb87ba42eaa8fc09704b1422e2a8908aaa3b1e240a0833caa37045419054598b6a5162a8cc6c92975545e0888342a9f317441ed878f29f154269b59508aa2b171c8875513a40e4dac85681ed2782544602d9208aa1f02742db920eaa1b48cc2a0550ba40a42b40f6805b0a89542685693c10965541e68f81fd1b1d53d616494c710e61f2ca7a550587760d3c1f6550382960b2c06282feaa030b2c18054ff80de3442a7ec38f060d53ee3c787e4a9f31b243f250bb8d9a42eaa7bc76718e953861c382cb0d2f45d483846938d665382302c6970c0a1a4aa7ac2c910e60f5c3e693daa9e7174446054f18ec20c12a77c76101f60c1232dc65b0f21523e36b86d1291d53b60929174a9d70d341f44483814e1af424154e984565252a45d48b0a8143061f085db2181539e1c48260a9cb1d9c8c554b58d9252d2a71c5d7280153860549400a9bf013402a8182a89b513448354dda1521512616c387071e30b2a6dd06903694c3663a930d0369535e2ec86cd29ad536643d83eea9af02f4a0054d5855e088c1ef86cb1642522433188faa9a71b2c05350c3a76e430c62d54d1825e0bc2a67cbe717d621caa66c1110679) (ReplayFast.packedGroup 6 0x20640d9573f9d2e3a4c22a8cfaa4db0b2c936573d8b6644748f4841109ae0042b9dc5c1036e41ac43c88af07da5cea95fc2cb257d5cee2f49739897a2baa4e3c60d138d5cde68282011d095cd61df83eeae67097412d914f071e1d524b7c967287625bab90d0c92e415bd617b96f4ae6316942d18a12ae5f15e445d8883115e41ac05480bf29825cbcb7289451d2e33ec10e83f0ae5f17040db972d877e5cae1e48968ae5324f41528944ae4f168c4d05599ab3239aab92ce95041639cab91d1d52e43142417e8506ad5739a4b558e96817f001c00280beae3f12f44d0571d8bae516c1f091e722095c6e0948184ae33062c0c480e7029d5c5e2d285a1142d5c567ee8d4d04123d22b89c83925c55c4676f8d0504123a12993c3b1264d09261d88249039e5bc2b87c635082d5c3673d8e6903f633eab85cc9b06553c461d8825d04b6088c788570987465c1e1d08a00ae0b5b2c8c0893f128e249449e83bd27255c0e0908f1ea8bb014ca03c02b00d549e642181b4a4233b4c75b84471dbd3c7e2e0940703693c0e01594c085e70bcca2e4eff8f920b2493c4d1ba4220ec415a4d1783060bdc0c44d139a363bfc68b81fd042a344a77fcd1b043a081c6894d179a2e082477f4d1b9a363c0c0fc82111a253c0e7a581fb1a9d346e78f8f03040a346ab80c0f701ce45d2796cf2d2e0207f410a8d28ae0334641048f009e5b3cb46bf81fb1eb14e061d88033006e4e02b6fd6df12893d0620e848c9a6334c479c8f41043a3482698d7011a76081c6985701841208147b756ff885e185426f56d7adb65b5ab7ec0e701ee47e2a7ed14f04ba096c01794fcadf7015402b9570adb75024b6d56f992d60a6c4ac56f78b462912b66c4d322be12542a056c7ad9a5b1ab7ad0c905f21432b79c5a315d55bc6a49839aaddf21dc2f456c7ad8e25a2b76d6cd07e15bae35184c72a1d5ba602a804d030d5b9ea24940907920f1454756e5927e0a7c4a256e38abe272ab70c29b28555b7e49e829b127d5b762e083bf0bd2210c0db56db854a24f2b6ccd051d2a086c76f56d7928a5124b6ac3c513095b4e1de95df14514d4e1e19352ada3168c2d08b00a81317041df9408ad9f164c25c56cd853e0a944a956cb8742258228ec5bd0a395b2629e95cd2841518e0059462ad8f0a644ab56c5ac5a1ddca1d56c3801a0014086561f8eae587ab60c4b50b3a135436c5393a5c6423caef485da726217464456bf87922ed2138c299044209c2b5ed1d5274a460c24656bb8ae62b56859818a85cb0d8c03841678582035c17296bb03f6059a172c2c1074e035ca8a8ad505c95aee1e681152d750cb61969280ad770c74a8a56b985825992b5bc13103ce0cfab5ad183261e069ab59c0f5035d546e1e2951a972b16d45ca56b18b6a06b2b57c05b03e9570eb5395c2ad5b1ba471652fd801e0b3c97e56a1812e03c40d350d787c25494149814a86670cccb50432d97320ebcac783e10bb64414196956511b6029c0c887c92d420e6c03d8251034e0a4c86b56ab842a33eab54c02b00cd5a9e007800d017d5a960fc8e70ad4742bc15d56a181961d163a282d2a6df0b041e2936ead1f16dc078968e917b22f4634569f8ec24d1a8a9c12122a55a76099804d03111e361da878c990b16d41da809719094a761e9929cad3707f46ba55ef878e57bab4cc3ad2659217e1a4885ead2f17548d6563b87ae58eab07d2f3274a460c0ef930f2c1d4f469e883fc82cf0f1c2e3811502ce06d2b4ac1c71cd159a61e79668ad2709b47a242e7873e0b9ab48c5d122e15a3e04c81a8ad1b0504178568bad121d92030c42b00c15a0e3bd9682ad131dec26c853ead0f1dec3c2938aad0b16d48af56838f0a50b2095d17502560042897c661225d546e423886b2a35599611083a506f54a061d79280a8971a8ca25551b85820d2ca8d55c5899a4d12a39c007001e042a84ec097035d2c6684e867d2cc92c163c485650f7d09be422884906f6218c15f95c504dd2a0e5828a830d1a2c62a12c35528e64c0a18fc2c1077658aca12831ea8cb0d1ca32568187b6175cb3d86cf0fc959fe3c0965cacfb20bc09154bf87b652fa190c34b064120fe160883eacf7175c30c878b0daa1f92b3cd5e906791d1e3a384db05a5581e1e69606acef0b4419d521d8b024872a26c3c12899137626e8748a6431db49905675801e002405050c3a0d6419c86155ef8b8657bab39c73709461cbab38c8392c5959be1aa95a1260559b625181baacd715b43c487c2acd30d8c1fd535f87a64d7ab33c0270141599630686dcacc70254a1056618232454ab2fc2cf067959762b291acac7f58fc43c565b8f1e47bab2cc11702d1595e2b98184a9f70f6ca7d56558cae1862b29c37f067959461be9070ac9f1fdc3f053eb87b61e0c3fb93eaabb3576441d564d8fe65492142c281057101ee142807aac9707841385153878e1db48a98c68ac93079c1455647865e0a2ab22c25b0062492ab21c2d12c831d5c8a4563fa0d6316ab1ec02b03b958ee8359067261a0e3c86156398f1204d48e88b872af158de318825cac6b1a1c2465633827a4ef2b18c1350ba246bab17c75d0f8958b61d385a901c20672b15c3bb07d9430e1e690c2a8770f14a1d5629824a0b4ab13c83903394abe01c92aeac4b20ec43382e4a6df04842e2832126de06d2b11c2b107a2))) (q (ReplayFast.packedGroup 6 0x131c38f96d12aaa5dfc2a5879d0f522dbc0e78287017602d4ba5977c850f02a4aab96e500aa015cb73424983665e4cbb181bf01521fcc3f392972da25554124854b13c2340c10d8ed484935d8c398868700265e4c0df81b3252e5554b6883b10fe65e2c05d80b52b4e461caad828704915d8e0df979303660ec43f987e70e4a19c4339879b0f4e1c643d98b6f039e5e5cb8b978b04465df422f97630b065e56a4d957eaf1702a43f3978b2f295e5e054905d2f2d5e662bb941d2cf34f04ad341bf817202cc05e9793036602a42ee81bf2cf215dca0e93c11b8d59e6bcc879305df461c0e782ef2b4e4f041ec9678af331f0494895a6837f02e405986710f361e9c38c8b6f039e5d2c0df5797ada25e56b6d9786af271edc3da977fadb65b62bb4c1ed2efd5b9e19f96e6aab7556c10b821b18c15d9ebb49766af17131c94b86a308be02fcaab976300b24552698d4a707e5348e6918d30af0f27847694d17839e488468b577d876202d4111909504b600c40505737ae6e3a52babc3a3033d3d061799001086e40726b4c4351ad10bce221844f1fd906ce3ff81b305e61c9c1b5978685e706cc1b587ff01521fcc3f382f30976131c2508725093e1264b688f4128ff5b5cb949554a52b3db469c82111e1d3d061b5977c85e706cc3ff80a90fe61f9c179845f1e821c64a3f92992e2e4a542a59756a52b4a641b5818b031203dc9bd9177252a5d268f387c105fa461aa3fc45f06d6176405e84af20f242b4b638d309e830dac398947f0ce61e9c9ee83052bd603dc7a042f383660dac3ff80a90fe61f9cb6882f30e325d24bc5854b0f525e049d88370af170dac0c580f7275e461aba4c9c706d6176405c9701031615b43d4842f060a415431b86ae85e706cc1b5976b0ffe1cc43d981890316031407b976f23f25b1a0d9c7ff0366131cbc587210e4e0bccbc3547fa5c25d24a3f848c85e7521c3db82b504fa09d413c82f32e215e4676a8e830412340abc7c6652f222302bc5c1b3098e5e4c398978b0ffe177422f95552d8e02ecbca978f2f2e1f043ac9799285a10a4bad5797898e117cbcb9799895e1744bad57978cc25a0c2175795898e117c2bb95810ba212bc214942caf271ffc0d984c708be1c643d9978d2d8e02eca74979322aa5d8c2448033091d5e4e339867121ba5e46ac08618af1f341410b8ea6af1b3a4c67d84531d295e2e0d984c70f6a1edcb6d97899da6341422a8edeaeff5d94b6dc55f1237156448d4e7b8ffe5b1c5c38e8d19f6081473d56d78b825b742f488af280a2bfaa3bc55f13cd447e25e89a293c312f488f41b3ada21ffc05487f30fce51dcb6b84bb0e561c9424f977d2aaa5b6c2a5977f128a27840d981110a8a1e143c4947b2b4d5b6e3f396daaefb02f4ba9d6c72aa95b5ea3b96d10ffe02a43f987e72dae5d4cbbe9787856a5e1613c95a6aefb5554bc195552efa5b6aba9c7ff2ed65b4405487e70e4e1e9c38c87b32ea65b6cbbe97839d4a085c6815781abca4572bbed777054a5dc648b855b13295d4e7468e931d3233ec74a8e9b1d1e0594271846b13d15b5ea3b87ff017a02e415a96c72ee21cc44e381f11a6151deb6887ff01521fcc3f3835f0f3e1ed43db947709761cac24f977d2ea65b5cbbf894513c206cc0888544aeff5b74ba85753868a3a54a4281452ea55df605e977bad8e4f04a4257738aa62472a42ccfb1d2e082473d54778f6e1ed43cf835f068a1ffc3f3977328ee0ad413e827504f25c4462a82f3a90a0bccba7cbdb08ae2caaba2cf2d290b5214b9dc4532bc551de0548731138e51ecbb2977901765cec1d994772ef642f48ce915d034d5ceeb68974f2ea25d14b9d855f077e245abbdc5830b0245542a1842eaef302fcb6393af2d555dce3ff80bd056a5b1cbb95775938e07d2ba9c9e107e2220443b85e90b7e26baabec6710ce61e9c38c9499071e55f2a3ec68700250dc6ba985bf0bce22bc458906b10720dc295fc4db257d278ebba977713c65d542df85e7116220e4971947caeef12f44ac49e3875212f44d189e313255dd625e8930a23f251cbba89a29b8b33ec74b84431b890dc6ba0944918b60dc44d18963223e24eab6dd7532db62514bbac3cd28915dceb9f9771a1e25dbe7478e93089233eabb6cea51daa087468155559d1a555467d576ba192105c87d863906093f767ee8217043235fa7eecd4d04363f72a89c62d0c620c02a3ed6f9132505162e8805728fa544c29f8545017a0512bb4c20104363d62bb3cd29040635faac3d58708315d9674a8e8504063b7abb1c71909125d86317841caebf1684579575d874228a2577d06d2bbd278e2df83c1221127864f189e10aaa2bba4f1c55b0a9a278abadd75b13de1554586575b8ab615344f9575993f2156c5885757aea616fc2f388af20d6316c4a7575592c625d414d899a942316942d185a114214e0601c9380aea72544a04899a837f0ec40599493298e0c0c08384dd037e0e24abf5751921a156c4a449af935e1554491574f9266156c4854ba98b7e2ea2ac3c3b301fa00cc0d34d23ab0e5d3c10182191a455d3eac38d2b03fe353aaa4c2cb2a915d363d58306aa930e4c1669548ae970ecca4994a706055d262db8488ae8f5c24a1f51fba3f614faba2c3a92dc55d06ba0893c8e83198c8fd8740ae8743241825741924a4b8c4a341b38b82) (q (ReplayFast.packedGroup 6 0xec44d790952aae015c69184ab0e2a1c4c383925f0f3e1edc6e395b7081e18641669148a29711c46d550958942051438a89af24be02e405984a90e1a23e469190698ec21c1c38a87130f3e1edc6e395b7081e22549b494932291371eb7a875a985b032408349e183ee083469349af828a1c544d7870d11f2348a4d7c1450e1a0dac3db88f92db65c423adc3b129f912ae3b1875b0c3112860a287150d9a1c343ff88f906e35b1ca424181878243da0a2c18106e21284263872b0e3e051492f977c828b0dc4250872b028a1c9438f83b10956555c02b8d2292972dbc864850c894306041b884ab028a02a43f987e70942497c4d787190d465cc46e38181028a0dc425084ab24be26bc38c90df0ece41ec351973101521fcc3f397872d0e252a4d7c6c704460abc3b0909524365df404d86710f3655fc616914889431ffc0c08371095605143f987e724be128438c87210d465cc44d790df2aa6348a4d7c0a90a962784b9744a1830205141b884a10e4e26bc2d98b2d049a461a4d7c4a10e4e05144d780572b4d26be0c08371028a12ac92f973109421c9c05487f30fce26bc6e3c54b20d126be88a9495017e497c8a594ad0152437caa987871b8d12861b881810ec212ac0a2925f076202a43f987e70e62555c5b786710ce61e6c3d9955b00aa0164a4591550942117c5968b25048e162cbca44a1ae625e1c245c55f2ee50dc62558145030202a43f987e706e212ec263872b09421c9424f84990ffe1d84bc082fd2e6251fa1b8c145135e0dc4393978486e305140c08761095626bc05d80b524be57ac054837108be16cc2458c3b091e104434c9493237e4adc2b9856509fe13c40a4830524da435295bc7190fe61f9c83d90df0ece5e24b41894aa37f0f5c3c3914927b50dc60c0814509561ffc4d780bb0ec2497c05487f30fce5cc41b8854b20f646fc90d90df0ece252c3c489c7256e07cc31b9128a37f1d8433886730f361c64a7491bf256f52741c3837d293146fe16491490c3126be3ff82b5028a06043b084ab24be57ac05f87f30fce26bc22f85b30916123c38c91bf09fe4ebc18251bf815241ec86f87672d06317c4a58b532ec926be3ff80bf237e1c64bbc494b935e4c8c4868555129546fe3988673083645deb63976ea28b0eac8a250ff8eaa45da788c5a5127137164a789ad131e55144db4d17871e0b24a4444ab828a06043b084ab0762345c18083050206538268bc3b1017202cc0e7917529265702255c7ff017a12ac25d872b0e4a02a4b638dc4895706043b0814524be57ac05c80b30bb2064c255845f0b66122c61d84af08225cf4a498385293112ae3ff80b9017a0ad43ff82870ffe19c4b6381f12ede4324b8642fd87665162121c0a1039e4c943aa41458ffe06043f982fd24be02a43f387b50f6e051425d84c70e56128438f849f09325cc4b7a8f112dae5ca4b5541458f6e1ed43cf835f0fe6060417e81450e4243fc1d882af27820f8c68b845f0b6656dc247840f164a090c2c884ab292a51bc33386189a2f0d7c0a281810f6a1edc39090ff055e4f0468b50ff8ec2497c15a827921fe117c2d9889522ee123a87fd7112f221a7eb7a973a828b1edc3da835f03020bf492f8731028a0ec494b96f5225243949e094af21fe02d495b80a0828b1ed439887b706be0dac0c0876105fa510c44a869f0d324ebcb9f96c722525e3c8fc8145237d510e3da87310f6e0d7c0c089c728f60bba8dfca911a37135c93642fd8302497c05980bd0ffe1d841af87b50f6e0bf4263872b0e3e5bd4bbd825d237e4c9a17ec35f017a4f040c087ff0f6e1ed43b080b9016617640c982fd0e420ad41d88d1708be16ccadb8895091e524c12683070a062f6c5958215176d345eb7a8f2d2e3e315668184571da90bf69e08287252e0bbeb7a9128850f5b1cb9f416b80ca05aa0dfc44f1fed06ce0c99442830302a43f987e703661ffc0c087210e4e1cac15781bf050e0bbc17e854b2aaa27fc8c342fd8312062c02a8d1b05fa3152177c0bf2d4e02a43f38d170a961ea41779555ada241a64f0976c9a2f02fc62a875f083a345c22f8489091a16045924d17ae3e5db262ac7c12aa6569a177d50f13fe041c1824287837e06cc0c082af0e4e0ec42ec80b301720bbc83c93c1050e02cc68b8d1285df06040df81b3055e1c9c2ee9799030202cc0df81b3055e1c9cad3955305de1f020dfc1b303020abc39587270e421ffc3f9836b06be1edc9e081bf07c6570c62a89ff1a363cb402c948b2eb5315605487e72da25e1cba7974518aa4b320dfc1b303020abc1af93c10f6e1eac3cf836b0e561c9c39083b10bb202cc05c81bf2a1e0924a4989ff060e444c08380c90a865d6c79649ffa5c20934246424981364e0424641bfa7825c7cbc841818ffe06cc3f381bf06d60924aad90690976131c38f95550a9615b43d481812efa5cba0c0c0f32632060416482cb13fd55561d8818903160154079977d2aad41a60d981bf06d60924aad80a90fe61f9c94b96d120d2152caaa89e12f0541a61b583b10312062c83480f301ee452ca57967985fa1f0485f8d22aab70dac1d887a70e321ecca5981890316015407391f92aad09260df836b036602cc12485d920f202f4b3c42878f5252cca499701060509261b587a70e321ecc68b8b6e837f1ffc0d983b10fce5e4c0df97630492) (ReplayFast.packedGroup 6 0x5d1ca3b4c5586e20dac3da835f028a12cc85497890d3f315434f8cd188be4d14245437186d61ed41b8872b2efd252e67d84411d210dc63ff87b506be0dc4357c6cd0e2a4ada1b8c7ff06d61ed41af81450966487485483710e425e24bc886af08be1224970973a8d5f157c2ac84bd13d10dc625990a9277e0dc2216d0bf0a7d0b2e10a81fb1ea9090e0a286af0762090c38387130d9a1b1435f8715129610b43db87a90f3a15cc2b28b6f05960744919949b0c31252e12187150d5e1c1c389870d0bb2051421687611296437c5b7955522fe421c919972092971d8438a87070e2617643cf84dd112a45fc25295b7081e4da4a70914889bb371cb7a9326885b051412187150d8a1b343869459028a1abc12187070d7e1b14389870d0bb21eac3cf842d22fe48cc9c0949b2dde1862216c7ab028a1abc121871507621c1c38985d9085a0924838923f0712017412f9663247110b60a2824306d61e7c1af87ab0d5e1c1c38685d927025bbc9b482cd2b021374ae481bc84871abc2ec81450bba500412187a90f661edc21687210e5612d42598467129626bc2b296512d0526be9c085772dde5cf2216c6af0762090c3d487b70bb205142ee90bb085a1c7c35084b50966119cb9e894b059615da4a5c5d92966530a216c1450bb21abc12190bb07621ea43db879d0f6650045b781d1085a15cc2b282cb0972164cb41949b135e55fcac2866685974c8cb28941506060e1c16596aa885b05142ec94010d5e090c3d487b716de43240e887b30e621e742ee842d0972164ca4d957f0c82252c6688d25043257aa692cd47086a3522668cd3b1b1a362c6c48cd11b0e35ac39d861f0cf2475c468c88b11a1252e4a5821b043a113c7b3494b9296085c7be84371f19252e7e084371f9d10b61d885d92802064c24a973d0aee51fc2dc9549247e05cc1814243828a1abc2ec940104861c9c39582af09664c8c390842d281e5dac4a58d251b9e087410284531ea934967f08d2b040e349c2238d249a5734ac6c48f5919a13f866a58d4f088e351a6e7c4571e96373c7f08f5984da50aa4a5d715129635fc1038d28929708741028f58885b176425a8593281e1eac3cf836b2702526cb77921126aa5d6a121c1450d5e1764a0083b1085a5c44b97940f0ec2437c38f8b6f1296073c07d810120e248fc1c483d92d92097ca318242ae5f10b435781450bb25c44a00976b2e661c7cb77972f0972164cba189a51fbb3f747d18d39043a3db2ba1d5810a7e1e14abf572f8d5e05142ec9711085a42ecb97573dab0210a4abf56ef8ebe5bbab99d0bb09665cbe9918d22ae231c9433886730f361e9c25a85932e1b526cabf442d828a1abc2ec94010f5610b4a0796f50e3e1d6c993c101264d10b61b587b50f3e0d7c3d586af217605142ec9401085a1c7c9c0970d0972164c29f96d703da016c0de5381a7021062b86c1450d5e42ec991842d0e3e0dac3da87ab2dae5604214957f2ddf074431f557f8c32089cabf56d7aeb64252216c36b0f6a1e7c1af87ab0d5e42ec0a285d9096a12cc398859308ca1a84a4d8619085a5da2b19c3b12e6535a67a08d68a82b0b241ec96332ae145de2df910a9ad3356c6b48d7ea12b5d9c84a46af8bb2051435794152dae1c4c36687150ffe1d843db96ef22fe421c91995c109fe45dab77c5650bb248e402e81bcadaf505435785d9028a50043b085650f661edcb6b84b909665a0c39589af247e5b9e02d8d22adaf50543db87b30d5e15943b081450bb2500446096512d0612d43958d22ad5757240dd56838b261614ae05651935e017491f55eb9a6610d469a55c1ae86143aa0ac6af0bb205143b095c10e1a1c4caf590df2aaa45fc8439233282955562ec9554abd7570438a86c50d9a1c4c38687070d5e1ffc0a285d906be07bcb6395eb22fe1b34b6384a52b6e475444e55ebadea2272ae0c6af0ec21ffc2ec81452802503c39587252b82437caaa84b90b261614a0ad721282957063b085d90f3e5bd48df84b90b26527429f90b1135e48fcb63805b113946feb7a835f21520a3c8df555b8c1a10baa07c5d90ec212d42598467293a040c077940f247d52762c985850a1526be07d80ef11b248fa357c5d9028a26bc38f8707096a500423286af0f6e5272357c145135e1c1c2ec871f096a1194a0084b30e32556c357875f0c6e1f049d791e70375556e0a285d9135e1c1ca00871f096a119425987210e3256e41af86af277e42a431b91bea93b1ea43578637282926be0a285d9293a26baaaad1e7037953f61d4819ca93b56e485882b4a9275bbc4824ba3974617a250fd70907de442c43d85bf0b7a20e42f68a1ea88715644ca5365a6ca22ba4d7d443135e1c943ff90b12ea5522e1528962934b15642a989a4a8ff4c641c39070a88726bc0a2947f0bb25944a21547f8e621b1490d9459a64a348aa21c6730f4e1c34a4c82cd2af9505683893af870e0df41805325a6d650540f85323a15a2ffc46049af8bb20514adc90b1056a05142ec95b9216226bc386835f256f5b1c9b59484935f05142ec95b921621fcc3f394010f6a1edc1b587312d8e12ec4d78e94a4db3adc76f844f1a0946feb63889c935f51dca1583bd135d425669c8fa304123cfa4d7d6c72da251dcb65910b095716fcbac44a1801e00240514145828a1c1c38686cd09521b1435f87150942))))) (q (q (q (ReplayFast.packedGroup 6 0x8b438a872b050e17743f9872109661ffc333879d0f521edc1218727052e152c3f3869f0e0e26bcb98970513311c1e2b28d248d3f5cc415795a704ee42a426e92d10bce044445788b120d620e4ba085eb1331199e143822d0e2a051439584b30ada23043db87272b4d08b6143822d0e0e1c3438986cd0d3e1ffc3db86672a1e5d4a333c69f050e1fcc116824324be1374359854b0fce5b44333469f845a1b34389870d0d660a1c2a58243028a1fcc3f387a90f6e1e744b7869f13c5315627f95b68d3f0b243f984dd0e261c1c359854b0fce1a7c22f95b72292103c9b449e38a9625bc6e285d122fe42b4691496f89ba5cc433349358c72107a34fd7170ccf179c4579067136e4edc4a744dd8b7e17044a8422d850e05142ee869f126a497c116845f098e4d142bb422d850e1ea43db89352b96497c34f81450bba08b4259921d26b20bbe07582ef0aed08b614387a90f6e24d41d995cb24be1ffc34f84dd0a9605143f385dd09761c7c2bc85771176220c11681ad0b0a557c9f389af2e96266449095f706b25bb2116c1450bba1a7c143893524be15dc2e8871f0f521edc1d995cb0f3a1374333822d2c2a12844b784b90a6210a468b833e8ccf15dcac08b6f012207444d7974b2afe482402d866692df17441d9822d1b8e12e249ac2870f6e13740a28935096625bc22f93450eb525be14387a90f3a051449a82430ffe1a7c26e873109661edc2a587e712de0b244f193450a62119419f833d2f1e18dc9d749e3929e5cc42e085e7115e41ac4cc89211efa26b24b7c4dd126a1cc414387a90f3a0514946949b0966090c3ff869f0a961fcc3f38dc508524e2cb988c55277e278a49ac2430ffe1a7c143879d0f6e1ea426e854b028a1f9c2ee84bb098e1c7c2bc9731115e22c4835883912de0b2462a83b12c66073c18189350aca444c4d79208926b03441d88d2b04be02040cd890b126a24bc4928f7d877e2ed2695c38924464b4467dc05b22d931562bc88bb110622c441c88af20d6248449c974113325d1c2f581550bd925be143854b04861ffc34f87e709761c7c263879d0f6e1ea40a287f31b8a15944b78c55076258cc0e8825f039e5cf41c7920922260c0a62ac579116220e4457906b124224e4ba089992e12307ca93898892df174405295e5014258cc0e8973d2b991a7e14387b709ba05142b6869f09661d6e4608d228d3f0a1c2b685730f3a1edc3d487ff09ba152c12187f30fce12ec263871f2da25dac6e28579115e22c441c82c92632152c34f83b1060603440b9833d0712097c040819b12711a7e34f974113320f5c2e0930d2e120efca4591088d430efc895469fad8e3a5c67d844f1d1d16ee4b7893e89bb1ecc14342efa68a10ac9174287850e13741578715028a1cac2598b870e4e0bbcad344dd85de137438686cd0d8a16ec0c494ab1a4516ee177828709ba1c3438387132f125b6c24587612b022dbc0e8936889bb0bbc14383b1028a13742dd84c70e3e1a7c0c5818901ee03ccb3c914e8d3f0a1c2dd871f098e051426e82ef1fba5b6c245925f21be56043c2963303a255fa2ddc2ef050e051426e84b30e621a847be95811a4913763928a1f251a195c339879b0f4e5c32177c36b0fe6090c14382ef05660abc0a287150e5612942598b870e4e0d7c1f184dd0d3e5b6a26ecbd5259a3cb2252c58f0b3212d2177c36b028a129438982ef24661b143668a1f06be1e7c0f790952542122a252c28705de0514259871f098e287c1b587ab09ba5dfa177c36b05de1c4c2dd84a50d9a1c1c3da82870f562e1c84a96db091613742d9842b091e025483442ef86d61ed42dd82870f560d7c85482ef098e1c7c3ad84dd03a25cf4b6b42efa52e5d9417796da943f1c9438684b28b77497c3da836b2efd0dc62e88540850f1ffc1438371031603cc62a84c7014a41ecbb587250e261cac25d80e701ee062412181450fe61f9c2ee926d0b7234ac2dd85d1026655722ddc1892dce41ec0c580f301ce03dc068971900220b2466880a51422119c9d995f709720e24a1585bb077a17a450f88af2dbe4c34baa4d2b80ba3494008832b27660e5c8654c558ffe3e3438a86cd0e0e1acc62a828706e2062c07980e701ee062483d81450fe61f9c69597171fc2421c85d85d1026648c285dccd12176117c24492e1230d42eea1583bd2e7e5d54b70977721ed3f868f395b50f813e360a284b318aa0a1c1b8818b2e9206227bec4b31a4a3d662e8935498ab05143868c549cf7162cb674dcf80ba10ba6c6c00b000a027a6c5d2790bd11996332861899a32bcc2a68af6850f1ffc668870d0e261b3438a828699a30dc40a28d8b1b1a437c66884c70e565b6424584d30f12371caaf9721230d371e85495a699a30dc46c58d8d0ec20514259921d251a34ac668850b01de040c92f9721014a528c9d993f3091536366c5876106e20514392872709664874946972329464ebc1488e7a9b170dc46c584c70e4a5dacb6d926c9a2f07c485494e907ae345caf69617283d362e1b88d8b2db634aa6c5c14518ab4a343ff83710e4e3154bc6837d07020a44b634d2b9a0a3a9c10e8ede9a4b2304ad34c558f361e9ca4d957c929700cc20d46afa68a10ba1b8c7ff06be1ed435782430ffe0dac1b8925f0f6a0d140a287e718aa12ec263872b2e6246fcb6c894b2e5217042f488bb1106) (q (ReplayFast.packedGroup 6 0xd340fc8b41005249547e98f5e968318bc3d187950f421e6cafd8ab30f122b242a79009208613a470c4a59844613846b0862f0c621e8c3ca87a10f361fac3f789b11aa629649bb806f00c650540c28b411d4d2966037862b0c621e8c3ca830507624f7407b816f04c201ac52c8efc9aa742bc5674b3d9b061fac6a98b3d069a37fc5674d839e4a3c9c1088fda9aa71facb5191e7159e354c032818913f12b3e1a9834d159e3d7457446958f361e843ca87a30c6218bc6b081c90c361a546da87eb1b063c5485789b69aa712746a94f15970e3c4eaa18e6b1cfa07ec67e4d83967a0d4c1ac89811352199c4904b3d967a360c7df84371a99360e7918d82967b3f347dd844d1a911a563cd87a10f2a1e8c30d86310ce618ac31788871ac2072434a82bd05763c2c4d8926d101e1fac8578b10901f18bc318861b101e48c459e802924aa4fcc7e9843303f23f2259ec6310c5e48c4afd850d158a0d4c59e8fc89e17088c315863124b2127491782609b6f00940e648a7914e23842b086070a2648ac815480f9e6240248218fdf004a0b7c6db4695897617743f78db500c61a54266835308d23c6c7989009208600944074db5a77a36d42268d1f1aaa365c01283531b6f181c8a181cc9b6b4d1c6c2488989861fbc2ac90348393358415588870c5e18ac33986310f421e6c1178fd11e160af46b0862f0c5618c430d87a30f2a1e840e48fa51efe3dc4a07843303f234f47c78f4323c248aa0e4c1c9038e1a3411c888927f608446998d41101f10344078606911336d42068db711123e9c786c8e10c0d36d67b38db503f2009c92a8f3a9b6f10cc206888911c2181c7c992591b6d3c2e1558e73057a3c5c7898f0b0dc61bdc2198f151ce212747864f279e4e3cdc2718f309fb74ef46cb84e31b093f463d087950ce618bc4438d61055608bc7e882bd1d293f467e88e8f09c63a6a7e8c22f05793c967928fde9f8f52942f64f5d8592531a7a3d02123ce42a4730830f1ebd29663d187950c624ebc30886550f421e6c2d79391263e2964ab887909e4b548c7f44f19a9264e226fec7ed1635358633989b2910f19cc4d9879b0f421e543d1862f110e35847df8fdf1eba26c43f489b70f0642bc4c78973240a4dca6b0c8870f421e543d1862f1ac201bc49080650abe155c2ae8d83136226b44d485350b5a141a6b0c8870f361e843ca87a30c3618c4339862b0c5e3c944d68781136e35844d884c30fd24c8c34a4d61910e1e6c3d087950f4618c4317926d2632296498f89a9130216c42d78939134203842038dfd1e8e3c64a0a81fb1ac13c962a9854f136249b44d448878f361e843ca87a30c6218bc4438f1b136249b498c89a91302153c1a489ad0f12263a78dc5590aa6157c4d489ad1242199c3c489810692263a443c79b0f4219543ca87a30c1e18c4339862b1e3626c479288871f8e26dc3f492bf20860b7c4c04fc78f06263c1a492bf13013c964d88f310fd226dc857878312e6263c90281e31e013c6e3cd87a10f2a18c43178f1b1e4a3d7693689a9080e2fec4d04f1b8f361e8432a87950f46183c31886730c5607e444393191302296416f8f5c94b342fc52c8188910f0844105806f1242221c1a88dff8f06263a5a0d1e71b0605bc78d8b3d1f8e2d046fe4b3d88663f446ff84e316793c6e78c84331e353f4e7a984331ea1354e6aa8d510dc6354a6dccd33086634d26c1cd4708663522443cd191b0a360494a81f90dc634a46c1827b0db91a567f28fdf1aaa3f6c7e48f210ab21334219802508d23f4c2069259093a221c6dc8fe7118e08e433c8694a91739c46b982111fa951fe11c8a5c9ac3358416f8d46a77b4ef46b24f23889a11047dd82111e4551de1d796b0a8b3164c2c28506a88b563c03883ad056d50ae2d685072847162c2fc541f897a267aa0ad6c3279927d66c6925693db27b42ac89f4a81f085c1088f12a80b431c20653f3a4623d4c0fc8fd2974716fc5d153bf8b66141a9decf2704223f2284fd09f08194d968f088c094b3296492a53479e6208447ef5327801a5862991c44d1f914c661d593af07f94afe9d793c2a4db16b493652b783364aa685385e48a8f16bc2a385f8a4db141c2c585fca4633cac2198f26a45f0e041be8495093e126c68a82950f122302911c3cf06c60fe2908c115078a3c7a837c5ad0ac641ba8b4c57522d147cea1486a70f9a47ca3bbc777036946fe98187771769453e1609660a29358fc1f8512b8552577a85dc2c906ba4d1a380c701102e22d284ac5d920f224b23efc3df0fbd41ee1cf892aa0d30e9c0ce46af8d5e12ca7f0c3cb17513f761af95368d630644358470787461c1a7c6c3af2b1d3cf607494b69b8f08aca224c05876630126e2c3a7284535fe05a95f68da71b4ca744d2b872a004c343838304bd34962e3940490eb0f1c43a4d1780ba4ef2547c3c7151d0bbe1d182ee98ab16fc9b285e6952f0f041de83bb152d29366ad84471afd278e180924905fd26be1d4819e92df20e4bab4707875229c234fc56d085d199e1b594ee85df56840cf428781ce4afa121cd3703f63cf2116c5bf0b8216f452641458bba0514143822d0e2a1c84395921d0cce1ea43db824308be2cb49c793452bca15dc62a840f25520c12121c145045a1c5439582870bba12cc33387a90f6e4874121925f26b2572c1774243828a) (ReplayFast.packedGroup 6 0x234c47444018f9a16641cc858f0b0e00e48ea863d255e360c86492e1045e199489782d50cba11a42708c21182e30c46158401238e30bc464873b16393cae795844f1e6d216e42d81e49e6f51745954f2b97b63c9e3188f229e2b1f2c3e486611e2930068548c01118119963e687cb0cc93c962358b069e471f343e596549e3700c4126915c9e2f1c8c78b4c29818a05cc0a54c219842306c00a8c289e2f1f3412795f09e2b14bc3c84ca5994a110c5a54f0b86362e8277ecefd1696322c21b8c729dfb3bf459f844118d53bf6219844d168537fe62e843f18b136f63c2853e9b6b36d421a843f18e536d6645844b18d5360e3e687cb0c7a18626b0c5f30a55354e31c906e995f1fb49c44ca18ffe0da4b114c9f93661a344d04c0f875e069a024c0490a36109a606c6530e1a19d2372c6e50cf208e43484b5f8b6649442874b4192be0a944cb4b3dabc608541048e6695c70e3cb234acf8fda30fc883962a955b0364aec952691c30eb415983fe914f1ad487b4889877e170488548878f92523a428c3d52c9d1ce62e783d322091c3e08a910f0696576a313c45f21990736314909e8043008431381cc8d0b1434269825d0a0e16049ab425d809e00a428841f387220e2c19c401f83921e5432a87a10f3619d400f800504ba00dc016873926ca07c40f9861b0f0e1c6c387822b25aa1a14a4e90f08e731e6c34a801f04ba00b43d180390a75186e30d8739204210f481a47398882114c80d461b9b0a35f421c8d708a7754fc10288e084bb007c0e486550cea1a543d187950f421e6c12e8a59005200ac39c922b26ca1dec3c4853b26d255fc9aa86190c361c7403786d3017e46c415a461b860a143430d8851167a11148218e191e623d1c16f84e9155921467d0820b1ce11ce630d901b1fea1114810425d803e072432a86750d2a1e843cd87290e7200ac12e93651112082c453425d803e1ce401381c90caa19d4394871b005609743d086950f3621444438888914f3ea47cb84331f0d21460e486550cea1c3c394871b0d2a1e8c3cd922b093e1dec14784950c321a141c4838107f65b1c7a281f91e2d1ce60e486550cea1ca434a87a10f362144567401f8392195433a879b0f42007c4538a590e521e5434a8739159f2b3c5719365167a11347af82011f512cf67a881ff1f0d2b8e7fa844d20412b3e0e486550cea1ca434a879b1ae235140ff93651a5d296652c8d651b0a11146be4a5994b2114c2268ffe94b340242249034914f1e6c3d086550f2a072434a801f0e72229c6c28caf20422c2c1028f5e914f07243cd87a10caa1e5434a801f0e72229c2298a590392106c32a86750d2a1e6c26382171f41296632a86950f364bc480d8ca1161608147ab48a78392107420d85b30caa1a543cd8b5f1ae22c2c69788a725e2487c907880f11c307e468f48a78f362d7c5858d2f0d2a07fc6a247398cea1b7c428841d0836138423488a7087211046cb8d7d25ba2db4978870f1992364c6a28d95046e187c33c8691119223841058d1f2496076c16a83b10ea6097c39c946c914f361421e84c7206921464288d85086e4022428c4330882359200fc7a10f36214400f8ee908663b0a30dc61b201210c481a461b884210e430d4889a4623cc2443c1f904163f4c79f401f8f36007c92c8ed0803f21440e486550cea1e543d0879b253e3fd4810902b1b7a189422284e3003e186c956871b0e1e3e5c8139029112e11c4a0288ca90a3214444481c90836107432a86750d2a1e6c94f925500de3d4c443930103f2229a443c6950f3616cc32a87a10d4607e40ff88a71f2e492c97888869113214434a879b1111229e6078c0d16263caa444d29f24aa3d4c0fc81ff1e56203c7cb48518f362144444843925ba3b72444c7a10f363ba2428c1c9083610742d986550cea1a543d0879b10a22224453871d241d229e3cd87a10d2a21447d48cad195e07fc1058f5f257a3cc2444d2ad24aa3ea40ff8f5e90a310e4428879b193e328434a88a71ce22b8c4448f56914f07e492a8f569113072420d841d0b66195433a86950f421e6c03781ff03f23e84738871d2496221e2478593172121460e4841b0caa131c33a480f849a475237bc24d29011a563cd87a31d61186e7ff84332035151e014929e83930724443899883933584317862b0c621e8c3d0879b055607242a3861b0d2a0d4c1a6835914c629ac4e586670f121e0c53d8a7f150e153c3f58fa88d2b3dd47b38f6d1ee21a5437184331ee612747b4461b8a8e3584155862f0c5618c43d187a104ba186c9fd8f671eda49642198f688c3718ac2a387950c621e8c5b781c91ac20aac317861b0f421e6c1a9834d06b22acc3c4878315922b3c3f58f171f6e3e1c7d4821109c610cc6db85531a8a229c42846959eea3dc437b8f6a8a8f07246b088870c5e18ac33986310c361e8c3ca87a10f360af434a880f1112296459e84bf1362151c4d04b3da9163ef42268d4a94b30d4c1a68a590a8e50ac59e8d830fd62b3c3c1878115b62b8425f854f29152cf65628f5d15b922263f788891b6929665658f5d15c9203e34a81c91ac218bc3d187950f421e6c52c8b3d00524a7c300880f0fde26c259ec50d135129663cd87a11ac21a54444860113611a563cd87a10f2a1e8c31886730c5618bc4438d61057a1a5459e82bb1e1629647928f2706a6))) (q (ReplayFast.packedGroup 6 0x2e1217bcf2305ed2dae5c982df05c62e32354c62b0d5108ce00a823317e22dac11c8c4896cf1964a9446a98e321aa25aad3cd03092d0e5a191f6846b163c2ca8234968750140fe8beb0f3e1edc5b3858f0b2a2d0c6118b55194a08d46454b438b1e165421f844b08ae30745aa823516852d56028806f02ea49145aa8db4983b307460d9247166547de5b38bda9807599443d4235a3ee08d25aac58f0b2a485411ac543118108ce00a823316aa300a119c23504662dea243c015072e0e1412c848721ed501600a8bb696cf1ed45f54b55846e2d9a52ac01516662cbc5aa8b5104d21b9c11a8a54a7f70324846837d07e54fde1aa909ea7e7134c2b18506833703640cd4b39891e2ce488e475587ae088c1648873210a065c695875500225becb2453dd885248229e8c38f07020bfa9dec65526ef072433a519b9c4633f40a98de480830104195421b8012466a101d4850406341c1008e868407086c1018cf8a6e70d4c15283f0a6ab03442f6534d86ba4b129a3c51b1d8d009631480250c150fae1cf83eaa20f169461f9107188d49de93b88b0a6470e7c1aa83eca5ef0d7c98652efa81246041358c54a5af17343ee4c478746311a95fc5870b1e17fa95bc3cd176a1554a0848a78fd2229a8ecc3cf23b14a561ad90daa4db16fc64448a78796229a6e6cdcd2d263ed2928ce891dee09b46e4523187a62382917c2b32699487e068819ca3d70ea4a9351d986b64b427abc3cd17693d2ea8381fb042a3d8a79ccf571cf13ca67948f390416083c0fb8f4a9e733ce40fc95aea3534f44038453b8a763ac28a5c3d105620fe2891c68d11ad2fe600a8bfd17f2138c60350f7872e448a4f0c43b08aa355a121ce7113c2090a7b7c7fd0bfd3ce679c81fd1edd0d861b0909a83031fb40c04f67878e43da7a3cf671b8936b62ad8f4695bf359456f8d7088d711b42358daca2870efc8954adf886a363a280cadf0a0144ce75a914b1dad1c063808578a247005412d495da7ee4fd2280c95d0a013c5e1568f16a19b0ebc1fc4fd38b4a3f4a84fcf7d20da50fa847c3a31559410e2d283a31111409e1ea9026a057130ca0f502988863562813c7f7278d3fa62c88872908715544218f7c9fcf0a94aef4fe5a20e0fb27efd71311613f761f082929fb7036c3874fd38bca429c6e24843908617927e8c3c9237d3f361ec812d25a13f263b08573285d3c260e382a51e112106b1684ef908213ba0b6c55d00ca05b27dbcb1f1bd93db61d58f6c9f4f0f84a0b4c1985920f6c60c4fa19d4633f42218ea89eeb10dc6834f73a11e06727b6c2c906b60c0a7b5c2c906b60f3c19c4f6987a64e9a7b3d0a70af13d761e58c549eaf34440fd8e8a9ea73ba476184e51bed3d461ed8fdc995f16fc6574f4781b24ada7a2c5af098a44627a0c06b1a253cfe3b287c49e772cac7154f378b921502795c3d325dd3c9e1b391449e2f0f448994827904e02ba75fc5cf1bff16c42fe4d8b8b020fca65cc3ad23b132de76f8cb5886a3ada650cf7b086e3e2a024c64d009132767a0844108ae11347f74c8f886610fc6ae41cd804a0732643c5d710a1320e2258d6a8903120412a80a298ff3adc76384371a0931f62e083c51b1531ce2e5859c98df113cabb4c6d87563282635c83b113613b2630c3ab07fd311e1e083ec987b11bc75d440d89d21032615c05123d5309e7398e95041a3412610c5cf0bf9234e4698edf1da610ec7634bbb9c5638a42f08e3696572cac71385191d9d2cae28b85151c692c7e58f8de709c637ca58fc4e709ca3afa58ec50926da142a474c5730a19234e4698ed5087e3b12469c45108723b22407c62f11511d4e61e8c510a2a310a336d221019d19965ed820917751006027851085f300d496b417d8fa23bca00ac2f90cca4abc970817d002a10048ee8bcd165611045eb466582fa00545e68b2b086e2f22201c65325ed10061c28587072616543b091230a150be65ed801502fa2f342218b2a82fb0054015940702fa492c95782f9191e36d40378051183a05fc1038c5885f300540be92af0056492ca03805105f210d45ed42f998ee306c6da91b7040e315a0bec06f280e01342c780150f9a16643e5817d05f2323c31884010c310be6a03801500a230741038c5902fe100a0bed40700a20be421f84350cda0d1410383850726308c60d817d0cc919b61c28393080605fc0be8c570ccb46a41814403802a161c2ca8db51bfe4b842018c6c85f30be45ed9407009a00542cc858f0c62327217cd407009a163c00a859905f22f6c200c65309710be61c68397280e0134028828b0f9a1f2c30c863103a2311c83296c685ef0bdc17c8c8b0862325217cc4450866321a17bcc6b18de10e463940159e6e3cac793840118ee18f495790c90cca309c3368b1f05ee32c400a861f05f232da336cf270c7a19946138201188d0bde2cc8587163e203c247401588023c9c7958c770c7a199461392e121924abc00a82f905ee32da17cc2f90cd90bde2ca874b23ca0bdc336c20518c100562008f271e5631dc31e8d830cba32d400a8cb10cf2163c2c387cd0b320e648978cb925c2138432092af05aa13f465b873b0cd71d4c40388dc88033cac22a84570cda19bc10d866b043a08242008c6f18e630e462b8c1b1e2e1e943d88b872152230463c8c8318fe099413d830b0a261cec63e87750cf2) (q (ReplayFast.packedGroup 6 0xdacb4f548f86ca59aa241c7f30905522e1688748a90b03d43c6546d87aa1fdc149544b83223f961198aec9ecb088ca254dd58cce47547e44dcb9fca179a133c2971b9637541338f64a8cb0f7c1cd544198b609ac9db41a5834a062aa17c2c122a550ae1df9465287541d61519075277542468488e889f8f0e8c0708fc6a83f0e8c7e3517787821fb48bb540f89e244e2a03c56b269204bca0c849f0a8950161b29638a7b7153478f53b587ee3a2a9d9c55318214dbe441829707e14c86aba945a860f0c1c3d882fe908313444204b3383fa2cca944c5c1221d49e614d83e8a42b316cafc93b69c33361473081531c3147de21081110a3d44362e485630bf143662df87d6a18b1e945cc508d8ab62ada6e5c6b31b9a09ac1348dcaa0af157c9084e3983c638e27b9d47d0735306e2d78c1a9e17172c98a4c7f8d3631fa59ecb3d2bc63a1c0fd8e749dfb172c98b4e8d8b5a134ca2095be9cfb1fd47ee4e438eda0c82700c5ad0ade17e26dac5c5022e2e7a6abcd571b6a38342248e049b6b10dc21e8e069aaf336466b843119b5059e1ab816696d30dec5b44cbd874e59ba655c5d32cfd32a67538eb10bc23a92653c7e704653296673815d1a09327e7358e7d03ee3a32190c2c1064132461a3936e9917015402e908698cf327c4b04b7996f233bc721815f1bb52de65bc8cdb02b238025bcc15502a6352a145c29116f20a2a632cc8f1aad3176a5082908143002c00280a097ef2fdc0da4c539f9243243334c5181f641ba624c2c906ba0c0a621d3150ec930e61de829b272530d61ee91a097af1fd42e687810ad22edc9c886010b062f5a618c1170aaa3c7a617c6b30965308e4028e9e97430f745d04459880e116260ec5550bcd306e2e584c50bfd2fd61d785b1260e2fd41f94c17a0e255946464c138b7a2ada603c4db0272150a007c00f001a5d2a5fcc55518212fd639c8b57246d2fc63f6932297271fb45c94be18446024405a93b297b70dac0c24bd7893a14fa5e6c5cd0ff60f543f04bc987463dcc6234b7d8a162df42834bc582222f0683585ea976f174c3ee4ba18b9e46848399104952742bc5494b9f877e2e6eaed81b489df13bc0ce4b9387822ea25c6c5b1276921062d480e110812e1608b957a96631b545984b7b98f64a225b5c5d722192d663c481352af108de11b808e96af01dc0179072968741c41be81ac958f184c1af82c90c2a18349ed4abf8f06314a55ec67d0cba186255bc5a10bcd2ad63e483e121192ac626885bd0a3d2abe1c98385002a0bfc3b24a61a62e15bc82b4a5f8b8249e42f24a5d8fde3c7a52ac5d708ca1b3c25a4a098ba62d5a416c45f21911d4e0168053085e44c4576841a8e1b0d7c86d46a9806a4aca34dc69b1a0210cc67f469b889a1104759451189fe05cc86c4401805a1062119c233168650141098bc485ef0d1cb15423396862fac5ed87a704660bdca0242df98ba0b7c65442f7971a2f12119cb4317b608cc5f5872705ee1ecc3d3879b080200541c983850602163c2c385950a2218bc01692ab083a14fc285825d0e1a1aa434d94c105ad1aa6016880f002a0e5c1c2838d25ba53041308c908d371a6c2c7838d0b2a14fc1c9833b0b0e17ec354470d8b1e0e342c387270f4e16543d9862f005a1074285825d0f364aac29f839308020cec00a838506022db42fd94c105ae1a6c354c6a91562154c55746a98d52305c7858c668d5307e46188313173514465ed8beb04661c9c17b879b16861ecc3d384010a2216542c38507002a0e4c1c28301158914465fc85110d36138c63281f9185d1a6e62e81f91845144662b81f91835100600a8393070a0c041cb85990b1e0e342c385950cb25844a948a770cea098419e862f04ba141c2488b6b218a0f9c63c8b7b0802329c2718cbc8803297c504808b157d0f9e5608a630d1a2b3217bcbdb17d608cc3938b43002a0e142c383930b2a0bdc59d8b2f0f662d2c3d3830116b20b7c1f386590cea18bc283882d167d0f9e00a8b2f167607e459942f7968600545db8211178908ce5ed8beb04661ecc5f58b4307ce18bc17b8c43166e113461c42f7802a0bdc59d820b165d0f9e3e587cd181a3c8c30c86591dfa121c3548c13090e0e5c1c68659051a19c452a82f7802a083410b8bf484672f6c5a18beb002a0e141c982330f4e0c02119cbeb16862f6c11987b3009e1e9c2c3859505ee18bc016841d0a22142a17bc38d070a0fe43e483e7100a1c9433982f687cf2f045e48bd7071a0e141fc8433179a161c2c785fb002a0e5c1c2838d093e127479182910c56096cb63423397d61e9c5a18401071a0e141fc858f0b0e1f241c9859517261e6c386833d0a8620142fd82330a0e1d4c1f38abd15562adc55a876d0a9e32aa1f3d22b0d360f9a3a9c5950b1e150c1c9838d067a30d45cf8c43170a31421f3cac7002a0e5c1c284c505520f9c12d8a608d3716543d385870a0e00541cb83850f921d4c26283e704b61a6c154897e8d37296c5328a5f264229721f3c7cd0d3508ce96e848707ce08cc4aa4b938f662faa4c5c34f2c0d10063d987a716d600a43cd84010f4e0e341c9833d16ce00544c58b8d176d262e2ca858f0a860e4c1c6833d18ba2e8460b8c67063614644c54b8d85be2f82386c5950b1e150c91585990e1a1c942574b85862614645574b6b802a2dac5fa8c0705c2) (ReplayFast.packedGroup 6 0x2c7c6fa82e30399011e0478d0f03c239dc01580471d9e014c32b869f00d9011e0118e890f723abc0478d0f03c239dc9648e35061e011c980822f005618c400b8ec10862194476d840329823bdc92881e510ae23140ff8e9d0dee1ecc9138daf1df63bcc23886210dc6471a0f0c7b91d5e008c0fc8e88811f005c76082190d22008e04780231a1e19640f080171d8211348768ee7042e39da10cc44d2ae1078674e80231a1e0864408408f802e3b040118d0f08923b6a011c0171d8207846fa80230cb22f8c95e95291cee58446d7861f1b9201cc3248edb08da0be474e91351dee18a404782390d5118a62368629103e232c37286a994ee3bca17cc2f91db5192600b8ec100462d8c779847104721aa474e88130c92207c76788cb093a225c77b46a9802e3b0403792ad06ca18b47578ef905ba13a40e646498472005c76084710046204c219881f1dce214c3d680211df1187eb088daf002e3b045f192bd1cee18a432c81e11bea470c47c8e9d1dee0be476d849f16c63b3c7798471112e10cc4658ee7218e1eb42068ef885f3005c760806f088a3b9c0bf820b1d5d085e108957683c3078410b8219802e55d476042179856343a0f0c1e11a1e085c76d801708923b0210bc1e11a1e3abc32c8211042e39dc8768e9c83c300a492a4017802e00dc17c8d0f03c2495474441e1802e086477791dd1dce0be4687861f1d9e0784025865104ba38d459586491d3a55ec407925100de05ec2138eaf11260c3c42d4649802e086477781f71cee4b64ac3461f85f2343c5f18be51626086477742f9802e086477782f91cee4b647578be3006e187c71a92cf0d21187e00b82191dde477477382f91cee4b64757816500c62f8c0888189040a3a24354861f042e3a7217cc017006e08647778be505f23b3c585882c85f3005c10c8eef23ba20aa11bc62f006e106a10cc017046e3abc10c8e77042a07f46878c2b1d11086631e82f8802f005c77782191d5e08de10e82071a1e23d474442198432005c7778be3046e3a243248d0f103639dca1984431d9d206e11b8e89043219246878017042a3bba324c02d02fe482a11bc219002e3bbc10491b71a1d086600b8eef1dce086422b8d0e84333b9c01680171dde10fc94f8ece841b0864464404595da230200bcbe317ca011474e80171d9e2c4c68795a117ca2f8c5898d0f00be56bc1064017808a3a7400b8dc91bea192476d92dd1b5e007411b926b2192343c106c20d1ced08de96e8daf00e618bc234847d1de608dc40d88cf0806475c77b4649808a3a7431786490ca622a4016926b083a11a427088f51d1207dc73b930129de19d4529822f05aa1d8436f8ef31df218163038605118e237a47ac02d24a922a621e8d0e9023085c7574649802e12ec9424045802e18bc5f18be5008a19244088d0f162648b2408c0450c923b6c408843d1d9d20465f186570f723abc10282111d1239dc02f8d828c931ee475786491a1e4bc432c8691840a3a22324c62f226215cc0374045802e37243178df517c62f9477386911a1e2c4c01688a91d9e3bdc022864911ea4b746d7806b003a01cc0278e351656030c40848f597ca2f8c58992408d233b9c47a872925561a4247ac4531db520b60fd8e888d231104767461f800a3b9c30f85451656247230fc6f722e6195c93492f125c220b487040179bea1a4402a804d00b2015c71a8d0f1d9e3a240a980c3002e55f473b82011d3a187c415c4411dcd187e002924b05aa4aec11791731de646cc3d992e1219223d477c8efb09c211a477b861f0dc6038c8e388c710551a46abf8e770072572477392e1219213f477c86911d3a2f8c96d8e8903fe080468788c9a5963aba348c46909c245cc47a92bb0f66492c7798ef7045e3bec16a861f0cf21b8c3488f0d119157265f28be32afe39dcad78ecf2af6110468755af807243749348aed25c156861008e88ab0f07fc75755858ec21efaabfd57d1d12470c74e820d248a343aab8d5711d5d55f6abd81fb1a1d55ee0269244aaef1ee47575575889a55c63dc8ee6aad31df4168833c89ab1354313555d839258ba0b6c35102d955563df801f0f8911ee20d841d08f611cc278859c82970024002814aaa93030c1898155024523d6329863111e9550e3f689e6aa7f3714a9bd0a717f154b61d19108aa471e24b18550f8fe615cca5d83650f061af4361961f0f7d53a61d1887910f641ac41c85eb02ae067218fc39f063d4fde1af94e886f30f0c1bc4aaf8f962aba558c54d15612ad62ed8ab497fb0e7c9fb42df85be2ff2a19c0152865066e2d4819a8d5300543544f6987563da2206c0230819323e2208c8e98df111c6374ae3870e2b8a8a7c34b229d4c9647c9324a5b7005496d52cf802a4b3a959c015256544362d6910ca4db1fa49364c078baa301aa7ac3ad2c41003e004800ea52b0f3c94a53f38b5a4fca60cc35f183136de3148db680430b8c01052bd802a4af255fc7f5157d53be318963ca1ef0e1487b54518d3a5142597c015165d2ff600a8bfca93f5594a4f52fd832a4bf218fc347063d518ea31952ca9d30f5caf64379853e0de243ac5c310e94e06b8793809a630ecc69853258cbe4c92a70d3692afd27fe12789fea9870f6cb3d54b7802a55a2966c01525994ac61af94f49b07360c9584b918ae62e42179c45705e5529692f9586a927)))) (q (q (ReplayFast.packedGroup 6 0x1c861da81ac8e33088c14a4709870e426237bc1cf00d51b963fa92d68d5315d4610469f8b96131490046918cfa586a342c65503924ab2324c1a703520df4314c5812209188628a8f968c1f0e7c8bb44cb8f02516a252cd1d094a3d840fd8d86894b08540fe8d2c88db078c71d446b873e50aa216c38b0b221f8a20ac46b1b510cd69fa895d2072113c6be432fa26611ac61e43279cf23bc40fe8e8a85f33d7c79881fb1b090bae66482391b250b467a595071e0e082479a42838d92538a106d06720d6171c10681b484fb0ec477f42758222573a121d1390b3908d60329538842f173c2658f6e841b4de463a420b89a6158c2a140b58432134c2b285d10d9a082c05a820d042e1ca438e84b50da6166cb0f945925fe527210bc5d10aca085c1058235235a43f436680b50486086413a420fac3e083a13ad605055e1b3413a872b0f761d849798b3c84eb12d4232961f04ea2cf210bc235016a1594366877b0f3e09f410b872c84fb174405a960504160abc11a85650f321dec366824304321c8c369861904ea18fc20a8b3d00d6014c87e935684eb00d4b7a81d6846b1b3410580b50aca0abc10c82350ef609d4aae87c51eb21c8c369961e84eb08d4121856509a61cac3c984b3243a56fc283842b23aa00dc7a042358aca1f0c3e0872b0eae08d2121c21909a615942e8822b03e242fc875832f0f861f04b20872b046b1d747ac422b89a615948d691e10a81083636685d1071a16641cb84a50972345414a872b0e521e2411a87c2816b082c13e8275017602d413c82af0562159410c84d3041a1d5c3b0961f08da1f3436983350e3a1c841db8b3d00de01ac859948f001200b428482d30b120e6a106c243041609f413a80bb016a09e415782b10aca0864107820d0c2e1f3430786d30e3a1c84a1687bb0f8a02943c48709045614343a991d5167908ae85982ea841b02d405d820f0486127c105827d04ea09e415782b10aca086426985d1041a1e248d6813b002200d411580370206141c1db85870b120e6c19382d10f8209de33986188457159426991e5014a0a0a01ad1d5006a1432106c565041642c405a80bb0486127c13c82af0432174411591ad0ef6186413b863d0a1a00d4106930e84ef15948d6827904ee072413c90b300de2cf2175c2eb06dd09de0e485650a1a105413b422b841e134c2b2853d0456479428680a523aa0a0e14187c10e4e1efa141d0fd167a19cc38e86192b020a0c7398e7108a633da141c28303f63a142298e828507340c6618d09230a11bca3f4243817602d410582790aca42c410c84d30ba25a2429f93570f1208ac121961f0c3214340e484150c7a09de0358b3c84871b34ad586d2845742cc85e420b8d9a08642e8820b09a61594147822b215207c49ab422b851e15943c483d7235a0a448758ae307020e541cb822a8433134c2b285d1085236f2105c0bb016a09dc85985650ba2082c3c482f90486159410c90b3031600ac01681850a7a3ca43ca868484871e643d1850d248a080a105c0bb016a09dc859856508e21b3426985d1235a14fc994963103e2127c00889dd050610b410581750486187e10187b51d3e34441008e8a84871f9c39a87af0a1a56bc1218c270bc226c2105cc530c3e0f440c5945d005a143489487a70c42327c55c86291ce2082c74946298bc25c9465446219d623a7c1058e788c3f0a0ca44838f070208ae11596412906587c33987c085070e341cb948884ef134c2b285d104ee1e248d6853f0852187c19482830f9a08ccb0f87e716090a0e30f82830ba2159413b8789235a0cbc19484d30a7e127c21483d7017602d419a88f30c52486c3108f728c53590433986290c320e6ca3e86d28c5319cc30c94e10da60edc38c95848c43486c3e090df0c661d5ca7083b68c3f159426982770f1201bc2e8853f08520f5c366828d071e08acb0f8749251e19cc10142778d9a174417c8277071a0e5c14642778ba20be42b284d304ee127c03796891b7a080c5b186730da61862238c5ad26cd09de36685d105f210b4238827707a21ffc849939488e302ec85884d30aca1744864861f235a11c42a0461fa33a42f42868761258d11c621485650ef614f4236850d006a47e468d924b26b6486a236c75d0ec25384979442d8ba2117c57689dd095d0cd626985650ba206442da820f216a457c8f4850908ca14fc6de91aa84ef42c42e882f900de159413b919d235a44a43d18f1284ef174413b82f989a615948548dbd28f509de8fc80b500de159413b907322523c4c3d792690a1909de68d836f1e250866859971b0021085e269921d28523d62107c5b5216a56fa106cd1b23f107de3f689b683e342a421641e5a6d648143ee41e18e6a19f439b408f866a0cbc1cd406d802208a48a392c103e1008e02180731011005e00b8ec100463bbc21a844f08963b3c6878ee7011e3a74036945d2121023e0118eef002e3b042278d0f086a3b3c029844b011e3b9a0e6cd8b2209023e107820d005639da036d611170e35fc13b90a9118201440118eef0a6246dc7578c01059e004401582131ced011ea7793010c6248ac32b86752b025382011c08f1a1e005c76080471dce10cc767802328ba39da011c08f1a1e005c76080471dce10cc76784451db649646d7865716c63bcc23880231d1207dc11c8e9d255a4a7c31680291df2) (q (ReplayFast.packedGroup 6 0x4f72a46d38b29c219ccb774da98aca134c6d4547f8bd23a24457547b885655e2a33c34f1b95469e03491a728b301340de54418b42168c520543383c65872a15c4d30b662e42a0dc42b0a89440e25e9102a8071b2c8794129825200429fdd3bb136d4fd61599336a75b558c9d653d3a28e0e6a9d6c0f3050e4ec4048801102662f6e2b68bdaa6f326dc9adc7e913654d4e4fc87e913ed03fe1da85b50aca1c8407f83f2a65750848a391f49a3b343c68e532183ee2662603c56d257a50640979579180e465402c8583002201dc390412ba82e0e1ca0c812f016604ac4ee93d2a1eb25a44cd8997132a16fc3f4926d098643d488153018ada06240c2802929814bfe006800502154bce3608732a5e3003421752db88be445caa047df917e1f7a96cc2970e5d4b5e04b8010a58b048c417c82f000548863bc9456a2f3036c0b447438e8645e2654c35f258907361ee8223076a4af40e68ca929424884ac59070839b049407281cca1471ffc9e35099a132428a5f2c57517c94b3e1d3819ea3c31d74aa38b3123c14b2e016818a8d0b1efc34287c4a59345a42519100a58f131c47d52c18e76463295ec3b52d4131ae28687c90bb6189c26b84d507c231aa94fc7a9031549861b6909a8cdb02442c1866d0255496e158934e9e4f0ab479341ef83de495630a860d0eca568a795c5d92d1e16dc404923f1e562d0a454c3b103260b2409683d928365324b8088a8a4a30874b01524b86da1fdca22424b8482092c1cd48d181e2025c60746bb91a21aea871c7cb21c5294e2d88a52a4833d8420e522d844a57a2314c3b50c51486690c8146a44f13c4313521b813647e2899cb6126f642da77bc3ad1ded0cbe1979132a417056c71b5201a51a135c8fc51d7a5d243ec83e4f659d8631762fb8eb685230abc7b240b787860c82058c2af04460ed41ee81930d8e51bca8f86c10522317405b80b123ae42128fac4672b1147863c9945aa3af161c69851c785824d4a8a8d0a3110a454404995e91951470eab3948ca30b1ffc8c251ab8ffe4a028c2c2b318c145ce2d28a1ca26b0d3ca3350f7897623ee3f988faa16b4fb45705099a0ce31d43b3906b2c26044419f81e7261a0b3c04c50938fee4c72848c3d50fee4e9a839c11514bd4186b1d88ae865b1fdc1964fe3a78207b402d92609e4316c42ba93909843071c1a48f20971b4c6c2d881910f9217348808bcd0ff6476c5c6849718424eb42ce4f738ece3dbe8ec8cfb25293c1683394f6986b0f7461a9105024a5282409c08b1e0918a62d8930707e600bc1ec881300ee4682067d56320fe4ec40798583012248843148387019e04aa7acc5d71eb13d8ea8d910e9ec3002426f4f598fc21de4aa34f4b86d652f27a4c3c1054641846444f418ffa1aa2795c09324413c7615183bd22153c36b3888b091f7462c364877916ca4e2ca7086730e590c661e687c7031e41ac833831910dd00d60eb92f3006907a611183d710e623eca3790f703d24e2a783c8af22753c063b391d89dff0ab41b491449df7211447f8c752c261d9c08891d89df320049964ef785663bce3ff966888e315bc2384eef822232aa773c639082d3b6e2a58df49d9f1d847b64b6b8bae2dacaa3955d0fc13b063de867329161862757d61f0f7a19ccb2186188ccf15cc1b58fc90cce1d8431e87bf117e314c35e945123a93a763c2877b0c313a2626996909b071e248ec48f386c623ca696c56716d131ae2078411166231acab0960128b52da62d98b68991b0f4c2ea8d2d1e5503fe0d180ff1b062d5c64680591189070e2ea9421038539de3c0932108ed38ee25e85e89c6b1d9c4284df5a8164d1204cc093013200426e4c42b06e136be0d5837d282d36a6415846528060dc25d0cba10a7d362e03b818329be009c0084d838baa134c2da8191037a41c45a19421071a47d2404c0b31011353621592089a5b2d5c8824d1daac645d268cc7ff05664a0268ac12f0ada03cc5ed4d0f89b604e4075925a99ef1b0c5044cc987a653b2654c3dd294206ea64fc2bd2c7531ae31384d722e930f63ff8f6898571fb41f6432d9ed20cb2191c1e30645309e0889652984317bc2d8926303221f24880849709e930062d8918e97cb20046ff4be388c218625d0c8db095a5c72105c5c904152da622f915f09a6065c0ca8b69026610ac9ab4b69a166004420885089627146463a4b0ba8424932582c7e715c708cc2ce4ab987c253b2529c3b520b602441f980971741292620c8417000a556a4eec0e5025525762d883b520b62d5c1f9491d8b520364635959c91eb1db400b48ed8592547246fc2c906ba4caa467c58306e1232e2e785b10bfd23264419142918f20e4ace48c58baa4d5a454c2c906be57443c392d0912f0f043e3822107422da2449cfe31b1e08147b1485b90b6403c21b902490b7113c2218ff490af41ac833944090a70a8c3f79042905b4c0ca9d832088cb08642da819108c920ae10c85d10b6a06442b284d30a7e1196215823322be1194233820e903f1314476481b9d423aa421a8ea2882b016486e432f865e1052409c5cf2bd24412408c47d2e1d203e2df85c1149120262ec845f0b6e45d4404838d070a441483983f2901306449fd859c8fc70e848bb47538ea635340fd8f1c8ea707e41028d1884233c041088f488e930044082810b01225ac2391d05d0999) (ReplayFast.packedGroup 6 0x2014184883115da16cc1c8838b16fa59043f2875d1661239e6558804906317742b2857f2056044440293df2e624eb42e085e9115e41ac0da85eb2e5520762b284d3100a1d263c08ba08c1324e44d4962d130115fe2ee8b3888b724bcb16897880930e8c49c4001800201242b6810d1dd1048e815959e821b15644d4408d8b8217a463e88af17822612000c5dd012e39dc024856d000223bc0888f110bba20144a793df0e9217042ac89951266269c4b683a309863c72000c5dd1cee01242b6902b099a3b4c87a8f67012e3c442e085e9116220e4457906b0bba2f4c5e780490ada3b4c0a885d1045e144c40289990f9e1e049ef96dd0bd64ca400b80a900860444a8685431f42133c304857f11ce23c422d881d106247b40918deb0bda0004086802f011a36aa73bc0490ada04bc2ee8e77100943064d589a7114e25b27bad0c12a8210d47ba55419d92113c68050c19d663ae42218cfe9f430c2c18d90ad1d052246015863e8827026c2e892c30a86224426c84130d3a1864907849d28a1379622f842b1bca41dc47b849f091137ce0ca95e09bcb026c3c7849091df012c2a2953b0ba2012c2a184d90d3a165c961932908be10ac11988ef11ee47e424f954122c2123a477c04b2a76174404d878f11234b0c2a193ff09b21a723c7c02d006e060a025c7811009012602480970212177407688051bed012604b804b0f1e005c1ed941d0ba253ec888965b06161f3c08485130c125c5c47788911bc6152c3d987a90f6e55bc076894f0e9204440249569067a37a40e982cf085612b447b41d38daa2cc434e841303a618fa40dcfa1005a206a6f1c1092db603b46f648f791ee0254008404b8f9e025c08485130f024f7c00b8f112db603b46f68df70f661ea43db8def1be63794321873b0ede23bc448804b1bae01241038de9215a378a025cded0a26044429887491bd2253c21390c10096378aab7c1090bba40ac2668deb01db19dc4d4409781da025c64294852325559e1cf8f1ca8cb1f2411194649dbb0ed400892d701e206ba3a4d72d1e3d1c8e1a9834d12ed025e04b85dd27c21c8c82e80ed0ada4af420c8d0e8e431cac3928d2281db025c076872127c2025a390c74920ba025c3e785dd0a261e049ef80170e421c8c8158e291dba1ea43d987b71db23b54752873b0c861dbc4778891040e01247418b871d89322eb6d85dd20ba2ce62668c8a8e93025c9f093df0e921774b6d825d167214c482e84cd205643ec919cec51a0610dc75a4b39a7c2174c3e485dd2466559c59c8c8ba0563b4a3a4c5dd2ade1e341da96db099a40ac6458ed30a62069c843950722c103b665585650f02174c269853f00ba16d4ae38c85076a55bc0768748aadf0ed41f95567832213342db90caa4674f843c085d30a7e559c04e8b57099a48ca390c5d30a8a4b0c2a1842b0e41546e9198548967306442db809d08be2ce2881c7c904a20f7c15d472189b61c825cfc115173d23b647c9560812f26dc04b905d133223b48818da9129d4eb62af890ca2070f042df9727135226844a78981073e12f42ac91030c1e372c457932b052e215c1a2898f26db58ec4b9532b878222bc45d8c4b110630aa747c3c12db630fc45d88832ae123b607f8999078216fc04b905d2e4e26a44d091030ab222ec5c988830ece301cab84097936e4174ae38c4d0322025c4768e8f26564db4b6d8eb71352101c4d0536d83224ac4a02532b83224174ae38c4d012e23b474785bf2e4e34741b589a91342253c4c784070ab2440c7df8c4b115d3476b6d8d1c9a1f26a44d084070ab2343a87ac55913393d9e2ac89489d1f5c9c2a5856d187e22bc8338d1d256226a44d0894f12e6101c25e885727763b0c75a8e8f0e5626ca68ec921129e48444c748ed812e4174ae38c4d2e4e26544a28993080e0f342ac84bd14be512408880a90bba3b0c9ee8804812f4174ae38c4d0bba4eb4b6d89a91342101c04b8d1d20121334058c06f0289025e04b905d2e4e571c9d696db187e22ec44180fd1242263c1a783f1189a177447684cd01620a7c4b94d1dadb626a44d084071a1f12f47fb48ed8ada24844d489a1131e101c25e834f1ffe1edc7de409781fa4174ae38c4d132a264c2038559012e3ada07ec35f11d9025e82e95c7189a264c4ca84bd0ab25c9c4c2936d1ece1d9c35980970a62347499580fd2a35025e68785d52b02571c1da82f121ea52349ee8429016645d405c8549294e025cab755758ab626a2ab8c92126462602390d2d70e414db65d48b93078e26128c9d19317294b0e2c192c2a3274db48c955678b061c82ab1c4d306e152b60e894a32959558616483428d3b1a9434e861891ef23dc008555da11a269aaadc5a113512fc61e08bf0918b15944625251a4a2224a626c3b5189a4e02aa3c7a90f6e0c0a176c01505d94ff61c481d1295a0aec12c5029a7fa31bc8148feaa95f0f04547c3cb151d4f4640294af071e5d349e855078122541a995c13f02724caaaa0d17509b647a41b8553b88521e142a24adf8f36151242dc85b15bd54e600a82608d031a04a28551f89a6587c74e951d881e4efa47bd14711ed546e2ea83b50972557c23381af2a0f025ca1054f78c5a19d2a71c58500fd537e73d8370a94304d49a642f7873e0bdaa4ec4d308ca0dc2094c13302514b5e04892d6a7bb5604a4687850d8a))) (q (ReplayFast.packedGroup 6 0x9fc13d42498002012c11181230606019c5f58be715da051443980971e220ec411785dd1cf2098404a82491a3a09fe11183030da60a1c2b681291b5600448fc8d4c84f73c4468e42498ba22fac5f382d50a260a0413f827b2de23a2c01d842b1da245fc328842708fe22341248ec286070ec48444145a162012a091c12300cf012c0338001012e1b1cac086c1055e088c2ee85d1016a051420994e10b7254cc0838785085208cc17a84b91be647e2033c06724e5074e164878907ae0d7ca5092d10606585c8894067a7be012e0e9800100ce012c32195810ada104c03781d10ce61a066888e79042a3bc2321c1450ada01ba124c84f1b6d074e00080670096041eac085650ada2f3ca468671085202c47618ef1086a3b42025c64300ce152c04b80010aca15b40258be7020e26dc7888c3f116224844d488c71271041e2e895810f022edc3f08389070e0ec45b28b310d3a07449fe910320c5012e2ee8001100a019c3db804b2b021d2412485dd0c86000440280670f661edc3d4804b0ada15942a580971e22074c05496a72a9a570c05f9409020e24341ac919a83a7174c2b685652b021a0436a872b241215240e98b31185a52f2395c5d308521274a2887e50c3207449d746d58ba615b42b295810a621cacaac94bd16611a062e9917f239210a4598869d03a20aec5b742498bba190c00082491009190e033800105aa144c2ee8565024613348158bcf0f3a1ea43db87b31db23ad400b8ea51daa1cec321868111ba239421a87751d8a0c4c2988e288d0318943a744138ba253849b48429063d019e00085dd08261a041b586d500ce23be38f95811cee2b3a38fc75f0ce61f12033c5dd0002019c20986810daa23bc6fb86a328560dac2e884c708be1c7c970841d20ee52b4ae98b6e91df0dac097930128311b561b588051d620aeca02950b1d3e07fc745468180ce000436a823300de05145f386811dd11b5620980670bba20145f38ee917d61a0657696da8827019c000841328560dac14393e10f0256042ee868125861514a9d88ef0d3a37943df4681812e000403393e10826237c7d3942b050e5604788811102660aec34084bb011a3d9c68746818ba60ec434091612aae1b5434e842922f51a0622f88f7268a026c36a441380024f843c085d30f92019c1d8841309a61a043b08cab1712479444a80ef151d343eb728e9490330eec1de896688275b6c3c085d30f92019c04b8f110002092422f82bb1d2a5b941df94091e3e02a408892c30a8a54ec6f9842b082623da3a4c2c90e911cae8ce911280cf019c00088190e56343a73bc78529c1343e1b5958118a65dac68787852919343e1b59581159f1efc3e1875f0ce25382395c8190002019c1b58c532ed61c7eac083b10ba25234a9d86c5085236f4097813322f639ec38f872b2aad2066000806718a60dac2ee84cd2ed6343a033c00100ce20640918e770f124814ac0806f1e8e2b3a73bc7612b023a3a40cc0672db63ba2033c001016239dc03380971e2217744028cab022240ac2bf93ad0b8220642f54e779cee00023a4d4c72d01019e000874900ce3c64a0e87852a1601bcac094e11e8f074479c4f198246019e3a487810002177478c81450baa019c09f94589e331774025874880cf0ec403388ab2d5200a49e84749800256043a48ee902465b6c3b08e8f8f7619cc56747498baa177473b84d30e9202c44024e77adb602c42bf4df78762073c04d80f727a136ae1b5804b1d3a1d7c0e487c497a712f44c34bcf882e18e49c04ba18ab243023b1c7632a392e26269853f00ba46b25b4cbeb17ce2bb2567c21929c12a3e8a38011217a065c0478f508d0317540c985650ec2134c8f285b3277e225411985030d02118ca1089128dab1b54598869d28d128fe202848c92570b243c483d706be5332124d5810f02236ca2d80b309461b54598869d0ebe46d41249420922b169450749138aca5a5c2b287852a3d242e2df8f1892031fcc7ee46098eca1eea18fc45f098e12ba082c10901da37da000c0010ba2025c30484d30aca086418f872308be16cc35184c72b6e08cc208840f16d237cc08294e10eae4792391c56527c25cc43918a3f128a266c48089928e475cc42b293e10e4613744db890b1226253c744883710f217b462380d1068a0d1c5de898e922725ec4808940921724c44928901897a51fa391c0b527c21744b9887230782159448a8789235a04444898901197a2482480c90b12022492489c913128224062af8f1e8e4725441df8ba0863f18240c9823315da000430484d30aca509c05a93e1012e24648ca8767063e25e44cd8969130a16fc54782c10692240218fca970e460c7c2df9389120e220c6158c4720f50c7e4c189751322078c18f491989a61594a13891512f2245c4c9892f0abe12f47a34915ae622a5c5d085bf12560e8c5678cbd122a24641a384bd171230aa567c91312ee157c1a78ace925724ac485892d06aa0e7c2af8ace9743248c49d8cbd1305182600093e1012e26dc2df9717021a179c45888390c112ce6084971701da26dc6f58e8f2e7123c683590670d27316c34993b691cf157c4fc481d805a48ea091c5dd02450006000881d106317741198be715da048a40ec5dd0ba2000447381110aca025c119881d10622da409a902b2e6202344a748318466159426985d10bba) (q (ReplayFast.packedGroup 6 0x1d3c10148e18e0e067a446c79f0f6e1512331c79f0f6e0bd2255c047042109a6b6896db106225cc74a82691d091196856857f0bba11942668725122211942ee84cd0e4a4f842bf87e7008e0d143cf87b711c212ec85684ab2ec91196856857f0fce011c2ee888d100a0dbc10884650cc50846108891180de348a470c82b0cc5223602393e110b740ac39544abada25dc454b918907da220443b84ab0bd108463da87b300de4c24b6d821090635b6c4b98f5d136d1cae3568c6318ce3e72391ce6b03be3a82331c9190e45187e10c820e8aff011c15a44b78f3e1edc2a14487a31245da023c001008e4c74243804724c20002243c487000212dc023450b8026326c69544b789a60ab41d685650432426c91185d107a20ab4111879f111a522429f84ad1e2d121e39587e70002011c1e882ad0446556c4db85bf090e12dc283d6db0bcd12de45790c3129d121e8588046840f1744047d0ad1bfa0dc2023c001008e4d44000804705664cdc04741e18abe2482047c047040e0004159808f03c201bc1d696690e9e12dc2b2946d2e6e4eb44738939130224840b3898e83c308642e8856509a606442da8c852dd637dcb0f85070a16121c91d91e30c5e140c0f084970e5d12de10380012462011a047c047011e081c9178000811f011c00082b3266e0004103804711c20f3c1e9808f04810cc61e3866284831374b6d894f130226a44908fdb131d081e00087ff008d080e6d58202811f000465c804780020eb40478241260a1d3c395836d0ada0ff41c5838d26f23a2c7588ee9040e08140fc8ef11a2239e425b80471d8610cc76842418e5615fc3f382190002023c1b68567066217442ee8233048234b4629902b099a2a3ca778d5486630eb43a783cf066115fe395808f0ada556c2bf905d0c3d15fe2bf902b17411caea368000866304d43a78b870662554c2a2461f9e2226dc4d984c304a3229c4b9408f8002023c128946d26f220c2128c08f00020eb45db8250883f156c8394251811e0004a3693791d160944758820529fd0946000946d26f2023c03796db04a23ba43dc8ad0866b1ad462a4303805a107a128c08f000251b49bc96db0e561ee4168957325c20cd442d8065093a127c133891084571d3c2e88b8729f6197ca558db680cf168c033408f8fce17440478303043208ac037861f04a1198e1e5896687eb1ad47ae43038002023c3f383ad00de5b6c911874f0c3e348c3d981fe811f174400083f7011e0864115825180de0902115d4ab04550906ad390ef1e25023e04780a904a23c4400083f507ee51b43f389b72db616fc2f388af20d6419c62d8241129a322449f424180023534a0e8bcf2782569c78987b3039e378a047c00128da09441fa83f70fce0eb403796db0466322c3c483030f66569c8c38b870482198c5ec808e86071e24b6d806f1bc63a9c68290db043a0c0c76f4c8b8e9e322c3d995a699173a9c68282051d09094600083f50fce0eb40c88c8b24be15942da949d105606b4199823304a1322e00083f720ba17740378c8b205613343d9976c9cb71d149e94dfda15a47ea6fbc7cd2be937964d993fb129d373626189a692cb24a406b89648dbb2504b16892484cf099c6e641fd9d0a07f4739467d8cfa194c38286dc9b6f174c3ed854899371a1c64d41ff9d0a3a540ff8ea69b575aa489446638e9e482496888fd22d64bb2198c5d10a8a1504a6f83310cc6165cac64d598c5658da6aace832d4a3a926a6d54f236201ba694c4d31a3a343c0344d1d805a00a42844d0f809e014c9ab4cb78ba234b25e7c5d1220a04e48ba4bb7a65a1d3a0f0c4d30e6a078432e8dbc8ea7591412f41e18e6e0784b43961f0f751a961cd86a50e8a150a36cc5830b0236f2108c6d90ea608425b7c78526ed2b4eacc8ad3040e54f2569ce7503f23a1a49ac02d1269224e44992511aaa08247a64a8f8bba13348158a8e95a34ed477882091a212b3e0ac8cd4951f3b5475282071d0505360a68cd519fa058c682490d8c1a4a0a47bc5970d4923be30888c78c2a19d2446c3630f3e43aca6e484f9f6e3b942748eb68fcb32dc76347758b4627aa3a7d0ad27824dac0f692052a211cf639e8f3e8e93125c2ce472b9f5236141008f5e8db31d4c69446d59c2635cc0a98e5a8da7458402a941a8d8f14fc21486748c6f097c31b82588287079c0a191d08d4b16543a3839a80ff004496b807e8ca3168c54f4643844a47d22dcc5490f3a1502209ce9d0e8a5322181cb870f661964a5591cc85035a2c3e04123a15a1ecc3cd86592d5e1512000c123000209fe9f0932084f7115c2258d588493156458841458abe297a091c001020f26643f789b2812f025c3f78dfc812f2bfc3f48afc812b04e416940678982229a025cad3080e2b42000c99900ce012c0009581012a1b1c15786c1012e1a8ca28872f0ce2186204bc0b5020e3ba4477836b2db5025609181450096019c000958117d62f9c43980971e22174422f8aed04f6019c5f5812317ce2bb4124814500960004ac0887304460ec404b85dd04b6097c0e880950db209fa124c123028a012c03380012b022fac5f38873012e3c442e8845f15da092413dc6a50d3a1b642149559095e09ec05496fd097611f42b696dd1ea62522124c06717d6048c5f38aed028a012c000958110e6025c2ee824903a2093436c8d7f04ff) (ReplayFast.packedGroup 6 0x18641c7871d292902160c68961131e2604110808525c5295e49080010d021f9c52b8a5d079e1e241b1932d06fe0eac19d833d24aa52aa52bc0010d0217443f38a5714bb253c1e584bd0abe297c08a898e94af15941e7878906c64cb43e18b8906fe439c19d49dd87961f1cb5c46818d022682473d08d214e47aa415c71f26d11a0625e89730d020004415946d136d20ae2d188a713651a064b9800128da1a0447380470b4616fc1e585e9174622c43b388392db620ac50f96e28d0300044ee87ff008e295c1d78f8d187a3ba403787b92d6a1a0252bc04712c215e44588839143d2776000946d0af222bc83584dd124226dc1e5894f221e27744c74a1fa5c624e2501ca8b1b8a280a4eec36313b9284e1e783632cd20dfc98649ed867a0dfc1fe49e98ba259724eec20d170e09d232fc65f295527463468a28939f42b4a6f49cd8bba157c4f6408d970e02324e4d21115cd09d6833906b0ba23494b098c750b2609d24dfc93725c6257a4dcc93b0116258a000c001134125460aa927680ff451c03f490b8fda242a4a6c3c1185524fe3f58f4892331fac83a483f81e22772296c5a529d10bee2e4883e800311a400042038a5a080a176c2fb05d9245e2a68c128ccf1fcc33344d58f96135210bc5af042d1d1e1e3874692231fb488348d3808e26b2462c7f319ed22d61d5909090e30ab48a2485b87ae2b1a206c6250819210e2e896cc907f15bc7464831877e2fda3aad1f92b2d1d1e08c8e428e5716b45304725877e2972390c3b10ea917162e288428d9f21e42434001897a0002307c3a12301174e1de83c112e91196023895888b30e8c509440b86aa0e7c6e54289869e0a22115c5c111fe21144588c75276e584c62d85e70ece1acc08880a91db506069088ad6811b1744a8d4085875220fa000c001011a02143f687ef15524f84553408d800202340429321077a1fbc3f3818104564f848888b0715ce168c08a814484574f845274181a7c227da042c00126425bcc046800113ce28f43f38293077228243c091110ba62b5c08a8a5f0a96156c3648b650d9e2bcc2698cab1712587c29f90bd0f764aac2864001811a144c11584650c1e194404289cf145e17041df85e91176220c9918aa9151a2a7cae3865112161d9c0c086b3077e17042f488af20d606d4b6e81111176220c45a887101522a842ad800114ae0e84a1f815908b24822042c651010a28bc2e083bf0bd222bc45888bb20d620e444181b508162812042c9d1010a26fa30fc2ab27c902161df85c1139a26e42d1890b0bd25b7445788b1117641ac41c8883036a17b4bab8c470186010caa4801d010a20ba307ca9d08cb08ac04684650b465bdcb9896d11b522c22232c99908ca183c2df872088b3108422c460f93321194115808d0c1d104e3c484128c1f29442e0872088170e8c2f68155287d102620584090c151196115808d122e1dd41de89c10b825b742f480a9115e22ec8358883036a0b4c08889f91396229c42b89f70c1e410c4eb89bd2b8e31349ee422b845611942e083bf0c3e19442f488af117641ac44181b50222273c60f9323152a3064546461f88ca08ac30f89eb0f021c94b98882b2da11c961df85c10bd222bc45d906b110606d460f932302222b6c60c8ac08c3f08ac232861f0b82168c390c4b70bd11c4e15f833c8c3f0efc2e085a30bd222bc83581b50222187c4ef93e1183227dcab389d68c3f17042d185e91176220c9f089f705462f42267c0c3004511960468a2f045602344e08465096f22ec441848688cb157c2bc422b84562a72142c111183108aeb79808d050a28f41e485c10bd222bc83581b515d6044465597710b8217a4458889913ce32ac60c91110ba62aec57980db080e13b426784b704564742142c2852de617042f488af20d6279c8878ad6850b28f4046c9731332011c04689b72e4e5b2c2328960811b011c2ea83e1011a05045ff94fb29f259b4142872a85032bac57f8a0f15e629c42df82808b73168c2d089e88aff0364a0f44ab85362722140c5a305010fa614f83e8890f0a7c9f242d3877a0b4a232c29b22ed0b4e14d95de85130e8cb154281811636b2046c08d1fb909a62668e928423267c4d186b512d5081e838838929c62d0a058d5810ebe1862046c08d016224fa101d16b157902363f3823308ca15fc2e88047011a216c9f0820329625a9c05f95c32a9a0f8c2dc888d0b06164c2cb84d30e8e22dc1db839b00f6439439084ae840702341038499032615fc42d93e10fce08cc10196851231080e2bf885b040e12ec9f087e70406152c2bc88bb110626dc4cc83312ae1080e2bf8465011a216c1038725017217441b7820316a607d43068280840f023405c857f08ca081c1448269118a223425542078afe119442d85d1008e12bc33182070f66159439897750955081e23285d1095e198c2c9905522aa15fc42d80472d120bd41038dbd0c321e6c10894290e6109a6046857f051209a43db8565095509a6046804700f615fc232885b0d7e0a2409c81b9017202cc0c993e10fce08cc2e8968905a60e6c1db861f04d1023623285d10fce011c488893f27c220c425d87131cf616e40889727011a5b7c4a88487128920c6232893f143e4f843f384b30d665c9c418856511a524fe2bf885b808e1774266885a922311942bf85dd11b648fc402813f143e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x3072128c4c1055222220d9c19304fa0d7c0d994a2844b1fcc36594bb29a902de05b899883cb24cc971895a83a3046408b8942816f074405b8225133201b49cc806d0bae0ebc1ea87f727da3d6442881c92d6a07941934225816e168c56889ad0b7a15542f388b11072287c50940b7816e26640e8c8b500d902de27d806d0b462b4405b81d1076a26b42de85550bce22cc419898512f204649088ac1128a26541f085db182d07462d184b715ed02de05b909300d902de27d806d15a202dc4d685a3065a15542de85e7115e41ac1ea81490b7614b43fb89432a5e046423640b795a201b427d89ad0b4615542de85e7116220e44578869075a07442ed89811b8a2144494892d0ece046405b41d187aa09441a2954a83671f241d881b3044a0f6c1648193299207440e7878b2bd2516c476847692cb14b451e44b78aaa16f42f388b1107212da27dc99927d601b225bcabb1b8a283a128c5bd0aaa179c4598833116220e4128892526062502128c52d12ca2f4209ec229050101b603689b6826f16f42aa84b70bcd01b662682510b46322c5fb8555187e32e45ec85a30aaa30fc45d888307823f9c16483b30322168c2aa8c3f1176220c5c98767174224f41af83d909f6436c09b813d090e254c3b993f706024dfcb0b806d05d932e62d18555187e22ec44183c11fce168c2aa8c3f1176220c54b8926945b121c30f8a2c993748b427d4c8b989a09442d18ad1135a15545c9876d131e26b42d185551742168c61f88bb1106121c4a7897303264ac2626c2510b462b446268555187e22ec44183c12ae1313625e85bf0b4617a445d888317e22b22128c251133130ae4ab92e3125d094612889b69473046408b8a3898271ffc6d845e387a64612128c5e304a12f66457906718d2263a290c76d0a412a2e8ec92950436016c8b695f28bc72b444d685a30b7e15542f388af20ce31a41d785e3098226cc3ff932d131d178e2d18ad1135a15545d0894f0bc626cc45390b112e5178e2df85a30bce22bc8338c69131e0ebc9ce425184a22fdc2aa85bf0b462a2c2f3435b90722972128c4bd17ee16fc2aa85a30bc622bc8338c69131e2fdc5ec85bf0aaa09441ad8bff127109462d1825113652ffe7e9898097b30acc1d68bd907a64cea5fbcad113592f662df85a315a226b42aa8ba10bce22c441c974115a226b42d185bf0aaa179c457906718d22e8451b8ad1135a2f642d18ba10b46293c26088a7145e0d8c84d4bd9875a168c2df85550bce22bc8338c6917420acc7798a3697a31554b2c4bc1a4be2bca5dbc5771dd12e861e68c3096871f0c19e833b0ce252aa296c3c91861075695883990a59050e261857882771e241eb819107660d7c42d82c92b0232a40a187730c3204ec9fb95d103aa00441808b3984520bb2584c3bf226925463f68b0882bb0e8c2d285c1077e05742f38dcb12a23c7a56dc3bf074244d2568c00113410a9e1539694845720e41154ac78a7a14c43dd424184822a1a560c34b22f10dde34682a906ed02d615891aa8003000485880b49427249c981895486ef0e849c98377047d203e10c961e8e27101c801410593964b8c4de40b5924204143f38001215e02d2120c7ed14e102d60829321020a4de400083d1020a1f9c1588c6105ca000405a8240820b04149ef8000820b041481585dd020a133402386ad18ce3b5a082c94f0b46170408285e7000202d4b6d4105820a011c00088af1176220c407906b136e0f344cc96cb129a0fbc1a282972c761c4a407c5c1115e41ac88782b10ffe0ebcb34880e90e3419c8359613242a0444a6e480fa0ce41ac5098ae885030f5c8a041058b46000408284bd0af217a42ad80b5101d04160828047116220e4ba041058b4600042e082810bce4234082887102ba02d44994871800202d4bb8410598da1ffc05a81048503000402388710b8222bc835910f1176220c83389b718ea584c1408767022212ec4c78ca9016a2ce2140c5c120d6443c02383cd05025c24a1f83ef068a0a5cb1d898e8503011c05a828090e31704457906b221e168c1588c6d0ffe21c4038836314192af651b834f2eba58aa554ca3d0fda294254fc9fd25c628a254bc359188d2a3e50788b110724b8c538452d86be1c820aec3a3151e14b4a1f883702ba2f02547c5ed074614b40b1943e951b03645464a65915e22c48358839221e4c0c5594a5ba6064b8c5314a13a42a42a413a487191625c4c45788b120d620e4887930314ca284c52d435b86b621c2138c3c303c609c2042c4c1224500064b99727000251b404289b6951b04545cd423fa5c6022c11f4085810a2682340c83923d50216340808526b5051625e814494af47640844713929e54544c74085810a0004037871306d2571cbb5892113520194ab6471380de1a0425e85d1008e000404283af0fce1c4cadc941d25023e3405493c12d6a0a5c4b08921079616fc2af85e5115e218413987d1002e1e943d18f2c8e2712f402383cb0b7e1f1c4b08221129e24844c081e1031e297c1d285e502220454457898f10de0f3c3c483630e2502161e585bf0d021f1c3f3800114ae011c04284bd151a26f44e589ef25c615649544a8d897a16fc2af85e5151722c4530c839127229769718960810b011c1e984d30aca509c52e80851271297610c85652b020eac1b4876118c21c7ca4c87c526d2) (ReplayFast.packedGroup 6 0x1fec5e685cd22021f240c885b1171a37fc8ed84970a4d0fa63fa80a71cfa16c41f444cfac26133c62d4521938212a64fc89f3090f55144ef43e98bb60f843e488db0952527a1e3c3c52b350d2e1a5837394264c0a13ec119022e28d2113c7f306e506ce1af82c9032606cc13e8227298e1d64a6143238aaa16fc1e3876d064615ec5d443e78b4a2e82191cc690232148205ac359122101f64d0806d80da02d41f2807d020d07de1a78b9e80fb01b43f381f716ee01f20a2c34f06b501f64a78ad100da1f9c05a81f70646051487b83e70bc2177c25d8f7d022e211c40a94b50d92462c2eb837d0ece148c21084af0966455403e947887cf292c53f90af27da2a8c570834f183e41b41adc3a1077a49e20a2c5a3028a17144a741458b46292c1df8145022a42d20fbc0b503ee01b2191c06d016a1f9c56881f716ee07dc3f385a306b60f9c1f4832313f90fa625e85550b7a168c2e285e51fbe28a21f3c5a307ce27f487b85c487cf43dc1d182250aaa16f42d185dd0b8a17947e98a2f117628c41de888306e628dc1a783e886b7168c5258a1d077e12f42af85c10bba3f4c52f8ac9022a0dcc5704323877e045c0a240b580da0c8c05a8106864716ec05a806d06460cb49bc43238b7601b456884870e02130419189ad1272168c2de855506b50c8e26087e717321d9c2d189ad2a4a16f42aa85e5115e21a449c898f07ce04641a88eff064625ca380c0b515a21c044d684bd0aaa16f42d185e5116220e44df4701897a2b442dd806d0fce26b42aa85bd090e2e643b380b50b46179445788692a4a2b9c08c89371fa60d444bf83231dfe25c22ddc5bb090e02d403687e70b462b443808af7147a155408b8a030982297c1e490af1539280e05a84870b762bf4380c94f00da168c5688701098226b42aa811714be0f241e287e727da42bc54a4701875e0f5403687e715a22c542aa8117273e05242eb88510e020ff22ddc487016a168c56885bb15ee15542de8a3d14062bf42608a8f0bc9280e568806d016a121c2dd8af70aaa1f243f385a30b82045c50284c114be283c1e483c51fa62a7456b8a031575281605a84870b762bf2501cfe9274516ee5158ad100da26b42aa85bd0b46280c2dd8a9e940726b43f38a05116a280a32fd0e91ea2197c60c4a03a7da280a502c1170aaa16f43f385a30bca297c45883c9107229748578a0494572b4403689ad0aaa16f43f385a32d3222d451585bb146237144fe4a2b8aaa16f43f385a3022e28ac501c5bd098228b4423886b108a20e457390af06a2045c50185d710a21d9c1914a2da21e2ed41e48a929457297c2f283c9078a28345328eff1529121e05a84869427035caec494387564cb2243d37900d902d603687e7016a2ddc243478b8aee38aa243c06d090e02d4a2a8a3d090e2b444d6846d016a01b43f385a3296a0ee40a244878ff202d2236c119022e28ca1b9c2c907b61e0ca5d835f16421af43618eaf0aee2d0a05ac06d090e11b41b980b5264106ee08c876d211502d603687e715a23e3405a83af1ed24cb41a289ad2d6a06ec3c548b3a14a422a3c5c78b097a15542de85a30bca22cc41989ab1306036c0b4811915d11e2e2d189610f1612ec4c7898112e654240e381e31ccd1e2e2aa85bd0bca22bc434889f12861e2c4c74943958a1d1c56e41bb875e0f4c2da947728ea518c0dd48ed879a2bfa416c1e722d91d461a88e388e031e94715446d890e01b4568870108da1d423c5c76d02322e723a8caf9141e2bdc12085550b46022c1d485bb033d11b656889ad0b7a155423687510b4616ee41c88b10b7511b62aa85bd014a1e2c2368c6d06d224e441684bb2a1225844c7897301160d440f18db28f1730f43c5482d8b460d6e2f2835b11611e2e49c836307a6168c0c68a5b106e20ec419896113020ea406b878b02220d5c0b4478b8f8e06ec17889730796088443782bf2b5a0ce2380c48700da2b443808241141e2bdc55492e3106e41ac7ab8afe8e0301b43f38ad10e0226e44d680a50f160eac99681491472368a3c5c9ad0f16368c08b894e8f17052410d836322fa369c6ce815f224a330a3a8ca8725c6288a380c9ad129e24e44b087511ead121e5688373090e26622ddc4bd0bc913ee1d8819307b20d7c164937f2c2e0c04a6494c705da1e1c64d44879a320f4c4d69185127212f41f3446d8b4624e44c0898f078e1db408c882c87cf15542de8bfe86e72b444d689b7129e15542d18117079a12f452f40b790962414af7406d8b462b442438ad100da02dc23684fb0bba1ab44d6855506e647bc36d90af0f361e744d984c1099a456a1b9c06d0b7602dc2368ad109f626b42d18327115e21842aa85bd07ca318c1f8905906aa1e2c2608973077a3c741b983e705a629aa1f3c78328b61acc38083e72c963d423c5caa705a62a122ddcad100da02dc23684fb0b461e2c19388af20d63df455e944f0b751e2e58a8a7f2286292a27dd4710fe6168ca5a94530772121c2d184fb186216ee51482d3145d13ee53f82d3154511b62d18ad108da121e4408877064e26b2236c06d016e11b4a4b848712e512de15189b288db02dc03685a315a211b44d685bd0aaa179c45788bb20d6220c7be8a2d23de42bca27879f0f3a575c51b4477a0b228da236c7f3044a52d49f683b9029226b46188e37026e046451543278b7a)) (q (ReplayFast.packedGroup 6 0x17645c39325063d22a629d930911251a06458891681fb1d7c59840b581fa22d405a40fd81fa02d41e993c306d61a044548fe3199252cc0e787a715a502d605a89988d0330f41e982b720c903f605a80fd0d0128fe3de92bb275d1a063408998943716845e0473189a25482340c3ab06d21cc44de85e30d020f4c86683ab0bb256e488295650166529c6078f1b2526540a398c3d300fa470c49c468187a6470a2f1cad10b6e498c64681ac866b47ac54340fd816a03f44cc8c3d26f108d6277898e81fb03f40cdc07d124103f607e819b136e0f2c2d2848b18aa1ad44d9419b83263f944db85a5079626ccb6d833481fb02d407e8235135a1a0426385d90b4a064c4fc8a8715fe178c5fc86a3056622c441c88990e622c4426880d9033613b40408a3e8e63131c3629401063e10543984681935a0f2c26385d90b4a178c62a86b328020c7c05c868121ba4a5c15989988d0330f453845e38aaa279c2f189ca846b26dc11a89ad2eb6304445889a90d02248211ac1930bb2131c3629401063e02e44d690dd0ec224842d2855506463f844c789990ece0d8c3ff87bc81fb02d426380fd13320da4a84898f00de08d449049018cba373a450cd1b01de03348f246c58d8a117c26a9369285a103cadb41438ab2050a430c7ef13ed20669368ae718d2286a409c07d13f1170e15c8c631d3d120e78886b92e0e4422162c8770bc903de3b68c6911422e72067c29f069a22f205ac0b501ee260416288d31152033c2e185bd0fde064c4b989391e22206415183a3283e1ae478e80d10a96153426089a9090626822e1c5bd12e626dc2e18938858b25cc36f83e518c60ef43f782b9058a2184b8483ef110221dc43d88a30326258449c8813283e26840688fa7135a304448b854b090626a2430c36b17c5120e3b08c6a858b1b7c1f28c6305721fbc2ee8c2281ef25cc4c089b3016a0b141b580cf01ee0f9499088d3077a26dc49c83a3090632bc4838883053e0fba241c7670eda3f344c7431786d615cc3b0949321761efc3e282cd0ce21e4207bc4831e9603dc55c42c5930226cc1f282c5016a0c5c94c80f31a2a0ecc9ac89ad0356160483c94712e4e5b2c1de83e510c20a6cbaa895b17b2245a430c5bd07de442443c854d20ce1f5e4d58c6913110c5e05a836b077a0f9418b848312021fcc33389ad0e3e16f42a596c717990c5e14f8961016a0dac11083bd2d960fbc43d887910c2419c49c89b7031a30e43e385bf0fae32bc1bd89a10d661d9cad98fcd01520c5c4c74be3a53203cc9d88e9f11b62f8c8d1929e97c74a64bc093b0979b5c24b8b9108971b0ae46114ad58b7a26b205ac0b512410b0e2df893f03670e844e540b5930202d43f7807d12e60a8c1de82c3136e2b5446981b30b7a15544c786b9069e416408c893910fa1e34419908295ab1fbc03e83bd05465b2c1f7888110ee2b5449c8b8d135a2e7e2618baa971b571cb6d814295ab5b2c1f7888110ee21ec41c896123d6507c5fc89a901a226b42b3c7612bcd0b0e3f785bf191224fc48283a32d9621dc49c88d3122e50c44d440b592420b0c4d983e52c9a4c84b2685d300fa0f644c089b706be03f44d68555016a3014aad89a9064e134445785d9098e117c2b340b5816a24e235cc5a52a591ade120835906b5159e2de9067113e1f5c65786b30ece12bc8fb92d0858726cc1f2898f05860b16a389320858701f41619471136d0b0e0c985bf064626b446985d52d965414440887708be423411990d3135109ae2b38ad48397171c3e383c904420e94971883720d6419c437961318b60afc16282c302220cf43b387d90d721adc13581ca8e5f4e94984872e954f460c5534af988be16cc870916722390c76093965e83c70b040f1943b02420c72560c48d21c2103c5f148b384f622ca55ec009000a053a52ac7f314aa22fc8c5427b957a09ec3804abd888a11442298d5c949b37b46eb815b19a922ce5268d728413360481d82091eb51a3e02e8146818b031489e41bb83762284af745c3874624fa2d4c5ab19790c661d4822105a621e418c85a9075221e443d906b1072316cb099757033a010c0438083153d06ee2e181ba8c170d945bf423f859e03a49b041cb84420e9411f823b18b61a3c0e580ad0156182a3a3c5c30e8e1db408c88b29577277447f4a6586ca2992277c5a905924a4c18080d10e9613ba556c2bf26152a9e0ef93a50921037e06180df00452a7e06a92c48e9b23743a64a9d8aa22ab20e1c46703850a2e1c782cd051506860d080e12c492a4e8548e7b0ada17440f894de917b0f0445e4a8f85820d1c8a94a65826a54d2409c68d102502263f5808890e33c1443840898b8e0e8c2d583c1188e0bbc4188bc910f20224061906b004606da52ec2c92c19039e07380f7002127962d893ca90eb088443a49c5839e0042163c2c70005029e3fa80a687d32afc1f444ab938a12ac4f249c585460a744e24a5b882a12d251cc803246128d62e7931493a70d341a989d2816f02dca1d41e9876207a21bcc37910f228ce1de829f29d528b61e088371072215ca6c4a2b870208a4a3c423b811608ec9714a13877a0d1c1608c0306b528160548c2e94070a6c1a382c1112d26fe8c785fd093214a2487c5ab2ead1fee154890e8e033fe4817844d1ae9177e71e85191f0916ee6b48c9d18c9149ea1d89ac8a47) (q (ReplayFast.packedGroup 6 0x123401d8273016a20ac02384690d5a170400083670bba319c349907f188a03cc9d885851be252c4ae286b322d615b45ed8ee10316044418194db1d7613944d5482ba8da00ea349c04714c222c489d89b2891b00ec1398973016a51b45288067149d09ce139803b016a1a4c3ec89a10fce011c1b392990ada12323ecd46d26f11a4e3ec8273007602d44d09299008e0d9c2b686928fb309cc388803b12e602d43ec882b28da5cc44cf89a32056229a415c0b512e600ec38882730fb251b451289a92e2e26cc2ac83f5136d1f6602385dd20fe4a640798585276252c4ae286b30fb22f6c08894db13451f66023836707560f5415b83f884e709cc388433596220cd4511471d836a443c0888d8315cd0a4e2e097170bce22c441c921115ba29ac8f58a0c84e700ec4b980b50e3a2b444b980b50526107c56887e7008e1704139453588be131c2e8882a84e70da429a892104e626a229ad581098e1744a62917f0a6a4da2139c7f9136e2584ac0845f098e17441e480a9017e06dc4228849109620e4431890523d624e42db82730d6620aa139c369098e09cc3ec82970ece318430795b5147d20ae18f8b2508521d8ea168b2c85272b4402385c10ff2174426382931fca556cb6d85e7115e23c44db471da8da4de40238ad107561c7426985b31fca0e441b487610aca5c8c180471daab651b42e096db0bce22bc8338de48e2302d44a746718ce21c4438e92d50c311a4e3ff848d8e3e50acac085d1098e20ac9b480bf2b760c7c20e8429285a1232307c7330e6a1196338942c863303442b34293a8fa521a13fca4f07ea294201dc03b135909265dc89a48077092401d8973016a266413f804715a215b414989b712c2168c14d84bd0fc509fe568856d05262bac4a88aeb15a215b41498a4504fe2b44629831884ff571c46996d121ea09fa18ccad102a224c44ce84650632268a13fd6f90c1e1192124c9ad007609fc12445358ce65244297871e883f117c2e8958109a615942d982190ec650b430c936911590bbe11082992741092601d8973083e14d4177886511a61a4c2e893e1049223c443c82d30ab229ea358c9cb02ba2802349c8650792170414f8bcc85df00ec4b9841f07920644ae385b70ba2131c22f82331be6167417796db0d250bbe2e885b707660bba349c4c70ba216dc3588d31085645fc054955b289114d601d841f0a6a245443294430ba24f842e085e7115e41ac83386931335219626395811fca086402388648a6b25cc1e481910766571c2db975f0ba2131c22f82330b3a37cc46282ef86d615b40798a3b035e14d417748c58ba216dcbb894490d6234c405493ce883f00ec05a841f14964f84554441f816a292c01d9581083e234c2638fe504322196a169486883f00ec05a8973147a4f844698f67111e22544408877187e2942177c0992dd245fa149d5810fe61e044628a090d7a02c430c86730f75076e3f98b5a81fb16944fe403b92e602d401d841f162a1f9cac080fd2b021f9c04b87c90f0244441498a0907160ee45768a4f15fa2b9c0ed8a2105de2c3c2e089f7139a0d3c54641db83b611662e089f7139a0d3c08a8c1f173641ac06888790f1a0d6c542441f8fde2bdc3f39581083e03f6568836b012e03f4504441fab021fbc3f380970f9244441498a09147a2b5c1c583b915da2bccbaf841f13ce0bbe1b580fd81fa0bba20fc4c3083d076e2b68a3a807726b44d98973016a266401d8ad103b6290462988df15a215b41b5976b14222194260845891bf5cc4568856d06d61e0446f8c532ed628441d18459142e283426184070ab231f47df8313200d2846b9882a3144d219650882a32086229c50c8865142929060ed82a32b8e011cb6896cb1112274626089a083b7076c15183bd13fa0e8c1f7888110ee2b446298c1683b72b442b6836b0546571c079804705721ab42ee84cd20565dac7ce8dfb1f323de44e884e5148100ee4a7803b2856076cb8b88d3054630720edc56d06d60a1c119845f0ba206441d985b7281a03cc51d8047057216740d787810f12470429c8099030e5ba49f3915922fe45ac20181db225100ee2ee8c2311a600ea611cfe50ede20145f3403b8546253c01d9717183b5c24513c4c3111100ee2ee82b9144e00ec4024c178286291a51dc287076616dca0680f3035e024c04c81292835289e023945e8aff27042bf89fc91cf2524ace8924912b1684523488f85a628a2432c4070ab23ada3b7c7810f9217443b0856515da22545c49436884f29c44f38af311ce283a01dc781002e1f3c22f9581076616dc1f986b1035a529c01d842b1d221934213888f10ca1dbc39d8e9b0ebe1ea459886d327cd28961198cb6853b0a74151829b144d0a7651d829d14492ffe59e87b51e7120ae263836b0ada560441592a289d70eac1b580f32146303c1c392f488131d2c20484ea97931534b814b438fe60b2460c878307b604445a1854b1e3d037e2d283bf0b8222bc458906b107217ac0db80df0bd92d6e1b588c505de282435e80b081bf037cbab42ef8ada2d6a08dc5c120d6312c2f581b705de2f2408d8bfe98075394acd4a9f875226bc041819d003a2a7a5ffc01d00452f8e62a95d52891089e3f99111044d2e366318b8c97830ea490f4885a8224a2205ac973016a2602404c5d9075e221440495b8970f3ca49538d229573) (ReplayFast.packedGroup 6 0x1d8484689a885270a4c2b2856701a21b0c2d28a0d0abe130c44246c39d1220dc2af86c28527157c149475185fa1e343a88a29045a03f452589fd064e1dc44588ecf10722f023c8c78905920da41d5875f2a26074c2b290de8f1b0bf43a8816914951d4617e8731145216fc3a84771828a20e4458908d148d1d4617e87510ace034426180fd0bd222c44fe883929f91d4607e97510bce22c441c81448e630bf45284725877e17042d0908d186222ec4648a688dbf3df483691428d9f29ac90889ca8d8753f44de921114191ade16483ab151519067f289ac86030b2414080150601188651187ed141d181eaa189f88c0b216c3af875927ee4a3ca1686c125a903be2d984d701de228428791d509fe0c122e2d627116116ee6b485bb193a323c64144e58f6e4312255c759290512363b993f688b31eb4182421da33608741fdc155159d0876716821d19cd0d6e1d485a503390c567d486211f710b361c782cd28ae0a3217ec2d521620272151c6110c1a1e4204ec09d124109fe986892284e716944de409d813a0eac13987e7265a02d404e807d12e600ec139827f27ea144c0a483690fce0eac15184c707fa0e1c17e87610b664ebc41e91d5271d0bf608b85551c56144c2ee8576854701f413f851302920da451b8119098e28dca84875084ff22d49bc42738076155404e83ab0b7a144c4b980b500fa0da413f83c9022e2ed4296884720d615ec40a88af17de147c2bc8767084212ec15183cf059209cc8ec92951d9e3db4ae8805b2e2e2abc0a382fd2d4e4bf425942a3879214b45da884b120a16842d28513116a0b0c18a93f5054628341918a22862b144c92f881914450b0e588954515b909fe04e80b512e600ec1d582c3273a4fac2aa8315180a03f413f4315a7d6155444a827e85fb0b241b494c7079e0eac0c8878d29921e1c7b742c3813a02d401d88b502d10a8e3b087ff06d20eac17e810122c60c141c382cd07f650f4a40860d0f221ef20b4ca37064629420a2c9fd148e47ac514409d813a248209bc3a30aa64bba04ec09d0dbe00ec2898973016a01f423481370fce26641de87ed028a138492f876102d208bc1d886a3129e045c5da884510720a8c54881490cbe4dfc9aa8a22854738cc3028e2e82d302d44b9803b013a04dc4cc814524be1fb41de87e702d22ed483588790d6e00ec4b983bd176a41ac43c88451072045c03e97090ec213842aa8513016a17741138149062a38ac71985a50bda5d5c30385c501a2020446e84bb16be239420784f105461a6445f801729361ceca16864114661dc20b4c5dd0aaa2aa45148227146e04641a7835b10fa20cc0b541458fda0ef42ee8169176a2114835883910f20b0cb8b85c50976051447d8a232b3a2c420a2c335044e0c54ace8add028a29ea18aca01028a2832161c3bd02d21fb403e87e70aaa124c0688db5069e1774161830d8b420a72161cb11044e2b7214ecbb5108e20cc4228899053905a603e85550bba2aa45238227146e04641a78169211e27f20b4c49320ba03445148169106a0d6a151d0e108c2164c9be8761117e1f74a4d86c315810a765c281b38ece144c2ee8bd127de0d143a585770f7d04de0d983bd026e2ed483586ce826f06cc14e925f01fa04da14ec1b300fa225419388b1117620e4441829d20ba239a14ec88f036728f42968a1b1229027601d8973016a06cc04e87d913ce0a744fb83bd0b7a0a8c2a986b913790a764f387d924be27044fb85132eb627bc2d0872507ea0444090848c813b01f414e87e7061a025c1e48bb520d621e404e87ef058628841d1865f14662b9a161c7ef061a0f2404b925f297e116204ec30d176a211408b855500fa027448a831514bd027644c830d24be02742db878d2ebe03442728a5e853b0b0c14e84ab02ba3df48358a21115e2e7a255c5550b7a293c1de82a30d7227f2161c29d122a259214ed05d00f906ce01d85bd12e602d40d9829d09561f644f383bd2e120fbc43c906b138250ec0da89f702220b0c246c9f91832277a14ec1b30a26155414e830d012e0f2408b8bb5108a41ac41c8879091a1fbc542835b069e52fc573448d812e1f2418687e700fa283c48a8707033a067c52f952701a2020425d8af30ec22d7ca5f85d715f20524216922717750c562618afc853b0a742d280fd122a280465983c915de3df214ec52d053906ce18a81b30e62497c04b848c836706cc3ecc86113cd06ce25583150792279c0d9925f13dd06ce2de85a10a9a06cc8844731862a497c24694bf0e61116622c8ae68e63045c28981490572318c71044e589765d7c5798731223912361e48bb520d622bc43c852d122e5d7c1698a7a862b2704186829d24be2252186ca4f0fde28f214ec29d064e22ec44196d3147909ce06883c90b7a144c29681170af62e6c5f783450ece4b4467d90da84cf3c7c08889f3162e48445d48f0115c100ee4d68001807609cc24680b512e6011c2728961129e1fe4023826708d200041b387e70ada1c7cac080a5079217040c782211272022c97183a9106e41ac0db81b5015204446c1898f136e1f1c437830d062a4da44e78db284cf011c4b087f907921704234800106ce26dc349906b20ce09d40db81b518ea436405481110ece1acc8ec90ad0ada1ffc13387c30e5237d2349c837143d1396023846909d60002246c03b0fb2)))) (q (q (ReplayFast.packedGroup 6 0x3bc2b380d105aa027402d940301d60bf4636925f04e627044fc814503660f9c41b40ef80b61774077827f01d6016c08182d5013a0bf463680ef03a72b542f388af138227e41f381b281df03ac02d810305aa027463682fd0a26500c077813b036727044e589e713f2277c1d0932b187d03be4e089e701de27e20a2c9cb06b626f2077c1030b82179c457906b2c26316c02183cd116220e4b848bcd1b964cac14b83452c7603ba081c5a113dd03be4dd89db153e270a075c55f00b603ac3f382fd05aa02742ee8c6d01de497c24980d102062aa40a281b30fda0efc588830d135906ce16a809d0bba0bf4636925f092603443f38103155205145798af72ebe23b414e41458b8204ec0a287ed03ee2ba20a2c5c118da2b5c1e2811506a22e6a081d25f0b6e0ecc1ef86cb14124f5c59090f90efe50b46e388bf0ce61cb424d806f0aee06b46828edf08fe0bca077c05b05aa027407587e701de051404fc7610b660f7c36593d7164210b487c858b0b1a1dfca168dc7117e19cc207850f092218fc0818b39013d051602d82d5013a31b499080ea81df03bc02d80eb05aa02740a281b30fda26b47be88451072514c19a41b385aa027402d80eb01de05142ee82fd18da074c08b81b3044e05243c541b3822e5c5c2e087e70c42090457980d923d620dc41d889f1066226c0d9908a83a70b5404e8c6d15ed05166368513280609040a287ed066a20dc83592890bd624ac18c41458fce31b4a0186212b025c5c2e08af323d620dc41c906b11624a242f284bb15ae0d7c42d86050f1250b40e987bd070219cc33892f281df0bf402d82d5013a31b407587e7155203f41ef86cb21e64f5c59090f915aa1dfca168dc70fbe19cc39684bb093601bc2f288b1107205142078f7481d7157c13380eb02ba1704077805b05aa02742ee82930602497c24984270b422c441138322884f17040ae8301077e4844a048c311e3e02a408895ff294e0c64164835f10190c66574940315c10c061df9709226a28349c68a22852703ac13380ef05aa0274180925f052616841918a7b02760e845868359213d0a4e16a809d04ce03ac1808493077e17042f38b9328123c7c45d87670152044444195ff294e0a4c7f386ce86030efc0ae9709131628341eb82c906be4c341ac923c81d7099c077805b0bba03ac57f822703022b5c92f975f2421060648a818081d7099c077830124be5d7c90880ea860303bc48a8267079a03bc16a809d24222ea478f8767022232a456b40eb892603aca0683cd05aa027478f94491752044405487672bfe004456b829387ae079cab0427f8fe62eda133c0ef00b60bf416a809d0bba099c92f827f112a28f45148a510742500c1138ad5146e0eeca33427f85fa099c92f88950b7e0bf40778a3d14520f041d082a52211099e13382fd14a2016c16a94530139099e07782fd147a27f407e85bf0bce22ec4418a9681df016c16a8c6d0139016e17e805b01de08a603e87d917ee16f43ba89f71382272c4f389eb07420aa41df84c1221503be02d807d13ee0b5404e805b00fa03bc9cc935281df016c17e8bf701de16f416a809d07a201f44f5827f1e0d03be03e89c080b70b5404e80ef0fce099c077805b0fce0ecc16a93a9013903be490829300b60c6424980eb24be03bca0683b303225d6c1148323084e2722114c2fd05aa02742ee83d705920d7c3b993f7060208a400881e7101a3d4438692a5100a1e1c0e48892884f0c8c9088ad70e4a2b72191c5c10b425d7c53d8adb15b909fe1b4906b2876277c16493eb04fd0c6649089b300b60a4c4d6855501de0c6460284c30af222bc8359289131d0c66aad81170aaa0b5404e83d10766064417e8ba1064e4844457889f06320b249f5877316224fdc5ce8f731ed90c669cc8ae88527016c07782d5013a571c09d955b131e5b6c90840ef85fa253a02dc2d5013a016c3f380ef04cf42bc04b40ef87564ea202dc05b13ee016c13380ef1442057457e40ef85fa293a02dc92106320a4c133832300b6283c50e86df1401016e17e826715aa16940ae842715ee2bfc3b0855524222b5c1af8f511832016c077814686470f34191857f141e1b7c50e457f8b4a05745d08af68633099c14982fd149627f451e8bf91176220c30f42938526170418c857f0d625c240ae83bf226a450c5118a0d10f22f1460c457f84ce109c3b78afe86330a4c2e0826705aa02741e68319141e2804b8491352286283443c83e787ae0b2497b43198526170413385dd02ba308c213429385aa027414993df0e610a4e13382fd147a28a415485dd0f9e0f04402857f16d2291a133c26713ee099c17e88b50526293c58a8a2107ce2c6a149c267116a2c6c17e8267149e0f342e08a21150a1c74422883923d60d6c18c8b0e84cf22d449087510526099c54383cd064729fc50085a51861099e149875104ce0c8c5118b170abe1694193921111622ba441c87711d9d0c8e5118b172a6e0cd2133c2930ea20da417e86c304ce3bec76786b7107203443b3835b2332045c50e426784ce16948b983231419099e1e68c310abe099a3b8c0d106b51b0e1e69717186226b2149c75105262a1c2e082d5013a0f441b483ab0d860b243c8930d293222bc3b0908d14f51b0e5008a6b0b4a415a149c751136e170416a809d07a20da41d5829305921e449869499115e) (q (ReplayFast.packedGroup 6 0x3c7c0da906b10f2074c10e97090459074e3fb865e839f0b5404980970076073c0e9421d9baa08720e9c22703a6024c4b983c914e25c249778a8683a70b2416a809706d6024c01d83ab2926074c48b8a7a83a70f3c16481d3115d089e16a809312e600ec04b8227039f37540e7422d99660fba113c3c9051507dea65971683cb1da40f2413b82762bdc0908ad682771704457906b0bd65b540da40d5877e0352049c0971baa024a06ad12b136502c651b8a5118d2292a049d0b1129e035404b94cb01aa04ec04b84eb04e6024c4d69453016207dc13f85c10bce2f644c841f7877e55140908f1f0a9a26aa058cad7078a551409093db15e9024e09d80d5012e024c05896d08127025c06a8273027602c4049898e816315b4ac0827306d60a1c07983b3281a16dcaf981af070e0e3c04c81332dd2061c12f952a8127035409d809303ee025c07980b1044e02a4b6e911f054a0d348a441f7812e04ec06a84eb2996510c0fb42278d9a09cc1b583b315261c24b0441f7812e03cc05884eb06d60ecc2e085e7115e41ac2b68aff079a2ea4b098767022255e4961818724b206ba049c13b01aa025c04989ad04e607dca2983bf045a29acaa28121044e3c7a0fbc13b012608b4a2981f68127025c06a827314d6025c06a80f3027608b4143836b04e613ac05889570ada56041d98241281a16dcaf981af070e0e3c049809902525ba40c3959504bf014414a87150e3e1b02120c5c112c60904bbb85e8848322bc45d834d26de21c209dc09701aa097c09d827320fe167c1488293162a092412042938742025c83f859f055209248c0429194fe29ac04b907f0b3e0efc09082491e3d09061d083bf1e3e4604090824085173c7c0908a6a84ff1534161427381e60ecc0c882c907ae1234624413b84be0f9404b80d506d615b409d82732da209fa139c28701e60ecca0685b72be606bc15e827284ff0e84815888904cf0aa44d9413b84be0f9404b80d501e602c42b6813b050e0dac2e083b3045a0af44b18871115e17a413f902a84bf025c06a94cb01e6097c81380b1135a099c66885c10bce22bc835943b15ad099e1ef87c906d603cc1d981910592216c62495d10955097e04b80d521620dac13389ad04be0af414588af20d650ec57f963b15ad0a2e48b899483ef03544d690b1012e097c539821d079a2ea4aa28f1f0ece07dc533425f86d603cc60792992c2a128452e825e84cf099c4cc427fa81a16dcaf981af04e70e1c1c78093013204a4aca818684cf025c06a813b050e0dac07990b1181e4a64b0a825fa4ae5692120c2a915cd08b62d08a7a844f29f42a68a80843b29b42a68a6e823716941df811a81c716941df85c1055244aca0f887910f641ac41c85eb036e26bc02180c3010e020c07180af104220a20fbc111269903564b080d52162253a06ac0d5127107ae1d080de83cb17042f388af031e3c7ca24886f00860b1a06fc2a523010356b8b810d0b82179c06a8265135231b406f899883ab149c4c740d592720434b8b85c10bce22ec44188b1107222bc8358265135e53f404389a9136603548a18999030226dc1e8809706ce0eac9ef87f7266a26b4a1d898f05923d44ac888fd21d102c61b595810ada1e0487986d70da2515c05895fb0f81074e9868a86839f153453d41b3a7be26b20c0d6130046316a0bbc92f077e3f9a0b4d61524ad0516090883081cf0b24ac880e7027b065c09e410582ee46d207ec1e5133903ae2d0891709a247fa04fcc2b1325025e490805b80b60b5404e809f0fce03ac07e92b103aa164415793a3012d03f602d82fd008e052407582fd00b6234c04f82d5013a03f41128aa900de045c0328ce681fb027c075810681df01bc67340eb813e1f9c02d82d5263a027204fc05b05aa027404f88d30aaa011c3e483b105fa03ac164887317ce2f5460c8f51105a551a075c05b00fa417417e82d5013a016c77f809f11a6011c2aa814901d60a5c07781171c6e38ac3ce91ee81df03f419388bb110611dc4a240eb85fa016c023814911a6155416a809d1dfe027c3e483df210a01f41d8822301d6020404d8b750dae03bc08b8b971c6e38aca3788870f521edc34e953081df03f419388b1107228f4bab89fc81d70f7c1d882231a56097c31b825928ca51bc34e94b705160b340e782ed253607ac959821c813f01f402d82d5013a0bf477f809f055e0a440ea88d3008e15540a480eb022e060471b8e2b0f6e0d6471140eb80b60b5404e809f11a60abc0ea82fd02d1027e02d82d5013a3bfc2ee8805299e177416a809d00b63bfc40282fd01d6027c2898117029238da075c2fd02d2027e469805b85aa027402d945301d6016c04f807d05aa0274636860681d7016c16a809d28a6027c409809f01d603bc60282fd00fa27041af82c905aa02741eb930d106e04144f540ef813e01f456882fd0a4103ae02d82d5013a514c04f807d13f2027c568807d0b725d6c16a809d013e2b4417e822d00fa179c457906713820f3478f8c7502221d9c65484a8813f027c075977300b6107c075891b013f016c16a809d18da03ac2ee80ef0fce181c1ef86cb141243e49eb8b210efe50b46e388bf0ce61cb424d806f028a15dc92f809e828b3b1c68284431dbd03be02d82d5013a03bc92f81450fe6027a0a2c05b01d60bf416a809d18da03bc92f827303a6) (ReplayFast.packedGroup 6 0x38c1618267015b0efc2e083a30b4a4604a0f83ef015a0374069887910f641ac41c85eb036e008cbab42c3936a0aa4261904281c717041d1898312fe24fc161855901c503f645788b1117641ac41c88830bd617b4b1686a10222034407e83452cad0b3607b894e858f1b2490e928d0ae61fcc52a867328521cb2161c5c10b4a179c1fa8087915e41acb0988b1107216941ad89af010e030c0c0d06b030104c61b28131030d0a4e0998dc885232f14655419fa0d6419c5899612823715642f340ad82360e8c2d283bf0b820b4c14d8a2d10f2507c0cf906b20ce037406980830bd606dc3ea8519015a20bc8f6411b831e280c17b811b10f10a2e1a98f08828b0d1c0a2427390f24dca134c88326e509261de8a2e84830ef47e3422d81ee27f2102d62d15e5074e1a9943e82770d94b5b83d7063a004207bc0f72162092404240f7810a51c407b902b01ee42c415c8c630bba09a207bc0f7010a04b60c985db09aa0f848f083e1027653b204fc12d2c510216042820503a603dc04289ad1b5e175409791af29a202d43b389b7045a1e242df94af17a61f5447f89071072220c17b809e845b074c07b8085135a36bc2ea812f235e1d9c4db973112162662102d1b11359074e04280f703261902042c1d301ee08149f1961503560dfc79e837d01ea311404285d921621a5c83880070066009c2b996bb11d21ebc3ab875d0f561e64b6382b526d20c5424f8734840b3cac0e9c205045a5ddc1208939031a08140528085012609cc0e9808b1825074e4bd83d306da4d3c3ff82b12b1e074c1bf860a84e709041168205097a16f4049897b13260f04139898724e25be42a984828483081449c80850126268c4c1824113364b8c61c883912ea21ec938823185ee2642116c961010a24e40c6822d07a60db49a787ff0562563c05a837f0482182c14841d3930e074c4b5422d8b7a24e42d2818d040a024c11885e9116222ec41c8883013e4b8c1ad89af045a268a118c5a512f625e40459413121d08161028960842308444cc422d874a1f1c1e087e304622532102c085012608b414583d301260db49a787ff0562563c05a837f16fe3f8c102818d0523263c0e98972840b0814494892d11fe071c45489dd254e302a145c98304830f4c1b6934f0ffe0ac4ac7897506fe2dfc4c88fe3286508b64cc8085136e1764a6b9079016a0846139898e840b31a484a4085810a08144db89b312c203dc63393e3010206ac1ce8c450b7a217485895b1016a318c4b4824112cd02162ec82050b7a42c483c80b5010a06341d389b7042208b44af897103a62632116d0b1045a019c4a9422d898242c4346822c84232564108896b10ea261a042c93b126e249c498808512510a1e4dc89a2840b081413fd5b1131d08b62de88d712e50816858830b01ee024c102836d199204ec15b8fe3288a1e9c5c3421d801201aa102c5dd171904ee07c841111d104161cf824081ef26a409d80f71f4e26b42a6832d236a52a42ed83e1216251ac795947118c60ae43568c671f4a3d0c08284e51a7a08147b840f7935226dc85880f7135a04eca0c812f0ada04ac0f2c00901e2362c32440f7ab620cc44b98961131e03dc6348111120648fc43180a905dd04ee4d481e51f4e04ea0f2c13b07c2176c04989ad122e22bc458889f1072079422d9105022208720f2c9ad122e22ec44188b11072079405a962d050d07964d689171176220c45888390276024c49c962d12aa0794a54897683cb0eec8958c0912fd04ee0f290b1016a0e9c11691b1031a04ec4b6895b135626541e582d30442280c3e3887b06f6262415f83d9153108b685880b503ca063409d896d135a08b44ad41e5926604ee0f2828b04fe16fc09d962d107222c42ac8ab684ff024c13f88391162245c4d691b115fd0a2e0f285a1216202d4b16883911620a2c2ac8c3e851702d407083e50ba65d54a0f427fac5a260a0f2d5b104fe07948d88a0e83cb168451185bf03ca179c4579067135a31a4506427f8bb241e413f4287924e0b4c494427fa16202d414385a1127616fc2ac827e850f0ef41e08a0684ff0e7c6e58347125909ce634905f05ed097e1a983ec84931fe49254241868e22f2116d5b11356262455d87d6844f42c4925421d9c6a2e720f2c54d1359074e4ee9550839f0a640e38f0e827742c405a40ab824203da049c2d501261c4404b80ab29960b5404b80ab012600ec289824912c204ec16a809312e600ec2de85e71176220c169899882770b5404b80ab012625cc1b5803b188a13ac8138a5d04fe0f2478f812115ce0fd457440ab812e02ac6ea9716815707940e980ab039e0b540498973079200ec2de85131e3e179c08888bb1832220c169813a83a7025cade80ab839e0b5404989730076074c10e830b0156079616a80930aa600ea055c5bd0bce22ec44182d3141e16f42f388bb11060b4c458883904421c1c470808715fe0f2478f811d289202ac3e381e51fc1087616a809312e600ec0e781d3012e375413f83c90b7a3c7c2f381211176220c1698ad683a70b54049803b03a608742a683ab012e0b24a4989a8843b0f3c16482d5012e0dac01d85bd0bce22bc98689b683a70b54049803b03a6153404b8dd50585074e16a809312e60f2401d8f1f0242263a0e7c2d5012625cc1e4809706d600ec2de8513044e073c60c8b430222))) (q (ReplayFast.packedGroup 6 0x73e3fc93e1039e1f9c85787e723162d94263877911f60ad413941cfa97e073a13bc349238d073e4d685530fce42bc0e741e3873e57f20e7c9ad05aa1f9c5bb827703c612ec0e786c911f60ad43979777051625a20e7c4bb05aa1f9c364918b11f60ad439a872f2eee1e840e741e38b7a078c3288a2f0bca22bc835943b1529078e3f3898f069253940f142778fce09dc25d86c9231623ec3d182b50e6909de4d687e716ee0d14a5a918b07721d9c13b8651145e297c0908a9484ef263c0f1c5bd03c6471cb7b82c510d9071e8178e71042a35ca0d4d183261e06a20d0c3a5038e0682134c5a50aaa09a213ac34903c506861608349034109cea16827283c70f240f142738e661cdc35e8276847b07149709635047909a608c834a84cf28040e38a0a84bf15340e9419f873e03ac0cf8879041909461cf893e810f1304043424b8e7a231c3b2423f874622ec441825e8477130c429422d86ba1c82106c39f053e44b2073c35d01cd07ae26386c483a71fa41fa41af875208ea0c0c3c305dd05dea6b8ab8828b0ebc2f140fd8a9609ea07bc01504950006289800080b7054402d409d85aa027201dc2d5007501f60a8807c80db11a403640eb877a4bba043c7ef1e39020e14d8896806b0db40c4400392c2024c0418003130215cc04387ff06da00d40e38c211e62263c2a995231359021e041800306da15cc07582cd01fa16942e089b3098617a4457906701ee26dc6f2808681d70f543fb80eb2aa903f60018083188a24e2075c75d1eb10376a3689ac81a70f541b687f70ae62daa041c9611352156400180f701d6020c85187ff079e409c07e894f136e02ac4c7408381ee000c07580d30ada174481385a10bba13742f388af20d6419c4a789b71bca584c9db8c5b04ea45c44b981110d6602a4215859301ba571492b808281a703ac001902706da168404989ad1302034c48b88af20ce000c07b894f1bca26dc203897317b226841e8909881fb26b42b68ee881d703dc0c083a51272168407080df129d038e2e087772c59037e2e085c50bcd03761b695348007000c4cc40d3922e22c444c84d1012603ac27682e105c61c8a001c00301a603742d180932312170425e85e91176220c0e940038126000c53140d38006034c53c40dd81ee28a4001c003059a17042d180dd110221dc71d40dda6e6060206ac5bf01b9000e06a80d30006037c06980f7148a5b44580855903d5037e07a8b95239600cc8c940d5935a0b3407185c101aa037c1d0809301fa049ea87811b828a260207ec5a3074209444d940e381a6268206fc0e301aa0e8404980fd0b46094406f811b15922c543f98be90b460e841288b150fe6063c5518a132169046e2d183a104a2514c58a40df8b46024c08d812701be168c1d08251161e1fcc5f485a30742094458787f3031e2a8450993ed15b9049e09394530b460e841288b0e824f168c06f411b8b460efc2e083a1023625cc14d91090a9a2b1208dc5a30742094408d94531585046e1df854d1e3e2b34090938d156503f607180d31606034cb688b0101bf0e8406f40e381a603dc5228a4b01a603dca208093097a16f42f488bb04d228c206ac9ad059a034c0499727136e03541b283a11302049c0cf827281ab024c108898081a726644b082cd0126000c071898101a626b49f080d501fa21e4148955a81a717041d0811b01a6543c0a2c145131d034e08d857301ea16dc06a89b310f20aa4835846b0bd6263c0888365015a1e0c1ed8187067e0cf402880d282370e84aad89a901bf153406f40e3800606440718fe5135a26dc16683bf0b82024c4c0821106ca046c2638273046617048359067041a06dc86c80451409049e1df918125de30fc14b906112e5046e1d080d5136621e449f8c9f12e5038e4db82cd01c626b42e8955b0b8226a407e88f1115e046a07ec3a113660aa451340e3936e0b341d080932ab60efc4c089a90422245c2a68365115e4604977829726d903761e08dca81a702641bf81ae81075a3c4118d7f26e1000e4cc80dd0106034c2e0800301520efc0db906b10f21a84049835312a9037606980830b82000c05483bf036e41ac43c83a3054a0fba069c0f7127a03dc06e80932e8220e443d80d281bb03dc514808301ee024c06e887b110220e443b86dd129208cc65b93b31359037607b809301a74dcc4a040ad824e08fa041c003015208b42e083bf036e41ac43c8177124d000e4cc89390b4a024c16685c10006020c4ac895501fa38ea041c08300060b341df85c112721694049898101fa17a425d80ad054a4e4ca0f80e1058e2672056c09313020a941df9393015a268a041c003059a170449c8093010625644aa895f01fa44ea041c08305522d02041c003059a24e41df93931341000e16689390006258414183a30b4a024c04180d32d8e024c2d283a301060a0c06982972c0a131c36684b329e60a3a069c0ad136d020e1418983054a0efc8c083ef10f241ac83388f10bd632bc2e885191359000e4b0826702a224e416680e30302175c1df85c1074616940c690432302507c1f784bb01ba034c43c887b239241ac41c86db0bd606dcbab82b90b86010c0418bbf0fb6005c01180030a32284cb3e418181262602071c09301c6258c4aa895f055617041d1893f077e1694a0f83ef01ba034c43c887b030225ba071c1510126) (q (ReplayFast.packedGroup 6 0x20208dc8d30b7a08943f980d3000252d447d83b909765b9488541038206060408d894f0002000c2e081af1241046e08d810303024174469894f0b7a000403e839f05aa049c490411b81a6040c08d81210002000c0b5894e835f0e7c1aa8bfd10623bbc4d6416b830206443e4800115da26b45fe89208243000400182288237011c4d6905d129e06041cf82d50b7a00044d9811b2e4e513c043410382064f8406980010206011c0018181073e4f7c63181210b82253a090c00102420fbc44088772ab6442c2f384c31399040e0818181073e1fcc06989ad0b7a0004a29918b27da05ac00183091c6e0204000800300fa44820b5c7f323161de4a5a83b916ca1b2400096eb11f64e2ca7096d1097619cc96c910a820726b40c08001035e000cbad894f0002000c2de839f17fa0efc0b58103221106be4d6905d0b7a06041cf82d5000206bc0e5d44f038b046c4a741afada216f44d980879342021c4b941a78002002c001418d80024174001418181a626620bbc8390d01042e064810a82db269c154895a82d71fec48f412b80022b44023800282430efc12440d3a732034a083c0010006024c4eb40dd91a6000a069c0dd0002034c03e8107101202d4086d53f1271041e0698151013a26043fb80d302a209ca069c92126ba0236000803b80062482000c001020e023401d80d3129d02062638080807700ec0008106807700ec046c00126410206364918b16ca52e43bc942c807704343f380970cce076c4d6803b13521534040897316424e343b383c7131d0206086809703b626b433389a90a9a00ec3f383c9180500ee08881211832263a000c00126f222d40864001821a31b404e800126a22582000c7f9021a31b404e822f09d624e41d4808d016a253c4b9822100760eac00087e7062e26a4268854d06d20a6404089a10d2606bc83581c5287608d2040c7f9011a043463680b5129e027411784eb12720ea401d83ab00021f9c18b89a909a215340fb8973079216f41b484c708be0204a1d81b7036a263c054811109de3dac8ec91d52522017c62f9087091102062638299044226a4268854d108a212442388391146218c40a89af010204ac4c78121030209c455880a90d664a12095c3a9047a13ba086c08d1301034e04687e729a602d2046c08d01a64de2005c12b01ca20fc086800b25ad04ae95e94ed070e0ed40d3866d07e504362ec80f101ca20fc8ba820681c70d949dc408d81a64c84071819b011a1f9c15883d10d9a131c1ff82e50c1e0e0430a948881c7496c04640e1868e078a06dd419025604bc0f2408d81a60b549908973011a0a44490807d101224e46e280d7107620cc06d89ad01c226a4071816d131d038e0a0836302ee4742070c1930b6637dc10c84d30aca244cb0f8b7c81b7034c490932100fa202449c8dc5106e035c1d3818d098e157c16a8269131e0d8c77b80db1352042442089b712c21f1c1e5822110de0b6c16c96bd1bf1036e069932100fa202449c8269131e3bdc1b18513098e17640c982d503d656cc90180b921ba5af40bb8ad2811b034c4b993210fce13744a783c901c207bc490807d0abe16dc26380e32ab626a47ed80db131e0a2c14e83cf06c604444d6956923a21e2429a88f90119038e07081ef124201f42db819101c626b42e884d50535038e07081ef124225cc4a783c9022e2ed442388330abe0d5c0b540e181a625cc4a783c909ba24e478880e301c2072c4d688d3044e41ac43481b502225c7c13a81df021909d60ef85e51e1a26a20efd405131e17444b98277235d072e2a98973129e09d4069897301c60384990836d1e22253c26e8ef703965c7c2f241cb81a64c841e789391e22063c4588839259e0a1c4d081cb12c1038e78880d31272253c1e484dd26421f9c4908fd10abe371406b89ad0e1e20dc4c7906b079e1e241b1932d184e06d2070c0d3127225cc4a783c909ba4c843f3836d03be178407089ad280a15b42e8898f054a26a4b1680e3106e04448358869036e02a413b87bf2586150c2cb92da84ef1d9c13b42a58ada32dc10c87cd2c3e0b7a070c1df0bc2034c990836d12720e9c7888973129e0f240c782a513520384b62962d01c613444db898f106e20ec08887c7079e3bdc44f889b12c213b4110843110de2ab428e42a581a64c84788893912e6253c1e484dd0fce0a9413ac275131d0a962d9857306da117c26383cf1dee0a945968489010256ec6c6840f259e20dc83581b5022255a49b484b30e5a195c35742a58d32317cac18eae83bf034c4b9894f079213740ef8553135a17442ac89a90b6632dc1cc87cb053707ac29a41df81a64c841b6845f098e3c4449c82d50bca297c45788b1022241ac41c81b720d258b496780a901a226a404085730b6643849298c93192a3f540c386a303be457c16e82d68523034c99083d312e61f9c1b6958f06fe182c7f1885f131d0a2e1ab8b9a83df034c4b9932105aa1f9c9e3836d188a0f3c4c781ef10bd089e4d0869312c1073e2da96b281a7073c08382270fce034ca92832d28da26b449c892104d2263a113c0d3039e089a141d05d0335034e3f390af01a6409c3f3827284f7013c0a34273a8da26b44a7897312420f2408b8bb5108e175c9f6886b10a2263c3b3832081a71f9c8578f110fce51b44d6894f127225cc7e8892127da034c4c796c51351) (ReplayFast.packedGroup 6 0x556c1e6818f0b7e1f1c0a8806d00860994000880b1e3e3154a24867b00ea11740898826813f01ec0408001129e2e8407385a11b9902661d79150810324840218001000607344a78059000201ecaa280430322000c930808113024ac44c740818002010c00181cd00b226641cf85bd05aa01ec1e0809901025c9c0e2800100060ed40e78091190a15cc07a80810b6a010c11183d7015a04ec76e876702622e8caca82af2055026602c955b073e00044d4854d010b0d4c06a4083855e07a2033c0430d9a06440008059135a2b44022c5d1298a02ec022405980020372021c04312e5011618f85b708be08cc6f984290b3a026426c87628087021403e815100f616fc02180b50326000402288091e2201644d68fe51272371441c88b10a0d0166021808500fa0114404806701690116022808500fa054403d83cb0b7e010c05a819300020164033c00102190116042807d02a201ec1e585bf008602d40c98001008a01664d68fe52db6027a022c08500fa010c03396eb0b6e131c2ec807b079616fc05a81930002453c2aa809f03d6480ca00842100b203ac2bd857d1332263c4b0835517e2020c1ec8879057e227c28f823323d23104022951681d7010c04280b500f6000419388bb11062fc44cc409f80022664aad840a80cf021403e807b0b7e010c05a81930002027c40480eb135a3f940338dc5106e20e483388b124da5572033cf11126e019c49940eb9e220004a9f855503a624da04fc04300f616fc05a899904a226ca04dc0eb137902164908085008602d416a8001000633241d6809f26a24d7c2b980f308be026a079c0f9000a001c2ee836d2d7600ac81584cd1ce23a9416e8dea813f01ec04f8001000602149a888d31e2226cc12f89a881d758b44f7409d80020272055d1b10289027e02180010bb202141e995b9220a55940598921024a00444688002810b010c01d8001013e234c0428920813f01ec02180b500020844ad88920813716cc1d683d30326176466484d5220a03e404d8411013e1244ad4911a813b05dcb16408d8076288a033c55b03a5010e4a789730086023404e806700f6000478889211272260403e852d1b8a131c11589ac811b25cc021806700f63c44000800311a60f24aa28939131e3bdc09b8998808725cc0c88043000202ac07580010006024c28983c90b82063c0338981091601ec3e39545011a5afc2968bfd022e039c423857b2332536c25d8815133225844c787670d66147c1d78363079e3bcc1d2822108420a5c25980a904dd03ae03380eb1dee010c62296eb000201f4243811a81d7010c82e972700f62664000954501d6263c602898081d700040cf40ab935a3f94095404392e626a4021807b00020f3403380ab000603ac079819a81570f342e0800111a6245c055854d115e215c000898f12723bdc35c89988087019c021807b031a0f34b7580eb01e726b41e6955b00025b6c5f140eb8002000caad8c311241010e000807b12e6066c00193511352000400183b5025626b4aa283cd0f8e556c2e0818f122e13442a688b11016512478f8fe118aa226403a867b008604743b5876901d603cc4d0898f08123122075d55b00022664075839f1301046e03e803b1245041e01d8a5080cf019c4a740e780024ada069c1910c81021e01d8b1080cf019c4b9408180025214001406780f6019c04089ad01a6021c4d940d380023c44a25955a810f17041e480011912241442581b70152234c4d6803b114e074c25d808708be4d147f28b19290d021e00088d300065b6a040c07b00ce000401d89b31bca1ad448294db10ee045c48b89211352000ca428f110986229a03dc03b136d019e4b9803b136e26cc03389a08077021c01d807b181202d203dc08728a6034c040897303020ef4000807b0126025c469808701ce199cb93894f131e2f244d440818102021a073d519010f01ec04b80870f92000404983df210a039c11190af23de1b6c1b5877f0f261e74a5991f9052a42fca94818881cf0ec41ae813d01ce0b2494995911389021e01d80870207016c4c04087807602d44a789b3007625cc0c0810700f6040c82e8f1111a60ef42618086820701ec4698973030226ccb9383bd13a2021e2e080010bd222bc835943b036a0a144c7407b930200ee03d803b00fa034c040407b800200ec03e815102060b54069818106aa021c1f091b511b6044408d85a52a7e035c6e28cbd284a0dcc4d688d310760dd42a5855b099650741db807b10ce0b9c0b688f70e9616cc5be411b820624e2043c18100760004043815d129d021e01d811b0302040c04381b2823704840c0408780022ff4492403b924200eca38803b030226cc08180010006234c2de839f292e046c49c8127025a021a093c00112e626a425b82408237040cb8b812d2e6100ee0938181073e040c069800101025cc401d87f323161de45b286c9000223ec9c594e1023612ec33992d91111049e0c080011242000c469839f05aa00042de81cb0243253c08189b3127208ec4b94081a58e0202081c10328e2048408181a70bb606040c887c9000226cc4908961055201f41aa83f1110221dc0938143135a1e04869856509962e24230846305ea1974107414380022e7a093c181020604844b089b3055200040d3892106aa0fc44408877028626a2090c103034e0a0a040c7f328a6))))) (q (q (q (ReplayFast.packedGroup 6 0x2f92005c0431866000c4d681330ada17242d885fd257a002c3fe800d00ce020c359876703220ed411180610fce08cc35283b91e4226644c089b70fa6241c44183eb1365019e5f09329025251ec0084061a57a15b41da8789026a04ec96180910359002e0058003135a019c3c4878107c6021cb43877b0f0a4af482e83b5035615b40c894e100c25a9c3a280752d3a106403e4075ad4e445403f4061800626b40338789257a15b41da8643025201ec903806107e6060c2c18dc900d5018603a817b00c101ee95e8003135a190c0948067010e1dec3c294e103921e241da856d030a062403a805328c2372403d858311ee06b41238f28810f000c4d680670f020ed40c880430b6230cc006841322d6020e099856d0ba217f42158dc90f3e164cb4e84b880cf000c4d68c0700ce15b43698081a0b6010a033c003135a4af42b683b50c8604a4abc940b25860fcc215806680ff4584a9c8e5a80fb07243cf87992ce603dc31f40478002011c552407ba9be1c5ca864075876a064407880e500ce166472d406781e2039403f4051896e25ca023c00115962b941cf83788007000c9ea80428007260402180472792010c2ba85b126ce010c99f80430aea3d1403380430aea16c402380510f56000c51582bd00ea03d40d593e30a1a0df4b0a803322ba564a03ac0430b62000c03a81a90fce019c790807b0106010c001857523ae01f2001c0430fce019c0238a53011a020c001405180861f9c0338575008e144c02890b1010e475c046808300fb1ab403e8aeb15e60204389408781ea4f8cb0a8086811b010c79089b6810f41f40c284a1029d02162e78c3480a3010c3f380671e4215d40238a53186642e404280510006020c043829715d211ac52840879622153c0ff4085808642e46198575031201748eb8c7e8007010c0238a530fce019c7908aff15ae000c51e4083931e2a3c4a740818a9e2bca033c04300ce4cfa03ecafd14e21a34575407b857a2c6c1538a8680cf010c3f38365008e15d47a2823300ce01ec07a90b902d2062a03dc04700860d9403385751e8a16c488c85cb0a2601ec03e4067a0fa4c1c6bf80f101ca019a03ec0430b62011c515836507ae15d428981910942585492b818b01e2068c23a90e3268501ee2e583d70b6206441da82231866438c1cd800d03ce02ec26f87490e11019e033801080eb42c4023406786fe5642023c04327aa011c4c0405b86fa51d2023c973008e010c2d88f4100b6010c2d88047265e1aa4790898f096e1f9c08289b680b7011c0218bf51331011e021938712e6011c021894f13663c844db86b50fd64edc48388830419016639f84de808f26649a08042808b000457d4043800226c201dc001136e148c4d84003869250ba000c043216201ec01d894f0006025c02c80010126010caa2898f055e020c1cc822c8077253c0008003012e00ec03d80592a8a263a01dc0430002000c0498223012e3c9c1d8803b0bba20145f38beb0501000e4c0800303c2000c2a98058800700040228003008e16fc04e85a500f9011e0228003011a1694021803b000227e4574834b242204441788a508007010c01d8001000601640238223013a3044457906700b6019c1e8808080cf000402c809d182222bc833805b18d22b5c1e0823e80b702740008059182222bc833906b0006011c021803b00b60ab41d68ae92876019a02dc09d0002016460888bb110600ec000823115fd011602d804500ea169400085bf00fb179c45888391b8a248203ac05b008a010c1d385a5007600044fc953f01ae26b406f968d14a10116042808700b601144de807d06c60264133960f00e902661b1909b0085016e02d808780f602744cc835312210216022803b00025c5c042807b0b7e179c45788b120ce20e404e80992c5a1f5a042c0452e2e000404385bf0bce22c441c809d1b8a026c02297170002021c04e83a700b6021400080452e2e021c2df85e7116220e4102809d808a24e2043c03b011a02740468043010e26b404c85c12d1a041a04ec059013a2c42046c0450119026602c8045000216942f388b1107203b4834408780760004a9f809d13e102061d682ad2186019e9af80b080b70004021836100050116022810301010116021808100fa016c022894e80b7535c02d808100fa06440008fe50102019c4d6807b17e2220443b89b30286020202dc04500ce0e7c040835500fa16dc0c88043000201ec2df8bf1289a22043598877211a016c52385d508be0bc405e84b52bba08cc865406d900e1d3202dc001010201ec2df806717e2220443b908d135a37345d5404580ce0004040804300fa016c5fe804480b7016c000808100ce2ff4069807c80b70004033808106aa0e7ca1f88790b8201b41df888110ee42345848bfd07ca01f42db805b0086234c0b68add0f8e063c1eb8c9f057a06a48618e9f1cd2087c3d5886f05b63a6a036c001010217040338355073e50fc4408877211a021a022c9ad03221b340224067810201ec4cc83af00da010c00082b100ce453c779898e80eb0d5c735406d810201f40368555135a06440008fe5010255d4036c06d133201ec040807d0086000403a80ab013226b48a7898e80eb01b44d9894f00f6020403e819100023f944d684c301cd01b602190b1129e01ec040807d0b6e0644000845f0466027c4d685d12102) (q (ReplayFast.packedGroup 6 0x44a00fc043012a06e40598029006e02e42a283710b064cf43f3801f0b7502e62b48042816702cc02185d50972119c58540b3812a010c0dc917509b615a41b84095812a2f3c04a85d5038612e204ac043028a507400290b1024207d40c98043012a0e142ea91052342126405c84c901ea0e04022869f01ee034c1d583ad0d5a525405990c921e200b459e40b389921ab4084892101665a24400861901b6072444885ba81675a244008c4301b618b43cc8139016503de09180f68273206c0b187e48247011403740f7a83a0014858812103ea064c0218095070a175488291a1093202e4264869f01ee036c5b7816a81ef064c0218095070a175488291a1093202e4022892101ee1eac3d3814d006e16ea07bd41d000a42c409081f50326010c04a83850baa44148d084990172132407a869f008a17d42ce853901ee105c33a85ba81ef24840b6814d0f8200dc5ab82bb1ab2318c07b41218326010c04a83850baa44148d084990172132485880f5008a1a7c490860d082e1b64090880100de0aec2dd80f70f6a318c0a683b1076a042207ac095070a010c0c98165234212648cb40c7a7e600dc8374095808602548d040bd817a36443748d92817b1b843788d94816702cc7028e110896383a059c0b31c2e10cc70540b3887e057204ac0430ad203d426492fb0272050404a869f008a175405e91750166036c5a9806f018e00dc5b785ba818f24840a687a302d502ce0c98043072e12640b2869f0166031c09c9175017a15a409f8141008a05a40fa81230c1a105c03785ba82d31a7c037838f124205a40a6816d8f6a05ae2dd90c9167905a601b81090b761e9c3da961682cb16b48af40f5828a010a04ac095008608cc2c380f4812b010c04a8169028a010c8d085d5220a42c40c984990172059451c85d5220a50740c9839b0b0617d429f808f07fe0ff419990fd259a2dbc59e416980860254858816922aa17d426482b707fd05a602191a10baa441404a81659002048602185d5032626fa063c5b112ba51e204ac043028a010c8d085d5220a0254ab2941d2162064c1cd8045093202e4090853f01b623dc49080c7023701bc0a640c78fce0bb406391cf0f82048c08d41218326010c2ea91052342126405c84c9012a50741cd8045124214e42ce85f500de0534063812082bb10d47044095832602541cd4145a2aa4fc205cc5f30a51025605c87e700861754882941d216201142b49689012a0ba4037874f023502e602185d5017215a406d412f899245548c840dba42617f205cc0430baa559488290b1066614cc3a082e90c0213243d182bb225102a67de8fcb086e352a04ac1410129011e1da909c808b5064022812f0ada06240c280b32e0202e485980db28290116097856d008a4b0ca038042808b1e7c2b6812f283201149a586010b06127c1b84045a83202a43b3836b06ca53448d880470089022648c8088828739c4165969b1a4d04f62c192b8818b13fc062413b93a627644ea413786fa539a086c10d205231bc4f0413583ba2cf2095ce2f02563422098cb71006104b62978bde8257054c6f841299c5a054c6f7412799ae336c2238cdc824b09f408a8a4282431efc9de87c4823b0594715411b97fe3c4a089ca4d0226054c0b08e2a822734140ab8ce6821b40a40868449086235aa086cd5d087a3fba083c58524cd04162c2924e82074b0c9a440fd8fea173498b40f9875e3be207bc0f71b7234e207bcca1089a11047bb40f58fce4c7a079c5750f8903c64008f6881d74b2491b40e788be13142e5881f040612d2072c5af271d037606e8ddd1c8a057c67940dd81ba380c0a98d5081bb05640aa8cde81af466c673815f1bad03565c78153174900c65c18b2902a62e5a000c00107060f441fc8001032a00c4285921b1a5500c600083690062001402b804d03ae0762018c00100620e540ca85910b2e065c0c983d10022010424f84a3051a2134a238549002e2f2c5cb851b135900060008369006209e415682b1000203742cd83830b120e44009868701ae001406a8bed23aa124463340d7a536035a06ec38303220e4487f40d5a39e582a000c2b1055a09e4018806f0b22162406a83f7000217fc2fe87b9093e0372000c0130b3616240008b29154e29d2018c36d0061037e401939481bb3094957850080630e0c1e893c507a20e0c1fc8b8b2136452c01884cd017603740c88589002603543438c8113ea4ffa06ec0bb0b3606541c185890722065cb7e82ff25ea582c86a818b0e161242018c0bb03220f440208279055a0ac40188c8113ea449c06e8001002503761c193c480830cac02080dc806302ec018832b055a0ac45bd80d5182a5bf4afd92d28063065c0ca801100622fb206ec3950706004c343825b18e1035e5f692bb182903565f693091829034e5fa8042815b3aac684815f1be100862738021114a02b205acedf0a2e3b22000c001150502c600087f0815b00042b040ab80f656fa04fcd1124163ba203bc0772ccd02760509256813743ec01b913281334c9c8b6409786b20d444c2409385420a7c4cb40919e420fa2043c7f5010e02361ef92f8810f48849ec408380022a9203fc4a70a5501f65959347002d016e00189ad2832016ca0b407b9bee203a03ac47f25d1019e45980fd00ce1c04224900080cf11540df4061800626b400580430b92) (ReplayFast.packedGroup 6 0x20e673851b1a01004e058865702da004c6e7808319d226b428c87a31a85020e22690dd000a195c6e787a30086127424f8c4f24d2177c4d64013816205b424f80131cd210ac24a849d010611340f087af00864fcc62780c724d107863da849d093e144c3d187af0086313c8788f811efe3e1c7c28f830cf21f4431181e88107020c0f08d3325ba43c40f5cb610085020e69f8ccf166e2cd42e8816503d60a3c690826d010507ae8dc91bd2359078669e8d3f0cf2188c28987af1a82138c0f087b5237a35146a187d103d3191c96041e19a7e333c1478d2104da2a820b6c16d0c5e02c40f090dd000a106c0f2c0430f6a2fea0f0c7b502da077e021910d0b9249ec878416d82da114c2228d3282db34dc2268f78802702c425886570f461ed40f08d371a86111469981df0c563c8c343801302d907863158f230d0e004c32b8453089a3e7c7bc81e102db26b4021910d02da1724192970e83c3144c28c8dcf1c7d077e28985191b9e33a2058c0b103c211042198d3303be2db401b88110f6a1ebc0f1c72b00850786058844103be10cc699862f1cd234f431187a30f6a1ebc6a18d451a821454326873b080634fc33c87d1231902c60ef8d350f4611347bb80b108fa1c6ca1a40b19f2a11347bb862f1cd23e3c31187b51f2e1ebc7c9873b08063e4432386790fa21b8c44589090161077e0ef8d3708823e220efc43908a634d20eec5c921a5066e016841b080218340cd41db91820cfa0e9c56d1491051675c81451dbd07167568d0b02b238c20bfc56f0b9216b42fe84d320de142431c87ab02fd070e2b7937a833f33f4753815b1c45036602188031836010c264819f13420acc4b08043266224e404580a5099211c48b489a91242157420380d900ca331c66292df197d070610d8d8d243106de8ea926f04ae42aa0cfd16900dd05fe20d92491a3a05320bdc3ab06ce46a20bac60326c5046e1d6930482070db40e1804302ea05fc0db81030b9e4934882804d1e0653041be838907ba00b401382bb03963d14022849f04b210bc4e3819e8207010c0bf8103005a046c7a284188237010c0ba817f02f60bec92389ad00fa1e7c0e24103808605fc0bd81030a1a1eac08d410382fe040c021817502f607040e98a47039e1e644d681d9a5864d2a0e9c7ab148e073e58f884e838305fc0db81cb00a6010c0ba817b0a2610bc8d285cb0c2a183400b81cf038208cc0e681bf092a17d410e81d2836f010c0ba817f0f6a1e8c2e585fd258648ac0da4103820606dc923804302ea05fc2e58f45080216b42fe89ad0f3e01f20dbc1b7020605d40bf922b0f4606d20dbc10302ea05fc0e591a5002e26b40e081b70a32112c71241d38f561434b7f859d178e112c5ea41cf8fce17f42d6836b0c11072e0e58ec91dbe10cc75c41bf837e111c2258ed2837f3adc2288eb4828b111476a41038386010c0ba817f02f60d141b281bf0306014c8548f45028a02540e7879f0206005c25d9257093e1274a2e89b3133226dc48c8973051e0a5c15e83f1044621e443f829520d6205c09b9613131e1a1c18d87031d0a112c73f41cfa67a07343d192c2839b3ba4761844b1de1051601681448397072c21f844b1d65072e65a8ec6838b1e6439541c3808605fc9c241c19dbe146471641bf8b92150444685830bf906ee2d68b1c837310fc7f8415d8b0a0572049c09312d102d605a8e2c836f2304a2e81fc836b01f44d640e387ae038a0c7c2c9031d046e2b7811a820715ac08140b38f9202ca020cc7b008105ce32b90ec818b05cc06241b38e0a4a1a0d7c5390e8506ae3179130835300dc20d841d09f2189c11984ff0fce069e5fd8042834716c483e8029116d060e5eb804280fb01f479d41578ade17cc2f792e681bf034c4f280f9029102de98d89ad016e037c08081570d6a06ec4d440df81be02dc4d6880103061ad49988acc830706ec77e897c81bf26b43b685c71ec502de4d6880101a605441858149075e060c0d183d101be0ff43b685c7022a551405b80171ec61e8cb568acc8347060c4d6876d1002171c1e28b851ec63bf45444183935a200418585b10a4642841b49339272e23d4151943d275e1e5c99e4157a66226ca0a6c18b029a2482089c183022501fe36a807f02ae0584677407f9c26376c0ad8cda80b347a403f84f300b1067e1978b07033e3a6476b86ff1dd5067e0cf86f30dea3a4a0cfceb91d2e3b5437d8f24824f049c86e8d56802b005486492e108e6434a0cdc053092a059421740a981524fe46a3843d1f75063e1af89e2831b134c8f9411187824c8c43c906706aa171c5fe8c75106204443b3820b1359060608c834f153905de2b7850c82db160ca114127824e05b470384551c1505b622784491c2905ae06d8d9e8227044c4904169a3360fec06b416386a22aaa0aec58d0bf9002e9ea800a828b106c6a98418828316c483e83f3115601340e0413fa36a015446d41398212044a092ce2702a637a2091c41b083218e43954121824a09f456c411b8b5a49fc98b40f78fce1ef207ac5af08be31ca06dc0db02c2055c66040db9b36056c65f40b3846602564d9801f93321fac4db40078086007caaf85d5097202cc003809506fa0e1c022869f124248fc06d8569263e198c17a8793018e585c084811a81b74c1ca839478803f010c2b4801f012a06e4022892100de))) (q (ReplayFast.packedGroup 6 0x3d1402141ad808616542c3858f0732166413480b3808615d40378043016606b42ba856f021203b44908065164502ce02185f7071a4e9c05980430bee161c8c841ad808617dc1c681ad274e4e6c05941ad808615bc021858f071a161c0d683f3005e17dc99f9165220a4bfc3e68393046615a44d6823f1182437421784c9098a18344868921050607444d98291175908fe0218587035a01d4119858f071a0fcc01785f7267e459488292ff23a651cc4d6826112424cb41fe83ff0f72120406c81d1136608fc148c6f1175d09867ba838d07261e843dc833d02760982085c59d09ea042a147c04304661f9c95f428d892a0bd2134c2710bf9098662c8b3b086e315a11ec53d0b75084670c82112ad633d2108c16102b6377a106d18f0085058e60080428277058c09d42059d4e388c28b8ea2824f049c4d041cd98ba010a0dccb2f16662d3a0d2c77d2ced067e86e800524d104762188cec80c7018c0cf81590239068631a8302833313442a8891c82cf3ea47c3844d1a89049e25f89b28237115c2288d3681fb34ec7cd84531f4503ae532810316b215b421593cd1779034e22b844d201d02961028d84811f023c0528c9708ae2d12052c45308a22d32047c2691691022e11e820c800f010c7858007131e034c047804310020d8c07e8575024e046c9f48c67014a03440c589350115029607e8043011e200408d8c6701a6049c9f4819901d61414045c199014a26844d4808b080e36ea07ec0d3011e066408480ed01d7010c400932d075a029463386ad01163682069c0d3000e263a047c0070422263a003c04310023bf44d48043011e03c400381671241001e021808f246e03c40758801130226dc3a389ad0ad21804251849f000d023e07e8369039a023c49089a10616010c2ae84071d6e15a44d6814902323892047c0fd06d20eac075830b008620040cc857522d24f1409381cd02020e241e8875f0eb24cf42c1808f23e212740bd84030f8616ec32d809d05261bdc09b408f808604042ba8801267a16042c189a1080e26cc093808f034226b42a790090dc61ba480194352001068614981a5034206149e68188834b1e5436341a18f863a7429e94950d22553c2dd408f861640147e2854f135a023c7a78311061e404472887950a7a06e480640fd81fa059e093836d00860404400857502ba13840cc89a1080e4cf42c185810b0e3b9c0b383ad278a092c1c486330c76098404e96750349059e021810118ce1ab40cc80a5011636ea093c36d00864e0c8b4857510021a1207ec0eb124226044a78167136d03ae1858199116a03f40d0894f09c2010c1ea91010b9a200491b87392aca03ac33b81090306052c25188b90246049a0d0c0fd008626a451a894e81fb010c0d080fd135106861e288b5030626b41ea8043134216ac4c091bf12424f141d681a112c10a2e72c851920590a1e0a98da48117268449c808b12c10a162648042843b33f43dc8d0480c34f5403041cd80860734bb585ad09fe13c427e95c0839b432402181cd043a0c1449a814c839b432402181cd043b14144009318839b4324a78410181b2477a069c1cd008502de460821c807700ec02193d512424c6c08080d307560a144f28801265a262405b8948850b0eac02193d5124200ec142804301a6251c4f28801265a02dc4c3428580864f5449080d30aba101c4a78043266226cc25f94a527aa2484142811713ca26b2142c04327aa037c01d804327aa24847258e490bee250c021898f13ca02da141c7870685058e1ac8162850311cc01b85032ec1024e04982ab1365028e2e590a11bfe4e5c1c680a284fb432c6e7420d841a3ffa13cc69b1a0a3d9421b8ec684ef3a9c67e844d1d4109d613a8441089a3fd213acd7108663592139c4372041082e24e9040814700bc26285cb08ea028c27a94728027004c1058f8a84e31f9c2fa8ae2841f083c2fb81ca84df115411590f1207509a664984551945099e67f84471a0d099666e843b19b1097e6f58def08aa335212dc25f04b611242238d4e84bf3ef46a5844f1fad096e6a384551f81096676a8129087a14c4764425788923ae2128ce5d08923932124c7b908b1091e21b8e548483001421742358b7648ec11a423f9c9a395c21b8cf0847b08f4218843d1ac908f66b884491fe908ee1eb88c11a2e45ba11ac235047610fc2218d80847735b422b901e83e3172485481f11e6d08d66c3903b0882408a118c7b500cd08a61148fd8845f342475d84371d9508b66888ec3086e3b42115c44908a6400a114cd5108923f0a113cd0b1d9a110422184371dc63bb475e856f2ec1076e0ed8d02844b341421f8d0084430544076421fa07e115481a41ff9a0e07fc68241bf837e3b0a0e6c801128506fe774844d1a2105160e685f5037e051210ecf6b23ce4a52107c20f043a3ae42188ec8843b111c21d8eb28433445c3de421181b223ca107cec51d6a10d476a420d9afa10dc80d420b9a7210dc7bd42079d463a9421e8cfc840715741014163827627640b142059b1e112c6b24203880e356a0fac49f03e907fe2258cfe83fb50d40e541f79b0a363c21f8d7083eb42a424e828e83df040c01392b48007000c4d641e99ac610c46b741e19ffa406421b8d7a83b73b542278eb480f3172c03c923924b901e62e5917f00f244da0b6d21703b502c60e580372595) (q (ReplayFast.packedGroup 6 0x7860f081e9089210f47f94199880e06620e7c4430876336a0d9c2a70549068e159829125d106860d981a10345073615982c509e205fa0d9c1b303423eaa0d9c1a120961bb482341a38346414c3758fb283471bf43748fb0834306840d186e10dea3ed20d1c1a1209a1b9c7d741a18dc61be43788fac830b04240b4413da27205fa069c1ff027a113c22b8eb6814b0294069903f089e40220bfc2710b3a0a7c059c385016505ee13a900904e63612098c131124105767528ea9088e3a820a6ccef19d6111c67840cda4ca22ac00481a28177033405d40638562018a09ec13d03fd02ee24f90cb11b1018e031814d01760a6440e81fc829b018c4868421068203a6015806e8177018c05d890d0682068403740bb80c6031c40e80ba818f0a0c0374063824e018c14c82bf0f665c3c0ed4063818e05349898063286a019a031c0c7029a4c4c48687e704660a5c13b827901d209f40c4892100c63292074cbc7165211345ea40c78f6a031c033809d2e1d031e3cf80170f561ed448687e704660a5c06380e9262607fc09e8457089e073209ecedf089a3ae2063c6870b7608d440880c7135a041476f85151d910416112845708863b1a074c11304fa373c5f9817f102102ee05d81b306850396203855d1fed038e16482b31a5102ee16b80e4813b0acc169404f8ca60d0c18e82b502ba0a5c09e806b020a196432a817b05760af43d38061013a03a415d804f01764f340e789a8809f42c4309860d1cf61c2495080e3135a013c03e417b8ca60c741a182b502ba0a5c09e8c7e82bb01ac08282bd0c1a194c18e82b5053e0acc20b8105121a01ac0ae84b906960d0c63f8103013a3c0c34293750762092a035c1050ca6183430a82f7054e0db40ae834b0d0a05ec15a831d09720c44a1a809d0309013e0278abd00d505ee08282f706da0a9c34286530c1a18541b6818b25d60624153815d056a0c7425c8311286a2d5c0bd41778522105a074c223056a3f2417494ef0f4e50d40bb8137005203a43aa41859e0605ee0bd8137278504f69358237053e1ed40a641058e4e1ca415240eb832e098a058c2b9047d00ae0c280b106a601ac01582b9020a06841a2813d01d607c415281030562049c6aa418586a60ae4164804f00a60dc42c1829f15be072a058c35302060ae40358027005600a40c280b103f23a842258ea683f307e429e8fcf050a2dba0fccea91d4614dc0fc40b18572040c0358029030a009c075802b016214dc854853d03f22b4a146c2a70f8507e61648657051a08fc1428b630cea0d4413882a707065c2c9ba82bc816300ac73780eb01622d9c0fc8e808163040c15c80b086ab0b2415c82b309a6343c68e806a86a70b2415c83531a1e49121a9c2b9005a040c95a82b9248e05bc1b8813d00ea026a16bc35308a20b5a1a9c353087211147f743539ff210cc80b42d781ca10fc2258fea83f733fc73f81fb1cd90636164818c84630e8cb9a401d803a133a0c6c2b30319068617982d703420d4c15c813d059208c4033816f0a8e1502118c2b9054a0ac417982912869051615c82a50fce051417941a185720bcc14882a5056250d416b82f305220ae4152823103421f9c0a2423185e60a4416b970f0572062c11882a486a700dc86743518c5a07243df434d95e2101c58340e581ca3fdc7f6843b200103960729015086a40ba072c431088e4072021c0e5008509e613c80428147028c02141018202010a113c22700850186030804284e309c402141f183e2010a079c0f30085083e1078042828b051402141c38386010a0bfc17f00850d2e99f804283b3076402141b7836e010a0bac1750085066e0cd804282ef05dc02141bb8376010a0eec1dd008501e603c8042869318a4021434793ca010a06fc0df0085068e0d1804282230444021415782ae010a1a2d26f008505760ae80428687455c021400b8016010a063c0c7008505960b2804281eb03d402141238246010a0a0c14100850cf684b8042825f04bc02143359c02010a078c0f1008503e607c8042820f041c02140a7814e010a09ec13d00850416082804281cf039c0214333a696010a043c0870085026e04d8042811b02340214085810a010a198d1d7008502460488042865f148c021432d9eca010a195cdff00850c9e899804286471b9402143219196010a18fd36300850c7634f80428637207c0214217842e010a18cc47100850c5e6288042862b2afc02143119886010a187cc1b00850c3675f804286134fcc0214303a0de010a180d31b00850bf698a804285f7358402142f7a2d2010a17acc4f00850bce9a4804285e3428402142efa63e010a176c5a700850ba698b804285cf4e4402142e5a67a010a16fd38300850b76914804285b741f402142d9a322010a16bd19700850b56301804285a7446402142cda29a010a165d0b700850b262e48042858f17c402142c58bde010a161c56300850b062b88042857f15bc02142b98ad6010a15ac5cb00850ace2d6804285631ff402142af8b9e010a156c4c500850aa63fa8042854f200402142a58c02010a150c5ff00850a7e2fe8042853b17ec021429b8bf2010a14cc5f700850a5e2fa8042852b17cc02142938b62010a148c5af00850a0e2ba804284d309a437786ff207a114c6c4426984d23d541008d7484d31bac81984571af10986229903a847f) (ReplayFast.packedGroup 6 0xf60029761064e0bd401e8d8d29ea19f2038c51b02aa336201dc28300de0a0c06f8025054e02e415f8107020200ec08480ad05220a841578149265a0eb40e082cb02fa123a012c2a7020201c405183ad056e42c4012402f9bce37a421b8cd4804b02e401782830292086c051838306fa0dfc06f82bf00760424153806f052a0b14490802506761e840d7817f018a11cc091402581460eb4017803b01720a0c10d81d702020a9c03882b701be07040a489ad057e042403780bb12420cdc97281e711fa051c06080f10f5a5d8453b8015044237840328ccb1a1a338466c8cbf19c6335c39d86470cf21094039802481e300bc05c8283057e0a9c03780bb026a3dd2051c02f054e02e414183fd265a0f4c0a4403b854e02e414180f112860522017c28300de0a9c15f8283124205e41878071020202cc14a82c502d206140c882f101f200bc4d9803b28e64bfc08580a30902125c1268015038a07b4371853a830b0a9c1878007800e24e20bcc3d1272e0ff403783ab030903160b48f75017702cc5b880ba80ab031402a41358436052419b90770f7903160628b7902a6057c21e8e40819733c421d8cee818b01540d48b7902aa33c421d8cec808302e4020405583d2073c708843d1c2901061418921057e032c09a80c500aa0b6c020835f02f224049068065044207a202ac0cb02f2240415f828f00a9010614782bf02f22404065804100ab4ba40d182b5063601540c74041857e0a0c0658135018a483416d81c3034a01020e1c9212ed6088412f41a58562041c1488217091e086c0e140418196483409a82bf018a05e4141828f120202b410a82c7063607ac1938055008223e410d832507b2069489c4215861e02b20c7c03308f21074a1b8611048505e614182bf019605e409a80c5241a063c3db82b1063a02b64908127015a340a0c7c2bf019605e4083818e82fb070c868817c831f0ad425740c5a5c2031428883b3031d07c62ce91fd035e1ef20e7c1e9039e115470641e5857a1c6415d4179a486467c52488cd05ea44e4148828f23d104d605c813501960afc141814b08324dec0f5413581960afc01992e9083a184489c828f017204d424282af03c904d60c981e4819744fc15f810d0a62479c8cf88c1153644e4065828f01e9032e08685311202479c06588c1153601746e781db03e20a0c09382b10e6a1cb406c89c7048a093c1298d1324ea0e6c1ec8c29060e0dba065c10d0a62373c30688c1019605e410d8a91026907c60f88b4f088e2cfa0f8c455089231da065c10d0a620afc8cf91391182479c54d828f01ea032c080812703b5032e0868223042a07c40658531120208ec15d96a7056248741064215821a14c410a4223821a14c43ad421585061a3a0f8c10d0a6207961418148829b0534128844f08aa392208ec11d19d507760ed845504ad076621e84431cb90736683843b1a0106a66a58d490876353a0bec21b055e0a820b0c51b1acd02b66f5815f1d49005600a8d09015a0582055c0b3052a0b1496f803709fe11fc239847b02fe184405580c90572137a0b0cecb08863baa056c0ad002a08ba056c16123ba0a0c3dc80ad124105860b08ee082ef0ba40bb829e82c3342422080151d9504ae31782ad082d043e140823681bb0a54162859d039a503c3088416815700dc06488b71859005600a80ab01ba342205dc29500ba07c40fc8151017503762278eea8157342406e8015089a02ac14c8ee081bb3bd45ee80ab092a127406e810f002a101401e89a1080e0ad417282e9238a0a0c3dc87a1135624840be81c4821f0ad4191810f039244ba06ec0ab002a0a54684844d1dc102ae684801508923b5a021c7b3041900f614882ad271d00565ee8015025602ac01e8291056a0ab422f81eb008600cc06181dd0c5e195cbb081a922be373c0f280dd030e2482061c2ad0086117c15a8291244e14ac0fe403d802a00f4055ccb118f218bc791403d825600545ee80ab092a3aec10480c30852059417d803d21e207fc13e82970f75030e8648214807b2f7410490c9093e12540b282fb00ea43ec878903b1b82386c7998dd32092398c0618161007a0b8c46141d3850606243d187b503b102ae055812b1ff608ac00a900b238a393c141892102b21ee411440ab856a04ac00a8bdd0156088c0b290fb21e240dc229826f04b2074a111cbdd1492067c15990370b3a114c278903a8157432405582159182067c25240ab8b0a04ac00a84290156215416192df03a643c470d81531cc502ae5ee80ab03bb098481b40aba1e208dc055412b802a2f746af8d8716a218bc095841708360acc00290dd22be0b0c24a82d2825718bc5a88bdd056a0ab422f81eb01ea00cc20e84f103ba069c6068a5a802b00540958d5e84133b9c15a849509ed07fe156849523ce0594089d0fb022504ae0958d8108a235dc142866f136504ae0ff853104124b7c09581d2841307fc2928b5117ba03d20ffcb510cd22f740ff88c12192129200acebb00ca00520fcc2b5092a05fa00ac4570cd207e400a88c10411005622b845503f240c45ee82c9002a085479741f988aa2f740e981f91932088c29280f484472f740e981f9193207fe0fe84f101e907f60f580f500661074308860d25e2137a0e9c9210582074a0fcc299061d07c614a82c5233e12540bf8921058244e20f4c26519b5)))) (q (q (ReplayFast.packedGroup 6 0x342178285093a1edc3dc890d0065004614a800f057e0a0c05c8001236e0ab41628031002207e4142849d0f6e1ee426f86110c2e1a9c019c1a1136500460cb8191032a04c4993801080630a1424a82ad00120014b7f842f02fe1834309970b0a161aaa017c4df03f1003e00087b90506003c0638f7516e602aa007c28300de003c00087a5002e1ee405c8283135a020c4908125088604a2007c0010f7202e414182bf018e3dd40078295058a052c0a4841d0832064c30884730279003e15f80010f72031c7ba92e106522cf2000c001055a000400787b3061d003e05c800f005e04344608001057e344c69189ff08be06da017c02f00a60004026831a805f0a0c45580010522003c88e4001801e000405c8283057e2484017803d006200cc14a80570076485c029816d23a605740aa8de7002e0c4c1ac804a8077096c0ac82671a0500ce02a803d006200bc1418921000202e415f804300d2016401d803280d324844d68119022e014c0b680cd093e48fc523812108da06644fd4033808600f4018802f050624840b4803300b32f0c0ac8b288087010c3ce820c808701a40218059007a003c14189210062096c0ac81271a05016605c802f118200f419f805500620a0c49082bf00b20d0430a82b5032606f48f48f61253501a615882d880b307444d6405581660a3a01ec02f050602ec8e28040806300bc141892101720afc018803d2456437402b805900aa064499380d680b302cc5d38449164d015e05c802f11821e8419f90dd24560a0c4908001057e0a4c99380972335015601e87b3056a0a8401dc02f017248ac141892102d21254142803a807b00bc1418921001e031c0a68169172e00ce0598295058a0a6405c82bf092a07e40ab80c927560862018c00f1c4900be141800f005e01bc7ba402f817226b41418921005e1e8400b851b1d4605640378d00805f00bc00782831c4a389c21b80ee805f0afc14180b9005e00f40078031018e3dd43d08017053208b41428033002a015424c8497246a0c8c00282270fa21b8c58d405580620a1415f8283017200bc01e800f018e3dd4059803a807b064c0c88098807723bc0ab4033816602e431593110d4e19fc0ab402f80660a0c00789210062031c7ba87ad000202e44d6802f02be34346808cff08460a143d080170e760b8447588e3218e103427486250506248415f8359286a0d3400a86890cd500ce00780c71eea152c7508ea3086e0872018c28300de003c08687b3011600cc018812e80670a0c00080b9057e02b40198315012900ce0a581490642444a018c00f021a194c00080a90f661eb43d08283124200c404b8127041a1afc2c18ec08063003c919402d819633b2012c1d91cae115472a400f806202e414182bf001e02ac012802d055a24842008168805b02cc14a82c50436107420c861108e6090a012c00f01660a541628299006202e415f802507b2441446a802d006611cc0f840338166126406e402d857e04aa012c00f057e04ac141800f058a009401880ab017200b40a58169124100b60078295053202e414182bf083a41dc20c87bd08e60a8c55a91b5027e435a012c02d234d003e15f803b006610743088331051e00c405c8283007a0b1c02b800d00d20c9c01282bf00665d8483b8283017200c41478331083a184402b800f001a0a4c23c818f02160154490405780660a4c45b84df090900f60b1803a806700cc01b82da8077009415f92e100020a0c01d82b1020e00f43d687a103565d8487891dd0492081c019829102760a84247858b2916119201ec03b05620a0c15f803d005a00dc18781c2807b00ec158803c80770a0c05c89ad004a015c3d9879d0082005c01d851b1d8a3b2409384551a0200b494d831a80af0a0c01e802d006e085201ec2bf061e106201dce271c5a10ec7144031807606540c982bf25c202e41418031043609ecbb08c3680630a0c5b98025057e07cc01e8c810062248201ec00500ae0c6c20c402581720a0c460802507220e2c5b883390075009601280b9057e292401e800523665d849bd87bd194e07f201ec02501720afc524829121ba10bc91c86150c1a0bd492091bb23d208cc55780f680770afc970828316e60e0c1c882ff000204ec5e1402581720afc524879d061d000605c8283057e0a9c01d929d00e200f401292e11492028c18080010f7a0c1405b812d01da3c54002937b01822e040fe400194920a448d990770c7248e40048aaf05ea016400080be804b00f4063803b004a03040a640a3807a0a9c05c8283057e4b848dd9249014500f603882dd01b20a9c063803b004a0a0c05c8921057e1e8420a90dd190e00f40b19326807b0c045bc803d024d030601d929d050602e449089ad03a202de05c807111820b7406c80c7007600941418921057e0f3c07c80b7067e0ce40f9810907260b3c5bc93ab01ea049a038c0c700764a7401282830172248415f80c1021a1e840f089ad00e203140e880f914ad03160628e49048e33ba062c11d087a1124723407181522de403880c502be0472038c15900e1030615380c700764a7401282830172248415f92e101821e848ee824906022de44d680ed018a07441e789ec818b376421e8cd281830afc97082a7018e00ec01282830172248402a803724921074051c7bd014603e419782a28147042489e83ab2a01) (q (ReplayFast.packedGroup 6 0xe40a140178002069c00982c9002e432401082e91dcd0086a4790a9084203a400087bb184a015c0ff40178002108407480d28027005c00887b50002069ca1a803500421e8c1b581030046025415a88ef0fc21f74046837d07122cc415d87530c5e18c4b6380128047008400b87b50002069c00894350206005415a834b0f46195c33a86310046437405080250fc204dc6334025806a004404a4023802e004432b86750c620d9485492ab00421ed400081a7006a1ebc4d0810303060c2400d840703f5008600b81030f6a1ebc000801902e2078c0d390f1037d006e5888b0f0fd62bca00bc7b50002010c00b89ad00de1ed400d802106de0c5404a89210aae000403b40218036005c4d689210aae01bc3da87a3000200845cc809500ed00861af800115220744715401b8f6a001e00081a70082001a00bc7b5002e0d1c02c8006802f1ed40008043002e060c04a401780de1ed43d787a30002006400d91b9050a26cc4908021002e2684a1a8065002a36146978d970d161a242ae864f0e7601b2010c7b500b1006600c802500dd006600080190037186c52c801b0042008c81c84531b1d008e22b84511af9008630d8a590036087c6c2401b83be069c0cf40198056006c05280370042361481f8019055a40fc2219021195a08cc10487ba803336142219021195a08cc24f8661055a07fc6e8892121922304217849d1e623d7c82080190c8a09b401140218036008402e81f708ae1104812405d809a029411982ad03fe432446082d0809b2d7422b8cba807f0ab40ff8a48804300dc00d80a5005600fc28c89ad059246b4970881100ea005401082ad1dcd008601f8519014a026c010403f9b32115c8284021807e115c6cb8d1f19ca0bac010403fa09e3cd46e18e1d0472008201bc01b014a08cc0158211249200dc01f855702b626b40fb8b5d03fe1eea01fc0a5050a361481f8443204226cc5b680150dc2082a00dc01b084205ec142803f009a26b402e93bd2089013631782c902ed00fe00d8421050a00ac28b803f1359006e142801b007e26b49de804c807f2dbc2a2401b813e006c002806921b9006e015806b1b0a408424f8dd100e2402400d805f118243747af82ad093a4104136864b004601944904023807e0d2c4d680a11b7e01cc0578023104a047c42c405f850a01c432b807729ee0a1402f8b6f2089017e32b8d850ece1efc02f8f5f04020be40b9816680bf017ca1c892080ef01946c2406b80e2027c035844d00d20a1401589ad0a324ef46cc4071855a49a2035c285005601ac4d68519277a404a035c02b1aca056c034c1d3124100ae0358e5f055a00ac0008e60805700ac732806b1cbe2ec45d9844b087e115c7298e59033633d2015c06b1cbe01c49358e53056a000473084331cb201a4015922a80e300040358e5f19ea2ec45d98e61089a11047298e5921e2067c159884280d7000425d82a480d301bc5d88bb31cc233d422684571ca6399408782111241017628d85151cc1016614882ee80af19940dc405380a603f202ac0010365010615a832a80730004957803923aa18f4341836b25160ec416a817501f60c5c5c884d726fe01040c34053823634e422a8f98809f05bc012404180ba0004008814f059a021416a916b22ea4872012c001004a014c0818b54804b0094020879b000215140da4041804a000411f820f0f1e10648649563135a02d470f810304260812012c025055a0102026c28b20410106020804d056a000417484010396469408187c2809b00440008041245626b49de807c80830ae401583330842233a01ac001006a0bda01ec291053900d601a823f009900d616f8035020600f4915804100d64ab2026c035007a040c02681cb234a0a32026c2b5006a0bf42004035847e00d4153836d051a03cc0c581890a0a479c2dd4035806a0044153836d05be0d440278674806b195c01e8dcf006900f600882b9007a0a9c1b6835125a600f415383330b06004415c8b6f254100f601e80b106aa040c15380f3126a00ac21082b9039500f61b682b90312062c058803d051a43ec11e403d85720624099803d05920acc26980eb04d500f62c3803d05e5012e0828d071dbe11047644043850a0a92020c62d03920a9c3df4029828200a412e929b247d00f61c281ac80772d3c59f844b169500ce16180e2805f036c0b58287198d00461428010805b0274524401180020042013c23f014210bc86e860d1296019c03b802700f1009600082a480230ac4152400f80020cf2006c23f0003003c00680010f7246dc016400f80021ee48db800f0022073421e84551d91004615f80b900222922007c02f057e00043db91b7001e0c3c87d400f801a00043dc825f001a00043d287b901720a0c15f800f135a010401e8025149200cc01d80c2807b2d1c0a98ba6804b005c012815302c1003e15f90d1001d00b60ed81dd04cd0096012802c80772dcc5b880d4806729245a38b4503f900be141892080230a44007c00d00021edc106400d857e0a0c05c8001001e46dc14a82ad050a0044019803b04aa4c444868081085e4c9c0068131005d00ee14180b90002003c8db80150f621e9424e8921093e23043db87b9002e019467c8d071a1a342c666864f017a187439d867904da1aea019c001055a0a148db86ad0063319c00a40118172003c15680110002) (ReplayFast.packedGroup 5 0x41ac8338839033a034418189ad18d250ec4db894f05522e6434a80028027002400289a90026253c08a8016802700441858013136e06440a8800d24be26048a789ad01fe008463380330029005e004830b002626dc1a780051352171caa28831135a0e7cae38980802705440c182a9012226b40a481d10055002615a8005001226a2002c011056a0f9400280130fce02549d18183131e006c4d64013802226cc002959d107221ec30f40059272005c00883e51366007c008800109c200344d08127080e1574002832d01c90016008800d002643ec200841900320012013c0630052005200bc293002d0076008906720d600744d9402584fe253a001c2a90005008e18a89b6803b4eec00e40218586063200dc3a30301000e000800280330a4c023401780020b9a005c035001600441a58001047e001402781ef05b5001e15380068007000c3e24013800600048788ee70f89000e00d80010006004c02540098fce0ba2002c0630061000e0018013000a000403780d2800b00040098017000a000c03789ad11820ab449090c90aae3cb2001c0170206000c002801300020ab400480a1085e183491280d28013001400b810306d60d94009800101a60ab4957849d006a127c14288c1001207d415e81e5026e2db44868240801300d415d80931139001600b88c10026000400d8067011e00240088035056a008c013829108be009400c84ad000a008490082bb00a609a44d940278026005c00d8001005a019a012c2b500020a440d3845f241e30ec18f87e70032039c11996c10041008e0018001004d0086002859526f607f2004c001047e0082002c009000a1044b7f40218002004c00d8067002e292449090c9063226b42ab8127038d006e081806e80332c1414d4017802e0064158879f054e004c00082970fce08cc21080e9047e10a4215849f093a018c069801b21d609f41c581e52e15006e4f4811280330b24000803d084203a400b82b1024e004c0008ed51da6115c6814017802e015400b8363068e0da401a842101d2004c00081a7093e248493e801900360bb409c401b80022b1c29b919d266606ec773401980021084074801301a5005e00b842101d20b240098001034e248400c806705360cd44d090d103463b9c87d8015158e01fc237802e8033005c0098495050a00040d38921084203a40c18021003608cc00c8ac704120134656401b8002060c21080e9034e2484142849500420194594801b0566059403d805726ca1eea00dc28500023b9c00d87bb0aba2d2c01f4021834e2fcc05289a100ca00ec10181650035005e0098001034e005c0088127291e42a421080e9028a))) (q (ReplayFast.packedGroup 3 0x24e44a78011001a26842d58049000224841f28003012a0c540c1898f135a50ec422906b107221e40ce92e301a2258400289811e96021c5198972800b0044a1d906b10f23244070876723de0142001c00d134216ac024800310f221ec8358839033a5d5c00e89b70046060c0ea4003802226cc1558230800300440028151001a26a400080090006263c18a89b7002624e46028981002a253c186834918ce009a00ac39f0221004e0088003131e0c544db83c1001200144d4800d134226cc2d48377130225843b084fb129e0d640444003801200144d4800d13420eec1a78013009224e42d585a90512260443c887b0ec2) (q (ReplayFast.packedGroup 1 0x4400680011242000c02289ad03620094002804907ca26cc858800912e6007c06789b68013236c05384a3001d0016149806100b5000e00089210016) (ReplayFast.packedGroup 0 0x71332)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok38342 : (runProg 6 (evenMask 217) (s38342,get4 s38342 0) p38342).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H3_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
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
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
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
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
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
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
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
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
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
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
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
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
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
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z895 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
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
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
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
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1179 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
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
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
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
  have Z1260 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1261 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1310 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1311 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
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
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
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
  have Z1624 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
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
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1880 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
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
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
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
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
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
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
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
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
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
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2265 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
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
  have Z2443 := (m.upC 47 0 [46, 39, 63] (by decide))
  have Z2452 := (m.upC 47 0 [43, 39, 63] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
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
  have Z2523 := (m.upC 49 0 [48, 51, 53] (by decide))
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
  have Z2577 := (m.upC 50 0 [51, 48, 58] (by decide))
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
  have Z2638 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2644 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2693 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2737 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2746 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2753 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2758 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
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
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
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
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2829 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2842 := (m.upC 55 0 [54, 53, 63] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2845 := (m.upC 55 0 [54, 51, 63] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2849 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2850 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2851 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2854 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2855 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2856 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2858 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2859 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2874 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2875 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2880 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2881 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2882 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2883 := (m.upC 55 1 [51, 63, 39] (by decide))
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
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2969 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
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
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3043 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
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
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3216 := (m.upC 62 0 [63, 58, 54] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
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
  have Z3285 := (m.lowC 63 0 [62, 61, 59, 55, 47] (by decide))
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
  have Z3318 := (m.conC 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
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
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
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
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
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
  have Z3773 := (m.bitC 48 4 (by decide))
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
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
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
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3888 := (m.bitC 63 1 (by decide))
  have Z4041 := (m.poolC true [7, 61] [16] 0 0 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4043 := (m.poolC true [7, 61] [32] 0 0 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 62] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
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
  have Z6012 := (m.poolC false [3, 53] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 54] [12] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 57] [12] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 58] [12] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 63] [12] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 63] [60] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [12] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [12] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 43] [12] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 57] [12] 1 0 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6170 := (m.poolC false [9, 10] [12] 1 0 (by decide))
  have Z6174 := (m.poolC false [9, 15] [12] 1 0 (by decide))
  have Z6180 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6186 := (m.poolC false [9, 23] [12] 1 0 (by decide))
  have Z6190 := (m.poolC false [9, 27] [12] 1 0 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [9, 39] [12] 1 0 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6226 := (m.poolC false [9, 58] [12] 1 0 (by decide))
  have Z6234 := (m.poolC false [10, 15] [12] 1 0 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6246 := (m.poolC false [10, 23] [12] 1 0 (by decide))
  have Z6248 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6254 := (m.poolC false [10, 33] [12] 1 0 (by decide))
  have Z6262 := (m.poolC false [10, 39] [12] 1 0 (by decide))
  have Z6264 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6266 := (m.poolC false [10, 43] [12] 1 0 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [10, 53] [60] 0 1 (by decide))
  have Z6290 := (m.poolC false [10, 63] [12] 1 0 (by decide))
  have Z6292 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [12] 1 0 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6298 := (m.poolC false [15, 18] [12] 1 0 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6302 := (m.poolC false [15, 23] [12] 1 0 (by decide))
  have Z6303 := (m.poolC false [15, 23] [60] 0 0 (by decide))
  have Z6304 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6306 := (m.poolC false [15, 27] [12] 1 0 (by decide))
  have Z6308 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6310 := (m.poolC false [15, 33] [12] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6314 := (m.poolC false [15, 34] [12] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6317 := (m.poolC false [15, 39] [12] 0 0 (by decide))
  have Z6318 := (m.poolC false [15, 39] [12] 1 0 (by decide))
  have Z6319 := (m.poolC false [15, 39] [60] 0 0 (by decide))
  have Z6322 := (m.poolC false [15, 43] [12] 1 0 (by decide))
  have Z6324 := (m.poolC false [15, 43] [60] 0 1 (by decide))
  have Z6326 := (m.poolC false [15, 51] [12] 1 0 (by decide))
  have Z6328 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6330 := (m.poolC false [15, 53] [12] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 54] [12] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 57] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 58] [12] 1 0 (by decide))
  have Z6344 := (m.poolC false [15, 58] [60] 0 1 (by decide))
  have Z6346 := (m.poolC false [15, 63] [12] 1 0 (by decide))
  have Z6347 := (m.poolC false [15, 63] [60] 0 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 43] [12] 1 0 (by decide))
  have Z6376 := (m.poolC false [17, 43] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 53] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 58] [12] 1 0 (by decide))
  have Z6397 := (m.poolC false [17, 63] [12] 0 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [12] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 27] [12] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 33] [12] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 39] [12] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6438 := (m.poolC false [18, 57] [12] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6450 := (m.poolC false [23, 27] [12] 1 0 (by decide))
  have Z6452 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6454 := (m.poolC false [23, 33] [12] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 34] [12] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6462 := (m.poolC false [23, 39] [12] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 43] [12] 1 0 (by decide))
  have Z6468 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6470 := (m.poolC false [23, 51] [12] 1 0 (by decide))
  have Z6472 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [23, 53] [60] 0 1 (by decide))
  have Z6478 := (m.poolC false [23, 54] [12] 1 0 (by decide))
  have Z6482 := (m.poolC false [23, 57] [12] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 58] [12] 1 0 (by decide))
  have Z6488 := (m.poolC false [23, 58] [60] 0 1 (by decide))
  have Z6490 := (m.poolC false [23, 63] [12] 1 0 (by decide))
  have Z6494 := (m.poolC false [27, 33] [12] 1 0 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [27, 39] [12] 1 0 (by decide))
  have Z6508 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6510 := (m.poolC false [27, 51] [12] 1 0 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [27, 54] [12] 1 0 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6542 := (m.poolC false [33, 43] [12] 1 0 (by decide))
  have Z6544 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 54] [12] 1 0 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 58] [12] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 63] [12] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 43] [12] 1 0 (by decide))
  have Z6576 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 54] [12] 1 0 (by decide))
  have Z6602 := (m.poolC false [39, 43] [12] 1 0 (by decide))
  have Z6604 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6614 := (m.poolC false [39, 54] [12] 1 0 (by decide))
  have Z6622 := (m.poolC false [39, 58] [12] 1 0 (by decide))
  have Z6626 := (m.poolC false [39, 63] [12] 1 0 (by decide))
  have Z6628 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [43, 57] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [43, 58] [60] 0 1 (by decide))
  have Z6650 := (m.poolC false [43, 63] [12] 1 0 (by decide))
  have Z6652 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6670 := (m.poolC false [51, 63] [12] 1 0 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 58] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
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
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 58] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 58] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 58, 63] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 58] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 58] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 10, 53] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 58] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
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
  have Z7321 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [10, 27, 53] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [10, 33, 53] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [10, 33, 54] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 63] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [10, 51, 53] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 58] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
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
  have Z7459 := (m.poolC false [15, 34, 58] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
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
  have Z7477 := (m.poolC false [15, 51, 58] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 53, 58] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 54, 58] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 57, 58] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 58, 63] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 33, 54] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 43, 57] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 33, 58] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 34, 57] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 34, 58] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 58] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 43, 57] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 58, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 54, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 58] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 43, 58] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 54, 58] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 58, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 58] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 54, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 58, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [43, 54, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [43, 57, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [43, 58, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [51, 58, 63] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  intro h8 h16 h20 h62 h72 h80 h84 h100 h103 h124 h126
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u62 := negOk (f:=f) (i:=62) (fun eq => h62 ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u29 := Z1466
  have u93 := Z1467
  have u39 := (R u103 Z1977 103)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u60 := (R u124 Z3052 124)
  have u17 := (R (R (R (R Z4041 u8 8) u62 62) u72 72) u126 126)
  have u81 := (R (R (R (R Z4042 u8 8) u62 62) u72 72) u126 126)
  have u33 := (R (R (R (R Z4043 u8 8) u62 62) u72 72) u126 126)
  have u97 := (R (R (R (R Z4044 u8 8) u62 62) u72 72) u126 126)
  have u36 := (R (R (R (R (R Z4866 u8 8) u62 62) u72 72) u100 100) u126 126)
  have good : Claims4 f s38342 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),(R u124 Z3309 124),Z7748,(R u1 Z5 1)⟩,⟨(R u20 Z995 20),(R (R Z5100 u62 62) u126 126),(R u20 Z995 20),(R u20 Z995 20)⟩,⟨(R Z1657 u80 80),Z6382,(R Z1657 u80 80),(R Z1657 u80 80)⟩,⟨(R Z2486 u80 80),Z7240,(R Z2486 u80 80),(R Z2486 u80 80)⟩⟩,⟨⟨Z247,Z3618,Z247,Z247⟩,⟨Z1184,Z5498,Z1184,Z1184⟩,⟨Z1966,Z6562,Z1966,Z1966⟩,⟨(R u113 Z2719 113),(R (R Z7414 u16 16) u80 80),(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨Z504,Z3883,Z504,Z504⟩,⟨Z1355,(R (R Z5800 u62 62) u126 126),Z1355,Z1355⟩,⟨Z2179,(R (R Z6784 u16 16) u80 80),Z2179,Z2179⟩,⟨Z2864,Z7494,Z2864,Z2864⟩⟩,⟨⟨(R Z612 u80 80),(R (R (R (R Z4836 u8 8) u62 62) u72 72) u126 126),(R Z612 u80 80),(R Z612 u80 80)⟩,⟨(R u93 Z1486 93),Z6170,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u109 Z2313 109),Z6864,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨(R u124 Z3031 124),Z7648,(R u124 Z3031 124),(R u124 Z3031 124)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3382,Z7781,(R u1 Z43 1)⟩,⟨(R u29 Z1044 29),(R (R Z5188 u62 62) u126 126),(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z1765,Z6420,Z1765,Z1765⟩,⟨(R u49 Z2528 49),(R (R Z7295 u16 16) u80 80),(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨(R Z295 u72 72),Z3719,(R Z295 u72 72),(R Z295 u72 72)⟩,⟨(R u20 Z1208 20),(R (R Z5570 u62 62) u126 126),(R u20 Z1208 20),(R u20 Z1208 20)⟩,⟨(R u103 Z2012 103),Z6628,(R u103 Z2012 103),(R u103 Z2012 103)⟩,⟨Z2773,(R (R Z7434 u16 16) u80 80),Z2773,Z2773⟩⟩,⟨⟨Z531,(R (R (R (R Z4749 u8 8) u62 62) u72 72) u126 126),Z531,Z531⟩,⟨Z1383,Z5962,Z1383,Z1383⟩,⟨Z2212,Z6806,Z2212,Z2212⟩,⟨Z2881,Z7521,Z2881,Z2881⟩⟩,⟨⟨Z696,(R (R (R (R Z4874 u8 8) u62 62) u72 72) u126 126),Z696,Z696⟩,⟨(R u29 Z1502 29),Z6252,(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u45 Z2330 45),Z6912,(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨(R u124 Z3086 124),Z7666,(R u124 Z3086 124),(R u124 Z3086 124)⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3458,Z7829,(R u1 Z92 1)⟩,⟨Z1122,Z5278,Z1122,Z1122⟩,⟨(R u36 Z1827 36),Z6466,(R u36 Z1827 36),(R u36 Z1827 36)⟩,⟨Z2575,Z7344,Z2575,Z2575⟩⟩,⟨⟨Z406,Z3773,Z406,Z406⟩,⟨(R u29 Z1255 29),(R (R Z5623 u62 62) u126 126),(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z2044,Z6715,Z2044,Z2044⟩,⟨Z2817,(R (R Z7451 u16 16) u80 80),Z2817,Z2817⟩⟩,⟨⟨Z557,(R (R Z4771 u8 8) u72 72),Z557,Z557⟩,⟨Z1411,Z5994,Z1411,Z1411⟩,⟨Z2237,Z6826,Z2237,Z2237⟩,⟨(R u113 Z2928 113),Z7572,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R Z774 u80 80),(R (R Z4935 u62 62) u126 126),(R Z774 u80 80),(R Z774 u80 80)⟩,⟨(R u29 Z1557 29),(R (R Z6304 u16 16) u80 80),(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R u45 Z2386 45),Z7022,(R u45 Z2386 45),(R u45 Z2386 45)⟩,⟨(R u124 Z3102 124),Z7691,(R u124 Z3102 124),(R u124 Z3102 124)⟩⟩⟩,⟨⟨⟨Z139,Z3536,Z139,Z139⟩,⟨Z1146,Z5437,Z1146,Z1146⟩,⟨(R u109 Z1905 109),Z6512,(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨(R u113 Z2615 113),Z7382,(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨Z478,Z3847,Z478,Z478⟩,⟨Z1323,(R (R Z5696 u62 62) u126 126),Z1323,Z1323⟩,⟨Z2136,Z6760,Z2136,Z2136⟩,⟨Z2841,(R (R Z7469 u16 16) u80 80),Z2841,Z2841⟩⟩,⟨⟨Z580,(R (R (R (R Z4811 u8 8) u62 62) u72 72) u126 126),Z580,Z580⟩,⟨Z1445,Z6034,Z1445,Z1445⟩,⟨(R Z2265 u60 60),Z6845,(R Z2265 u60 60),(R Z2265 u60 60)⟩,⟨(R u124 Z2988 124),Z7618,(R u124 Z2988 124),(R u124 Z2988 124)⟩⟩,⟨⟨Z936,Z5005,Z936,Z936⟩,⟨(R u93 Z1595 93),(R (R Z6340 u16 16) u80 80),(R u93 Z1595 93),(R u93 Z1595 93)⟩,⟨Z2452,(R (R Z7188 u16 16) u80 80),Z2452,Z2452⟩,⟨Z3260,Z7719,Z3260,Z3260⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3321,Z7753,(R u65 Z21 65)⟩,⟨(R u20 Z999 20),Z5120,(R u20 Z999 20),(R u20 Z999 20)⟩,⟨Z1729,Z6394,Z1729,Z1729⟩,⟨(R u49 Z2496 49),Z7250,(R u49 Z2496 49),(R u49 Z2496 49)⟩⟩,⟨⟨Z265,Z3637,Z265,Z265⟩,⟨Z1193,Z5514,Z1193,Z1193⟩,⟨Z1971,Z6574,Z1971,Z1971⟩,⟨Z2737,(R (R Z7421 u16 16) u80 80),Z2737,Z2737⟩⟩,⟨⟨Z508,Z3888,Z508,Z508⟩,⟨Z1359,(R (R Z5816 u62 62) u126 126),Z1359,Z1359⟩,⟨Z2184,(R (R Z6788 u16 16) u80 80),Z2184,Z2184⟩,⟨Z2869,Z7501,Z2869,Z2869⟩⟩,⟨⟨(R Z616 u80 80),(R (R Z4842 u8 8) u72 72),(R Z616 u80 80),(R Z616 u80 80)⟩,⟨(R u93 Z1490 93),Z6186,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u109 Z2317 109),Z6870,(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨(R u124 Z3035 124),Z7652,(R u124 Z3035 124),(R u124 Z3035 124)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3412,Z7793,(R u65 Z63 65)⟩,⟨(R u93 Z1082 93),(R (R Z5220 u62 62) u126 126),(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨(R u103 Z1808 103),Z6432,(R u103 Z1808 103),(R u103 Z1808 103)⟩,⟨(R u49 Z2532 49),(R (R Z7299 u16 16) u80 80),(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨Z300,Z3733,Z300,Z300⟩,⟨Z1216,(R (R Z5586 u62 62) u126 126),Z1216,Z1216⟩,⟨(R u103 Z2019 103),Z6644,(R u103 Z2019 103),(R u103 Z2019 103)⟩,⟨(R Z2782 u126 126),(R (R Z7438 u16 16) u80 80),(R Z2782 u126 126),(R Z2782 u126 126)⟩⟩,⟨⟨Z542,(R (R Z4754 u8 8) u72 72),Z542,Z542⟩,⟨Z1394,(R (R Z5970 u16 16) u80 80),Z1394,Z1394⟩,⟨Z2219,Z6811,Z2219,Z2219⟩,⟨Z2885,Z7532,Z2885,Z2885⟩⟩,⟨⟨(R Z719 u80 80),(R (R (R (R Z4887 u8 8) u62 62) u72 72) u126 126),(R Z719 u80 80),(R Z719 u80 80)⟩,⟨(R u29 Z1508 29),Z6266,(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u45 Z2336 45),(R (R Z6936 u16 16) u80 80),(R u45 Z2336 45),(R u45 Z2336 45)⟩,⟨(R u124 Z3090 124),Z7672,(R u124 Z3090 124),(R u124 Z3090 124)⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3464,Z7834,(R u1 Z103 1)⟩,⟨Z1128,Z5297,Z1128,Z1128⟩,⟨(R u36 Z1831 36),Z6476,(R u36 Z1831 36),(R u36 Z1831 36)⟩,⟨(R u49 Z2587 49),Z7354,(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨(R u65 Z441 65),Z3814,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u93 Z1281 93),(R (R Z5641 u62 62) u126 126),(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨(R u103 Z2064 103),Z6730,(R u103 Z2064 103),(R u103 Z2064 103)⟩,⟨(R u103 Z2821 103),(R (R Z7455 u16 16) u80 80),(R u103 Z2821 103),(R u103 Z2821 103)⟩⟩,⟨⟨Z561,(R (R Z4777 u8 8) u72 72),Z561,Z561⟩,⟨(R u20 Z1415 20),Z6002,(R u20 Z1415 20),(R u20 Z1415 20)⟩,⟨Z2241,Z6830,Z2241,Z2241⟩,⟨Z2942,Z7581,Z2942,Z2942⟩⟩,⟨⟨(R u20 Z895 20),Z4962,(R u20 Z895 20),(R u20 Z895 20)⟩,⟨(R u29 Z1567 29),(R (R Z6312 u16 16) u80 80),(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u109 Z2409 109),(R (R Z7080 u16 16) u80 80),(R u109 Z2409 109),(R u109 Z2409 109)⟩,⟨(R u109 (R u93 Z3147 93) 109),Z7696,(R u109 (R u93 Z3147 93) 109),(R u109 (R u93 Z3147 93) 109)⟩⟩⟩,⟨⟨⟨(R (R Z189 u72 72) u100 100),Z3572,(R (R Z189 u72 72) u100 100),(R (R Z189 u72 72) u100 100)⟩,⟨Z1155,Z5448,Z1155,Z1155⟩,⟨Z1924,Z6534,Z1924,Z1924⟩,⟨Z2628,(R (R Z7399 u16 16) u80 80),Z2628,Z2628⟩⟩,⟨⟨Z489,Z3853,Z489,Z489⟩,⟨Z1335,(R (R Z5707 u62 62) u126 126),Z1335,Z1335⟩,⟨Z2156,Z6767,Z2156,Z2156⟩,⟨Z2845,(R (R Z7473 u16 16) u80 80),Z2845,Z2845⟩⟩,⟨⟨(R Z588 u16 16),(R (R Z4815 u8 8) u72 72),(R Z588 u16 16),(R Z588 u16 16)⟩,⟨(R u124 Z1452 124),Z6050,(R u124 Z1452 124),(R u124 Z1452 124)⟩,⟨(R u124 Z2274 124),Z6849,(R u124 Z2274 124),(R u124 Z2274 124)⟩,⟨Z3011,Z7634,Z3011,Z3011⟩⟩,⟨⟨Z980,Z5022,Z980,Z980⟩,⟨(R Z1627 u16 16),(R (R Z6347 u16 16) u80 80),(R Z1627 u16 16),(R Z1627 u16 16)⟩,⟨(R Z2459 u16 16),(R (R Z7193 u16 16) u80 80),(R Z2459 u16 16),(R Z2459 u16 16)⟩,⟨Z3272,Z7731,Z3272,Z3272⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u81 81) u97 97),Z3327,Z7764,(R (R (R u65 Z34 65) u81 81) u97 97)⟩,⟨(R u20 Z1003 20),Z5158,(R u20 Z1003 20),(R u20 Z1003 20)⟩,⟨Z1756,Z6402,Z1756,Z1756⟩,⟨(R u113 Z2508 113),Z7259,(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨Z281,Z3649,Z281,Z281⟩,⟨Z1198,Z5526,Z1198,Z1198⟩,⟨Z1975,Z6586,Z1975,Z1975⟩,⟨Z2757,(R (R Z7425 u16 16) u80 80),Z2757,Z2757⟩⟩,⟨⟨Z512,(R (R Z4737 u8 8) u72 72),Z512,Z512⟩,⟨Z1369,(R (R Z5852 u62 62) u126 126),Z1369,Z1369⟩,⟨Z2188,(R (R Z6792 u16 16) u80 80),Z2188,Z2188⟩,⟨Z2873,Z7506,Z2873,Z2873⟩⟩,⟨⟨(R u109 (R u93 Z654 93) 109),(R (R Z4848 u8 8) u72 72),(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨(R u93 Z1494 93),Z6210,(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u109 Z2321 109),Z6874,(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨Z3051,Z7656,Z3051,Z3051⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3430,Z7798,(R u65 Z67 65)⟩,⟨Z1098,(R (R Z5245 u62 62) u126 126),Z1098,Z1098⟩,⟨(R u36 Z1819 36),Z6444,(R u36 Z1819 36),(R u36 Z1819 36)⟩,⟨(R u113 Z2552 113),(R (R Z7303 u16 16) u80 80),(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨Z340,Z3759,Z340,Z340⟩,⟨Z1236,Z5593,Z1236,Z1236⟩,⟨(R u103 Z2025 103),Z6656,(R u103 Z2025 103),(R u103 Z2025 103)⟩,⟨(R Z2786 u126 126),(R (R Z7443 u16 16) u80 80),(R Z2786 u126 126),(R Z2786 u126 126)⟩⟩,⟨⟨Z546,(R (R Z4759 u8 8) u72 72),Z546,Z546⟩,⟨Z1401,Z5978,Z1401,Z1401⟩,⟨Z2224,Z6818,Z2224,Z2224⟩,⟨Z2889,Z7551,Z2889,Z2889⟩⟩,⟨⟨Z724,(R (R (R (R Z4896 u8 8) u62 62) u72 72) u126 126),Z724,Z724⟩,⟨(R u93 Z1531 93),Z6290,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u109 Z2359 109),(R (R Z6945 u16 16) u80 80),(R u109 Z2359 109),(R u109 Z2359 109)⟩,⟨(R u124 Z3094 124),Z7678,(R u124 Z3094 124),(R u124 Z3094 124)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3493,Z7842,(R u65 Z117 65)⟩,⟨Z1135,(R (R Z5312 u62 62) u126 126),Z1135,Z1135⟩,⟨(R u36 Z1835 36),Z6488,(R u36 Z1835 36),(R u36 Z1835 36)⟩,⟨(R u49 Z2591 49),Z7358,(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨Z459,Z3820,Z459,Z459⟩,⟨(R u93 Z1293 93),Z5654,(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨(R u45 Z2084 45),Z6742,(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨Z2828,(R (R Z7460 u16 16) u80 80),Z2828,Z2828⟩⟩,⟨⟨Z565,(R (R Z4783 u8 8) u72 72),Z565,Z565⟩,⟨(R u20 Z1421 20),Z6012,(R u20 Z1421 20),(R u20 Z1421 20)⟩,⟨Z2246,Z6834,Z2246,Z2246⟩,⟨(R (R Z2969 u60 60) u62 62),Z7596,(R (R Z2969 u60 60) u62 62),(R (R Z2969 u60 60) u62 62)⟩⟩,⟨⟨Z927,Z4978,Z927,Z927⟩,⟨(R u93 Z1581 93),(R (R Z6318 u16 16) u80 80),(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u109 (R u103 Z2419 103) 109),Z7157,(R u109 (R u103 Z2419 103) 109),(R u109 (R u103 Z2419 103) 109)⟩,⟨Z3216,Z7702,Z3216,Z3216⟩⟩⟩,⟨⟨⟨(R (R (R Z193 u72 72) u84 84) u100 100),Z3591,(R (R (R Z193 u72 72) u84 84) u100 100),(R (R (R Z193 u72 72) u84 84) u100 100)⟩,⟨Z1170,(R (R Z5462 u62 62) u126 126),Z1170,Z1170⟩,⟨Z1943,Z6542,Z1943,Z1943⟩,⟨(R u124 Z2659 124),(R (R Z7403 u16 16) u80 80),(R u124 Z2659 124),(R u124 Z2659 124)⟩⟩,⟨⟨Z496,Z3857,Z496,Z496⟩,⟨Z1343,Z5734,Z1343,Z1343⟩,⟨Z2164,Z6773,Z2164,Z2164⟩,⟨Z2851,(R (R Z7478 u16 16) u80 80),Z2851,Z2851⟩⟩,⟨⟨Z594,(R (R Z4822 u8 8) u72 72),Z594,Z594⟩,⟨(R u29 Z1468 29),Z6066,(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨Z2281,Z6855,Z2281,Z2281⟩,⟨(R Z3021 u60 60),Z7638,(R Z3021 u60 60),(R Z3021 u60 60)⟩⟩,⟨⟨(R (R Z985 u81 81) u84 84),Z5041,(R (R Z985 u81 81) u84 84),(R (R Z985 u81 81) u84 84)⟩,⟨(R Z1631 u16 16),Z6356,(R Z1631 u16 16),(R Z1631 u16 16)⟩,⟨Z2467,(R (R Z7197 u16 16) u80 80),Z2467,Z2467⟩,⟨(R (R Z3285 u60 60) u62 62),Z7737,(R (R Z3285 u60 60) u62 62),(R (R Z3285 u60 60) u62 62)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z3339,Z7774,(R u1 Z38 1)⟩,⟨(R u20 Z1007 20),Z5177,(R u20 Z1007 20),(R u20 Z1007 20)⟩,⟨(R (R Z1760 u97 97) u100 100),Z6410,(R (R Z1760 u97 97) u100 100),(R (R Z1760 u97 97) u100 100)⟩,⟨(R u113 (R (R Z2521 u81 81) u97 97) 113),Z7277,(R u113 (R (R Z2521 u81 81) u97 97) 113),(R u113 (R (R Z2521 u81 81) u97 97) 113)⟩⟩,⟨⟨Z291,Z3708,Z291,Z291⟩,⟨(R u20 Z1202 20),Z5533,(R u20 Z1202 20),(R u20 Z1202 20)⟩,⟨(R u103 Z2007 103),Z6612,(R u103 Z2007 103),(R u103 Z2007 103)⟩,⟨Z2763,(R (R Z7429 u16 16) u80 80),Z2763,Z2763⟩⟩,⟨⟨Z522,(R (R Z4742 u8 8) u72 72),Z522,Z522⟩,⟨Z1376,(R (R Z5864 u62 62) u126 126),Z1376,Z1376⟩,⟨Z2199,Z6799,Z2199,Z2199⟩,⟨Z2877,Z7512,Z2877,Z2877⟩⟩,⟨⟨Z671,(R (R (R (R Z4857 u8 8) u62 62) u72 72) u126 126),Z671,Z671⟩,⟨(R u93 Z1498 93),Z6238,(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u109 Z2325 109),Z6883,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨(R u124 Z3082 124),Z7660,(R u124 Z3082 124),(R u124 Z3082 124)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3452,Z7807,(R u65 Z71 65)⟩,⟨Z1114,Z5257,Z1114,Z1114⟩,⟨(R u36 Z1823 36),Z6456,(R u36 Z1823 36),(R u36 Z1823 36)⟩,⟨(R u113 Z2556 113),Z7321,(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨(R u103 Z344 103),Z3763,(R u103 Z344 103),(R u103 Z344 103)⟩,⟨(R Z1251 u72 72),Z5603,(R Z1251 u72 72),(R Z1251 u72 72)⟩,⟨(R u103 Z2029 103),Z6668,(R u103 Z2029 103),(R u103 Z2029 103)⟩,⟨Z2805,(R (R Z7447 u16 16) u80 80),Z2805,Z2805⟩⟩,⟨⟨Z551,(R (R (R (R Z4766 u8 8) u62 62) u72 72) u126 126),Z551,Z551⟩,⟨Z1407,Z5986,Z1407,Z1407⟩,⟨Z2231,Z6822,Z2231,Z2231⟩,⟨Z2893,Z7567,Z2893,Z2893⟩⟩,⟨⟨Z767,Z4907,Z767,Z767⟩,⟨Z1553,(R (R Z6298 u16 16) u80 80),Z1553,Z1553⟩,⟨(R Z2381 u126 126),Z6991,(R Z2381 u126 126),(R Z2381 u126 126)⟩,⟨(R u124 Z3098 124),Z7687,(R u124 Z3098 124),(R u124 Z3098 124)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3505,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1142,Z5430,Z1142,Z1142⟩,⟨(R u36 Z1840 36),Z6500,(R u36 Z1840 36),(R u36 Z1840 36)⟩,⟨(R u113 Z2605 113),Z7369,(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨Z472,Z3829,Z472,Z472⟩,⟨Z1311,Z5674,Z1311,Z1311⟩,⟨(R u109 Z2121 109),Z6755,(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨(R u103 Z2832 103),(R (R Z7465 u16 16) u80 80),(R u103 Z2832 103),(R u103 Z2832 103)⟩⟩,⟨⟨Z573,(R (R Z4804 u8 8) u72 72),Z573,Z573⟩,⟨(R u20 Z1430 20),Z6020,(R u20 Z1430 20),(R u20 Z1430 20)⟩,⟨(R u36 Z2253 36),Z6840,(R u36 Z2253 36),(R u36 Z2253 36)⟩,⟨(R u124 Z2976 124),Z7612,(R u124 Z2976 124),(R u124 Z2976 124)⟩⟩,⟨⟨(R (R Z931 u81 81) u84 84),Z4991,(R (R Z931 u81 81) u84 84),(R (R Z931 u81 81) u84 84)⟩,⟨(R u93 Z1591 93),(R (R Z6326 u16 16) u80 80),(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u109 (R u103 Z2423 103) 109),Z7179,(R u109 (R u103 Z2423 103) 109),(R u109 (R u103 Z2423 103) 109)⟩,⟨Z3237,Z7707,Z3237,Z3237⟩⟩⟩,⟨⟨⟨(R u65 Z227 65),Z3614,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1180,(R (R Z5479 u62 62) u126 126),Z1180,Z1180⟩,⟨Z1957,Z6552,Z1957,Z1957⟩,⟨(R u49 Z2682 49),(R (R Z7410 u16 16) u80 80),(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨Z500,Z3875,Z500,Z500⟩,⟨Z1348,Z5742,Z1348,Z1348⟩,⟨Z2171,(R (R Z6780 u16 16) u80 80),Z2171,Z2171⟩,⟨Z2855,(R (R Z7486 u16 16) u80 80),Z2855,Z2855⟩⟩,⟨⟨Z601,(R (R Z4827 u8 8) u72 72),Z601,Z601⟩,⟨(R u29 Z1477 29),Z6082,(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u45 Z2297 45),Z6859,(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨(R u124 Z3026 124),Z7644,(R u124 Z3026 124),(R u124 Z3026 124)⟩⟩,⟨⟨(R u20 Z991 20),(R (R Z5056 u62 62) u126 126),(R u20 Z991 20),(R u20 Z991 20)⟩,⟨(R Z1653 u80 80),Z6364,(R Z1653 u80 80),(R Z1653 u80 80)⟩,⟨Z2482,Z7204,Z2482,Z2482⟩,⟨Z3299,Z7742,Z3299,Z3299⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R u1 Z18 1) u17 17) u33 33),Z3310,Z7749,(R (R (R u1 Z18 1) u17 17) u33 33)⟩,⟨(R u20 Z996 20),Z5111,(R u20 Z996 20),(R u20 Z996 20)⟩,⟨(R Z1658 u80 80),Z6384,(R Z1658 u80 80),(R Z1658 u80 80)⟩,⟨(R Z2487 u80 80),Z7243,(R Z2487 u80 80),(R Z2487 u80 80)⟩⟩,⟨⟨Z255,Z3619,Z255,Z255⟩,⟨Z1186,(R (R Z5501 u62 62) u126 126),Z1186,Z1186⟩,⟨Z1967,Z6564,Z1967,Z1967⟩,⟨(R u113 Z2720 113),(R (R Z7415 u16 16) u80 80),(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨Z505,Z3884,Z505,Z505⟩,⟨Z1356,(R (R Z5805 u62 62) u126 126),Z1356,Z1356⟩,⟨Z2180,(R (R Z6785 u16 16) u80 80),Z2180,Z2180⟩,⟨Z2866,Z7495,Z2866,Z2866⟩⟩,⟨⟨(R Z613 u80 80),(R (R Z4837 u8 8) u72 72),(R Z613 u80 80),(R Z613 u80 80)⟩,⟨(R u93 Z1487 93),(R (R Z6174 u16 16) u80 80),(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u109 Z2314 109),Z6865,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨(R u124 Z3032 124),Z7649,(R u124 Z3032 124),(R u124 Z3032 124)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3385,Z7782,(R u1 Z44 1)⟩,⟨(R u93 Z1070 93),(R (R Z5192 u62 62) u126 126),(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨(R u36 Z1773 36),Z6424,(R u36 Z1773 36),(R u36 Z1773 36)⟩,⟨(R u49 Z2529 49),(R (R Z7296 u16 16) u80 80),(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨(R Z296 u72 72),Z3722,(R Z296 u72 72),(R Z296 u72 72)⟩,⟨Z1210,(R (R Z5575 u62 62) u126 126),Z1210,Z1210⟩,⟨(R u103 Z2013 103),Z6630,(R u103 Z2013 103),(R u103 Z2013 103)⟩,⟨Z2776,(R (R Z7435 u16 16) u80 80),Z2776,Z2776⟩⟩,⟨⟨Z536,(R (R Z4750 u8 8) u72 72),Z536,Z536⟩,⟨Z1384,Z5964,Z1384,Z1384⟩,⟨Z2214,Z6807,Z2214,Z2214⟩,⟨Z2882,Z7522,Z2882,Z2882⟩⟩,⟨⟨Z714,(R (R Z4875 u8 8) u72 72),Z714,Z714⟩,⟨(R u29 Z1503 29),Z6254,(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R u45 Z2331 45),(R (R Z6917 u16 16) u80 80),(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨(R u124 Z3087 124),Z7667,(R u124 Z3087 124),(R u124 Z3087 124)⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3460,Z7831,(R u1 Z99 1)⟩,⟨Z1124,Z5279,Z1124,Z1124⟩,⟨(R u36 Z1828 36),Z6468,(R u36 Z1828 36),(R u36 Z1828 36)⟩,⟨(R u49 Z2577 49),Z7345,(R u49 Z2577 49),(R u49 Z2577 49)⟩⟩,⟨⟨(R u1 Z408 1),Z3810,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R u29 Z1260 29),Z5634,(R u29 Z1260 29),(R u29 Z1260 29)⟩,⟨(R u36 Z2047 36),(R (R Z6716 u16 16) u80 80),(R u36 Z2047 36),(R u36 Z2047 36)⟩,⟨Z2818,(R (R Z7452 u16 16) u80 80),Z2818,Z2818⟩⟩,⟨⟨Z558,(R (R Z4772 u8 8) u72 72),Z558,Z558⟩,⟨Z1412,Z5996,Z1412,Z1412⟩,⟨Z2238,Z6827,Z2238,Z2238⟩,⟨(R u113 Z2933 113),Z7573,(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨Z776,Z4954,Z776,Z776⟩,⟨(R u29 Z1564 29),(R (R Z6306 u16 16) u80 80),(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u45 Z2394 45),Z7026,(R u45 Z2394 45),(R u45 Z2394 45)⟩,⟨(R u124 Z3103 124),Z7692,(R u124 Z3103 124),(R u124 Z3103 124)⟩⟩⟩,⟨⟨⟨Z141,Z3540,Z141,Z141⟩,⟨Z1147,(R (R Z5441 u62 62) u126 126),Z1147,Z1147⟩,⟨(R u109 Z1906 109),Z6518,(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨(R u113 Z2616 113),Z7383,(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨Z483,Z3848,Z483,Z483⟩,⟨Z1327,Z5697,Z1327,Z1327⟩,⟨Z2150,Z6762,Z2150,Z2150⟩,⟨Z2842,(R (R Z7470 u16 16) u80 80),Z2842,Z2842⟩⟩,⟨⟨Z581,(R (R Z4812 u8 8) u72 72),Z581,Z581⟩,⟨(R u124 Z1446 124),(R (R Z6042 u16 16) u80 80),(R u124 Z1446 124),(R u124 Z1446 124)⟩,⟨Z2269,Z6846,Z2269,Z2269⟩,⟨Z2992,Z7622,Z2992,Z2992⟩⟩,⟨⟨(R u20 Z941 20),Z5006,(R u20 Z941 20),(R u20 Z941 20)⟩,⟨Z1604,(R (R Z6342 u16 16) u80 80),Z1604,Z1604⟩,⟨Z2456,(R (R Z7189 u16 16) u80 80),Z2456,Z2456⟩,⟨Z3261,Z7722,Z3261,Z3261⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3323,Z7754,(R u65 Z24 65)⟩,⟨(R u20 Z1000 20),(R (R Z5125 u62 62) u126 126),(R u20 Z1000 20),(R u20 Z1000 20)⟩,⟨Z1730,Z6397,Z1730,Z1730⟩,⟨(R u49 (R (R Z2505 u17 17) u33 33) 49),Z7251,(R u49 (R (R Z2505 u17 17) u33 33) 49),(R u49 (R (R Z2505 u17 17) u33 33) 49)⟩⟩,⟨⟨Z267,Z3639,Z267,Z267⟩,⟨Z1195,Z5517,Z1195,Z1195⟩,⟨Z1972,Z6576,Z1972,Z1972⟩,⟨Z2746,(R (R Z7422 u16 16) u80 80),Z2746,Z2746⟩⟩,⟨⟨Z509,(R (R Z4733 u8 8) u72 72),Z509,Z509⟩,⟨Z1360,Z5838,Z1360,Z1360⟩,⟨Z2185,(R (R Z6789 u16 16) u80 80),Z2185,Z2185⟩,⟨Z2870,Z7502,Z2870,Z2870⟩⟩,⟨⟨(R Z617 u80 80),(R (R Z4843 u8 8) u72 72),(R Z617 u80 80),(R Z617 u80 80)⟩,⟨(R u93 Z1491 93),Z6190,(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u109 Z2318 109),Z6871,(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨Z3038,Z7653,Z3038,Z3038⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3415,Z7795,(R u65 Z64 65)⟩,⟨(R u93 Z1083 93),Z5223,(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨(R u103 Z1809 103),Z6436,(R u103 Z1809 103),(R u103 Z1809 103)⟩,⟨(R u113 Z2549 113),(R (R Z7300 u16 16) u80 80),(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨Z314,Z3735,Z314,Z314⟩,⟨(R u20 Z1219 20),Z5587,(R u20 Z1219 20),(R u20 Z1219 20)⟩,⟨(R u103 Z2021 103),Z6648,(R u103 Z2021 103),(R u103 Z2021 103)⟩,⟨Z2783,(R (R Z7439 u16 16) u80 80),Z2783,Z2783⟩⟩,⟨⟨Z543,(R (R Z4755 u8 8) u72 72),Z543,Z543⟩,⟨Z1395,(R (R Z5972 u16 16) u80 80),Z1395,Z1395⟩,⟨Z2220,Z6812,Z2220,Z2220⟩,⟨Z2886,Z7538,Z2886,Z2886⟩⟩,⟨⟨(R Z720 u80 80),(R (R Z4888 u8 8) u72 72),(R Z720 u80 80),(R Z720 u80 80)⟩,⟨(R u93 Z1527 93),Z6270,(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u45 Z2338 45),(R (R Z6938 u16 16) u80 80),(R u45 Z2338 45),(R u45 Z2338 45)⟩,⟨(R u124 Z3091 124),Z7673,(R u124 Z3091 124),(R u124 Z3091 124)⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3465,Z7836,(R u1 Z104 1)⟩,⟨Z1132,(R (R Z5301 u62 62) u126 126),Z1132,Z1132⟩,⟨(R u36 Z1832 36),Z6478,(R u36 Z1832 36),(R u36 Z1832 36)⟩,⟨(R u49 Z2588 49),Z7355,(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨(R u65 Z446 65),Z3816,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u93 Z1286 93),(R (R Z5645 u62 62) u126 126),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z2070,Z6731,Z2070,Z2070⟩,⟨Z2822,(R (R Z7456 u16 16) u80 80),Z2822,Z2822⟩⟩,⟨⟨Z562,(R (R Z4778 u8 8) u72 72),Z562,Z562⟩,⟨Z1416,Z6004,Z1416,Z1416⟩,⟨Z2242,Z6831,Z2242,Z2242⟩,⟨Z2946,Z7582,Z2946,Z2946⟩⟩,⟨⟨Z900,(R (R Z4964 u62 62) u126 126),Z900,Z900⟩,⟨(R u29 Z1568 29),(R (R Z6314 u16 16) u80 80),(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R u109 (R u103 Z2410 103) 109),Z7106,(R u109 (R u103 Z2410 103) 109),(R u109 (R u103 Z2410 103) 109)⟩,⟨(R u109 (R u93 Z3150 93) 109),Z7697,(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩⟩,⟨⟨⟨(R (R (R Z190 u72 72) u84 84) u100 100),Z3575,(R (R (R Z190 u72 72) u84 84) u100 100),(R (R (R Z190 u72 72) u84 84) u100 100)⟩,⟨Z1158,(R (R Z5452 u62 62) u126 126),Z1158,Z1158⟩,⟨Z1936,Z6536,Z1936,Z1936⟩,⟨(R u36 (R u20 Z2638 20) 36),(R (R Z7400 u16 16) u80 80),(R u36 (R u20 Z2638 20) 36),(R u36 (R u20 Z2638 20) 36)⟩⟩,⟨⟨Z491,Z3854,Z491,Z491⟩,⟨Z1336,(R (R Z5723 u62 62) u126 126),Z1336,Z1336⟩,⟨Z2157,Z6769,Z2157,Z2157⟩,⟨Z2847,(R (R Z7474 u16 16) u80 80),Z2847,Z2847⟩⟩,⟨⟨(R Z590 u16 16),(R (R Z4817 u8 8) u72 72),(R Z590 u16 16),(R Z590 u16 16)⟩,⟨(R u124 Z1455 124),Z6056,(R u124 Z1455 124),(R u124 Z1455 124)⟩,⟨Z2275,Z6850,Z2275,Z2275⟩,⟨Z3016,Z7635,Z3016,Z3016⟩⟩,⟨⟨Z981,(R (R Z5027 u62 62) u126 126),Z981,Z981⟩,⟨Z1628,(R (R Z6348 u16 16) u80 80),Z1628,Z1628⟩,⟨(R Z2460 u16 16),(R (R Z7194 u16 16) u80 80),(R Z2460 u16 16),(R Z2460 u16 16)⟩,⟨Z3273,Z7733,Z3273,Z3273⟩⟩⟩⟩,⟨⟨⟨⟨Z35,Z3328,Z7768,Z35⟩,⟨(R u20 Z1004 20),(R (R Z5163 u62 62) u126 126),(R u20 Z1004 20),(R u20 Z1004 20)⟩,⟨Z1757,Z6404,Z1757,Z1757⟩,⟨(R u113 Z2511 113),Z7265,(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨Z282,Z3651,Z282,Z282⟩,⟨Z1199,Z5528,Z1199,Z1199⟩,⟨Z1976,Z6602,Z1976,Z1976⟩,⟨(R Z2758 u62 62),(R (R Z7426 u16 16) u80 80),(R Z2758 u62 62),(R Z2758 u62 62)⟩⟩,⟨⟨Z517,(R (R Z4738 u8 8) u72 72),Z517,Z517⟩,⟨Z1370,Z5856,Z1370,Z1370⟩,⟨Z2189,Z6793,Z2189,Z2189⟩,⟨Z2874,Z7507,Z2874,Z2874⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),(R (R Z4850 u8 8) u72 72),(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u93 Z1495 93),Z6224,(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u109 Z2322 109),Z6877,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨(R u124 Z3079 124),Z7657,(R u124 Z3079 124),(R u124 Z3079 124)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3434,Z7799,(R u65 Z68 65)⟩,⟨Z1107,Z5247,Z1107,Z1107⟩,⟨(R u36 Z1820 36),Z6450,(R u36 Z1820 36),(R u36 Z1820 36)⟩,⟨(R u113 Z2553 113),(R (R Z7304 u16 16) u80 80),(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨(R u103 Z341 103),Z3760,(R u103 Z341 103),(R u103 Z341 103)⟩,⟨Z1242,(R (R Z5596 u62 62) u126 126),Z1242,Z1242⟩,⟨(R u103 Z2026 103),Z6658,(R u103 Z2026 103),(R u103 Z2026 103)⟩,⟨Z2787,(R (R Z7444 u16 16) u80 80),Z2787,Z2787⟩⟩,⟨⟨Z547,(R (R Z4761 u8 8) u72 72),Z547,Z547⟩,⟨Z1402,Z5980,Z1402,Z1402⟩,⟨Z2225,Z6819,Z2225,Z2225⟩,⟨Z2890,Z7552,Z2890,Z2890⟩⟩,⟨⟨(R Z746 u16 16),(R (R (R (R Z4899 u8 8) u62 62) u72 72) u126 126),(R Z746 u16 16),(R Z746 u16 16)⟩,⟨(R u93 Z1532 93),Z6292,(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u109 Z2360 109),Z6960,(R u109 Z2360 109),(R u109 Z2360 109)⟩,⟨(R u124 Z3095 124),Z7681,(R u124 Z3095 124),(R u124 Z3095 124)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3495,Z7845,(R u65 Z118 65)⟩,⟨Z1136,Z5426,Z1136,Z1136⟩,⟨(R u36 Z1836 36),Z6490,(R u36 Z1836 36),(R u36 Z1836 36)⟩,⟨(R u113 Z2602 113),Z7361,(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨Z465,Z3821,Z465,Z465⟩,⟨(R Z1304 u81 81),Z5656,(R Z1304 u81 81),(R Z1304 u81 81)⟩,⟨(R u109 Z2110 109),Z6748,(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨(R u103 Z2829 103),(R (R Z7461 u16 16) u80 80),(R u103 Z2829 103),(R u103 Z2829 103)⟩⟩,⟨⟨Z567,(R (R Z4799 u8 8) u72 72),Z567,Z567⟩,⟨(R u20 Z1424 20),Z6014,(R u20 Z1424 20),(R u20 Z1424 20)⟩,⟨(R u36 Z2247 36),Z6835,(R u36 Z2247 36),(R u36 Z2247 36)⟩,⟨(R Z2970 u60 60),Z7604,(R Z2970 u60 60),(R Z2970 u60 60)⟩⟩,⟨⟨Z928,Z4979,Z928,Z928⟩,⟨(R u93 Z1582 93),(R (R Z6319 u16 16) u80 80),(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u109 Z2420 109),Z7158,(R u109 Z2420 109),(R u109 Z2420 109)⟩,⟨Z3233,Z7704,Z3233,Z3233⟩⟩⟩,⟨⟨⟨(R u1 Z195 1),Z3595,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1172,Z5463,Z1172,Z1172⟩,⟨Z1951,Z6544,Z1951,Z1951⟩,⟨(R u124 Z2665 124),(R (R Z7404 u16 16) u80 80),(R u124 Z2665 124),(R u124 Z2665 124)⟩⟩,⟨⟨Z497,Z3861,Z497,Z497⟩,⟨Z1344,(R (R Z5736 u62 62) u126 126),Z1344,Z1344⟩,⟨Z2165,Z6774,Z2165,Z2165⟩,⟨Z2852,(R (R Z7481 u16 16) u80 80),Z2852,Z2852⟩⟩,⟨⟨Z595,(R (R (R (R Z4824 u8 8) u62 62) u72 72) u126 126),Z595,Z595⟩,⟨(R u29 Z1470 29),Z6070,(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R u124 Z2284 124),Z6856,(R u124 Z2284 124),(R u124 Z2284 124)⟩,⟨(R Z3022 u60 60),Z7639,(R Z3022 u60 60),(R Z3022 u60 60)⟩⟩,⟨⟨(R (R Z986 u81 81) u84 84),(R (R Z5045 u62 62) u126 126),(R (R Z986 u81 81) u84 84),(R (R Z986 u81 81) u84 84)⟩,⟨(R Z1632 u16 16),Z6358,(R Z1632 u16 16),(R Z1632 u16 16)⟩,⟨Z2472,(R (R Z7199 u16 16) u80 80),Z2472,Z2472⟩,⟨(R u124 Z3295 124),Z7739,(R u124 Z3295 124),(R u124 Z3295 124)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z3372,Z7775,(R u1 Z39 1)⟩,⟨(R u20 Z1008 20),Z5179,(R u20 Z1008 20),(R u20 Z1008 20)⟩,⟨(R (R Z1761 u97 97) u100 100),Z6412,(R (R Z1761 u97 97) u100 100),(R (R Z1761 u97 97) u100 100)⟩,⟨Z2522,Z7278,Z2522,Z2522⟩⟩,⟨⟨Z292,Z3710,Z292,Z292⟩,⟨Z1203,Z5537,Z1203,Z1203⟩,⟨(R u103 Z2008 103),Z6614,(R u103 Z2008 103),(R u103 Z2008 103)⟩,⟨Z2764,(R (R Z7431 u16 16) u80 80),Z2764,Z2764⟩⟩,⟨⟨Z524,(R (R Z4744 u8 8) u72 72),Z524,Z524⟩,⟨Z1380,(R (R Z5871 u62 62) u126 126),Z1380,Z1380⟩,⟨Z2209,Z6800,Z2209,Z2209⟩,⟨Z2878,Z7513,Z2878,Z2878⟩⟩,⟨⟨(R Z693 u16 16),(R (R Z4858 u8 8) u72 72),(R Z693 u16 16),(R Z693 u16 16)⟩,⟨(R u93 Z1499 93),Z6244,(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u109 Z2326 109),Z6901,(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨(R u124 Z3083 124),Z7661,(R u124 Z3083 124),(R u124 Z3083 124)⟩⟩⟩,⟨⟨⟨Z88,Z3454,Z7818,Z88⟩,⟨Z1116,Z5264,Z1116,Z1116⟩,⟨(R u36 Z1824 36),Z6458,(R u36 Z1824 36),(R u36 Z1824 36)⟩,⟨(R u113 Z2557 113),Z7331,(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨(R u103 Z345 103),Z3764,(R u103 Z345 103),(R u103 Z345 103)⟩,⟨(R (R Z1252 u72 72) u84 84),(R (R Z5606 u62 62) u126 126),(R (R Z1252 u72 72) u84 84),(R (R Z1252 u72 72) u84 84)⟩,⟨Z2030,Z6670,Z2030,Z2030⟩,⟨(R Z2810 u39 39),(R (R Z7448 u16 16) u80 80),(R Z2810 u39 39),(R Z2810 u39 39)⟩⟩,⟨⟨Z554,(R (R Z4767 u8 8) u72 72),Z554,Z554⟩,⟨Z1408,Z5988,Z1408,Z1408⟩,⟨Z2232,Z6823,Z2232,Z2232⟩,⟨(R u49 Z2895 49),Z7568,(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨(R Z771 u80 80),Z4909,(R Z771 u80 80),(R Z771 u80 80)⟩,⟨(R u29 Z1554 29),(R (R Z6300 u16 16) u80 80),(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨Z2382,Z6996,Z2382,Z2382⟩,⟨(R u124 Z3099 124),Z7688,(R u124 Z3099 124),(R u124 Z3099 124)⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3506,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1143,Z5431,Z1143,Z1143⟩,⟨(R u45 Z1880 45),Z6502,(R u45 Z1880 45),(R u45 Z1880 45)⟩,⟨(R u113 Z2612 113),Z7370,(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨Z475,Z3830,Z475,Z475⟩,⟨Z1316,(R (R Z5678 u62 62) u126 126),Z1316,Z1316⟩,⟨(R u109 Z2122 109),Z6756,(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨(R u103 Z2833 103),(R (R Z7466 u16 16) u80 80),(R u103 Z2833 103),(R u103 Z2833 103)⟩⟩,⟨⟨Z574,(R (R Z4806 u8 8) u72 72),Z574,Z574⟩,⟨Z1440,Z6022,Z1440,Z1440⟩,⟨Z2255,Z6841,Z2255,Z2255⟩,⟨Z2982,Z7613,Z2982,Z2982⟩⟩,⟨⟨(R (R Z932 u81 81) u84 84),Z4995,(R (R Z932 u81 81) u84 84),(R (R Z932 u81 81) u84 84)⟩,⟨(R u93 Z1592 93),(R (R Z6328 u16 16) u80 80),(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R u109 Z2424 109),Z7180,(R u109 Z2424 109),(R u109 Z2424 109)⟩,⟨Z3242,Z7711,Z3242,Z3242⟩⟩⟩,⟨⟨⟨(R u65 Z232 65),Z3615,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1181,(R (R Z5492 u62 62) u126 126),Z1181,Z1181⟩,⟨Z1961,Z6554,Z1961,Z1961⟩,⟨(R u49 Z2693 49),(R (R Z7411 u16 16) u80 80),(R u49 Z2693 49),(R u49 Z2693 49)⟩⟩,⟨⟨Z501,Z3880,Z501,Z501⟩,⟨Z1350,(R (R Z5745 u62 62) u126 126),Z1350,Z1350⟩,⟨Z2175,(R (R Z6781 u16 16) u80 80),Z2175,Z2175⟩,⟨Z2856,(R (R Z7488 u16 16) u80 80),Z2856,Z2856⟩⟩,⟨⟨Z605,(R (R Z4829 u8 8) u72 72),Z605,Z605⟩,⟨(R u29 Z1483 29),Z6084,(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨(R u45 Z2298 45),Z6861,(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨(R u124 Z3028 124),Z7645,(R u124 Z3028 124),(R u124 Z3028 124)⟩⟩,⟨⟨(R u20 Z992 20),Z5061,(R u20 Z992 20),(R u20 Z992 20)⟩,⟨Z1654,Z6374,Z1654,Z1654⟩,⟨(R Z2483 u80 80),Z7230,(R Z2483 u80 80),(R Z2483 u80 80)⟩,⟨Z3300,Z7743,Z3300,Z3300⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),(R Z3314 u126 126),Z7750,(R u65 Z19 65)⟩,⟨(R u20 Z997 20),(R (R Z5113 u62 62) u126 126),(R u20 Z997 20),(R u20 Z997 20)⟩,⟨Z1712,Z6386,Z1712,Z1712⟩,⟨(R u49 Z2491 49),Z7248,(R u49 Z2491 49),(R u49 Z2491 49)⟩⟩,⟨⟨Z256,Z3620,Z256,Z256⟩,⟨Z1190,(R (R Z5504 u62 62) u126 126),Z1190,Z1190⟩,⟨Z1968,Z6566,Z1968,Z1968⟩,⟨Z2731,(R (R Z7416 u16 16) u80 80),Z2731,Z2731⟩⟩,⟨⟨Z506,Z3885,Z506,Z506⟩,⟨Z1357,(R (R Z5809 u62 62) u126 126),Z1357,Z1357⟩,⟨Z2182,(R (R Z6786 u16 16) u80 80),Z2182,Z2182⟩,⟨Z2867,Z7496,Z2867,Z2867⟩⟩,⟨⟨(R Z614 u80 80),(R (R Z4838 u8 8) u72 72),(R Z614 u80 80),(R Z614 u80 80)⟩,⟨(R u93 Z1488 93),Z6180,(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u109 Z2315 109),Z6868,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨(R u124 Z3033 124),Z7650,(R u124 Z3033 124),(R u124 Z3033 124)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3388,Z7786,(R u1 Z45 1)⟩,⟨(R u93 Z1076 93),Z5211,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨(R u36 Z1774 36),Z6426,(R u36 Z1774 36),(R u36 Z1774 36)⟩,⟨(R u49 Z2530 49),(R (R Z7297 u16 16) u80 80),(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨(R Z297 u72 72),Z3726,(R Z297 u72 72),(R Z297 u72 72)⟩,⟨(R u20 Z1212 20),(R (R Z5579 u62 62) u126 126),(R u20 Z1212 20),(R u20 Z1212 20)⟩,⟨(R u103 Z2015 103),Z6632,(R u103 Z2015 103),(R u103 Z2015 103)⟩,⟨Z2779,(R (R Z7436 u16 16) u80 80),Z2779,Z2779⟩⟩,⟨⟨Z539,(R (R Z4751 u8 8) u72 72),Z539,Z539⟩,⟨Z1385,Z5966,Z1385,Z1385⟩,⟨Z2217,Z6808,Z2217,Z2217⟩,⟨Z2883,Z7524,Z2883,Z2883⟩⟩,⟨⟨Z715,(R (R Z4883 u8 8) u72 72),Z715,Z715⟩,⟨(R u29 Z1505 29),Z6262,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u45 Z2333 45),Z6925,(R u45 Z2333 45),(R u45 Z2333 45)⟩,⟨(R u124 Z3088 124),Z7668,(R u124 Z3088 124),(R u124 Z3088 124)⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3462,Z7832,(R u1 Z101 1)⟩,⟨Z1125,(R (R Z5283 u62 62) u126 126),Z1125,Z1125⟩,⟨(R u36 Z1829 36),Z6470,(R u36 Z1829 36),(R u36 Z1829 36)⟩,⟨(R u49 Z2579 49),Z7348,(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨(R u65 Z434 65),Z3811,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u29 Z1261 29),(R (R Z5636 u62 62) u126 126),(R u29 Z1261 29),(R u29 Z1261 29)⟩,⟨(R u103 Z2058 103),Z6721,(R u103 Z2058 103),(R u103 Z2058 103)⟩,⟨(R u103 Z2819 103),(R (R Z7453 u16 16) u80 80),(R u103 Z2819 103),(R u103 Z2819 103)⟩⟩,⟨⟨Z559,(R (R Z4773 u8 8) u72 72),Z559,Z559⟩,⟨Z1413,Z5998,Z1413,Z1413⟩,⟨Z2239,Z6828,Z2239,Z2239⟩,⟨(R u113 Z2934 113),Z7577,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨Z883,Z4955,Z883,Z883⟩,⟨(R u29 Z1565 29),(R (R Z6308 u16 16) u80 80),(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u45 Z2395 45),(R (R Z7070 u16 16) u80 80),(R u45 Z2395 45),(R u45 Z2395 45)⟩,⟨(R u124 Z3104 124),Z7693,(R u124 Z3104 124),(R u124 Z3104 124)⟩⟩⟩,⟨⟨⟨(R u36 (R u20 Z161 20) 36),Z3559,(R u36 (R u20 Z161 20) 36),(R u36 (R u20 Z161 20) 36)⟩,⟨Z1148,Z5442,Z1148,Z1148⟩,⟨(R u109 (R u103 Z1911 103) 109),Z6524,(R u109 (R u103 Z1911 103) 109),(R u109 (R u103 Z1911 103) 109)⟩,⟨(R u113 Z2617 113),Z7387,(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨Z486,Z3850,Z486,Z486⟩,⟨Z1328,(R (R Z5700 u62 62) u126 126),Z1328,Z1328⟩,⟨Z2151,Z6763,Z2151,Z2151⟩,⟨Z2843,(R (R Z7471 u16 16) u80 80),Z2843,Z2843⟩⟩,⟨⟨Z585,(R (R Z4813 u8 8) u72 72),Z585,Z585⟩,⟨(R u124 Z1449 124),Z6046,(R u124 Z1449 124),(R u124 Z1449 124)⟩,⟨(R u124 Z2271 124),Z6847,(R u124 Z2271 124),(R u124 Z2271 124)⟩,⟨(R Z2997 u126 126),Z7629,(R Z2997 u126 126),(R Z2997 u126 126)⟩⟩,⟨⟨(R Z962 u17 17),Z5008,(R Z962 u17 17),(R Z962 u17 17)⟩,⟨Z1606,(R (R Z6344 u16 16) u80 80),Z1606,Z1606⟩,⟨(R Z2457 u16 16),(R (R Z7191 u16 16) u80 80),(R Z2457 u16 16),(R Z2457 u16 16)⟩,⟨Z3263,Z7726,Z3263,Z3263⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3325,Z7755,(R u65 Z25 65)⟩,⟨(R u20 Z1001 20),(R (R Z5136 u62 62) u126 126),(R u20 Z1001 20),(R u20 Z1001 20)⟩,⟨(R Z1737 u33 33),Z6398,(R Z1737 u33 33),(R Z1737 u33 33)⟩,⟨(R u113 Z2506 113),Z7257,(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨(R Z268 u8 8),Z3644,(R Z268 u8 8),(R Z268 u8 8)⟩,⟨Z1196,(R (R Z5519 u62 62) u126 126),Z1196,Z1196⟩,⟨Z1973,Z6578,Z1973,Z1973⟩,⟨Z2750,(R (R Z7423 u16 16) u80 80),Z2750,Z2750⟩⟩,⟨⟨Z510,(R (R Z4734 u8 8) u72 72),Z510,Z510⟩,⟨Z1363,(R (R Z5841 u62 62) u126 126),Z1363,Z1363⟩,⟨Z2186,(R (R Z6790 u16 16) u80 80),Z2186,Z2186⟩,⟨Z2871,Z7503,Z2871,Z2871⟩⟩,⟨⟨(R u45 (R u29 Z628 29) 45),(R (R Z4845 u8 8) u72 72),(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨(R u93 Z1492 93),Z6192,(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u109 Z2319 109),Z6872,(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z3043,Z7654,Z3043,Z3043⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3417,Z7796,(R u65 Z65 65)⟩,⟨(R Z1091 u81 81),Z5231,(R Z1091 u81 81),(R Z1091 u81 81)⟩,⟨(R u103 Z1810 103),Z6438,(R u103 Z1810 103),(R u103 Z1810 103)⟩,⟨(R u113 Z2550 113),(R (R Z7301 u16 16) u80 80),(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨Z317,Z3756,Z317,Z317⟩,⟨Z1229,Z5591,Z1229,Z1229⟩,⟨(R u103 Z2022 103),Z6650,(R u103 Z2022 103),(R u103 Z2022 103)⟩,⟨(R Z2784 u126 126),(R (R Z7440 u16 16) u80 80),(R Z2784 u126 126),(R Z2784 u126 126)⟩⟩,⟨⟨Z544,(R (R Z4756 u8 8) u72 72),Z544,Z544⟩,⟨Z1396,Z5974,Z1396,Z1396⟩,⟨Z2222,Z6813,Z2222,Z2222⟩,⟨Z2887,Z7546,Z2887,Z2887⟩⟩,⟨⟨(R Z721 u80 80),(R (R (R (R Z4892 u8 8) u62 62) u72 72) u126 126),(R Z721 u80 80),(R Z721 u80 80)⟩,⟨(R u93 Z1528 93),Z6272,(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u109 Z2356 109),(R (R Z6941 u16 16) u80 80),(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨(R u124 Z3092 124),Z7674,(R u124 Z3092 124),(R u124 Z3092 124)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3467,Z7839,(R u65 Z115 65)⟩,⟨Z1133,Z5302,Z1133,Z1133⟩,⟨(R u36 Z1833 36),Z6482,(R u36 Z1833 36),(R u36 Z1833 36)⟩,⟨(R u49 Z2589 49),Z7356,(R u49 Z2589 49),(R u49 Z2589 49)⟩⟩,⟨⟨(R u65 Z447 65),Z3817,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u93 Z1287 93),(R (R Z5648 u62 62) u126 126),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R (R Z2082 u72 72) u100 100),(R (R Z6733 u16 16) u80 80),(R (R Z2082 u72 72) u100 100),(R (R Z2082 u72 72) u100 100)⟩,⟨(R u103 Z2823 103),(R (R Z7457 u16 16) u80 80),(R u103 Z2823 103),(R u103 Z2823 103)⟩⟩,⟨⟨Z563,(R (R Z4780 u8 8) u72 72),Z563,Z563⟩,⟨(R u20 Z1418 20),Z6006,(R u20 Z1418 20),(R u20 Z1418 20)⟩,⟨Z2243,Z6832,Z2243,Z2243⟩,⟨(R (R Z2967 u60 60) u62 62),Z7587,(R (R Z2967 u60 60) u62 62),(R (R Z2967 u60 60) u62 62)⟩⟩,⟨⟨(R Z908 u17 17),Z4970,(R Z908 u17 17),(R Z908 u17 17)⟩,⟨(R u29 Z1569 29),(R (R Z6316 u16 16) u80 80),(R u29 Z1569 29),(R u29 Z1569 29)⟩,⟨(R u109 Z2411 109),Z7117,(R u109 Z2411 109),(R u109 Z2411 109)⟩,⟨(R u109 (R u93 Z3151 93) 109),Z7698,(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩⟩,⟨⟨⟨(R (R Z191 u84 84) u100 100),Z3578,(R (R Z191 u84 84) u100 100),(R (R Z191 u84 84) u100 100)⟩,⟨Z1167,Z5457,Z1167,Z1167⟩,⟨Z1937,Z6538,Z1937,Z1937⟩,⟨(R u36 (R u20 Z2644 20) 36),(R (R Z7401 u16 16) u80 80),(R u36 (R u20 Z2644 20) 36),(R u36 (R u20 Z2644 20) 36)⟩⟩,⟨⟨Z492,Z3855,Z492,Z492⟩,⟨Z1341,Z5724,Z1341,Z1341⟩,⟨Z2158,Z6770,Z2158,Z2158⟩,⟨Z2849,(R (R Z7475 u16 16) u80 80),Z2849,Z2849⟩⟩,⟨⟨(R Z591 u16 16),(R (R Z4819 u8 8) u72 72),(R Z591 u16 16),(R Z591 u16 16)⟩,⟨(R u124 Z1458 124),Z6058,(R u124 Z1458 124),(R u124 Z1458 124)⟩,⟨(R u124 Z2278 124),Z6851,(R u124 Z2278 124),(R u124 Z2278 124)⟩,⟨Z3018,Z7636,Z3018,Z3018⟩⟩,⟨⟨(R (R Z983 u81 81) u84 84),Z5038,(R (R Z983 u81 81) u84 84),(R (R Z983 u81 81) u84 84)⟩,⟨(R Z1629 u16 16),Z6350,(R Z1629 u16 16),(R Z1629 u16 16)⟩,⟨(R Z2461 u16 16),(R (R Z7195 u16 16) u80 80),(R Z2461 u16 16),(R Z2461 u16 16)⟩,⟨Z3274,Z7734,Z3274,Z3274⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z3333,Z7769,(R u1 Z36 1)⟩,⟨(R u20 Z1005 20),Z5164,(R u20 Z1005 20),(R u20 Z1005 20)⟩,⟨Z1758,Z6406,Z1758,Z1758⟩,⟨(R u113 Z2512 113),Z7266,(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨Z283,Z3656,Z283,Z283⟩,⟨Z1200,(R (R Z5530 u62 62) u126 126),Z1200,Z1200⟩,⟨(R u103 Z2004 103),Z6604,(R u103 Z2004 103),(R u103 Z2004 103)⟩,⟨(R Z2759 u62 62),(R (R Z7427 u16 16) u80 80),(R Z2759 u62 62),(R Z2759 u62 62)⟩⟩,⟨⟨Z518,(R (R Z4739 u8 8) u72 72),Z518,Z518⟩,⟨Z1374,(R (R Z5858 u62 62) u126 126),Z1374,Z1374⟩,⟨Z2197,Z6794,Z2197,Z2197⟩,⟨Z2875,Z7508,Z2875,Z2875⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),(R (R Z4852 u8 8) u72 72),(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u93 Z1496 93),Z6226,(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u109 Z2323 109),Z6880,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨(R u124 Z3080 124),Z7658,(R u124 Z3080 124),(R u124 Z3080 124)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3437,Z7802,(R u65 Z69 65)⟩,⟨Z1108,Z5249,Z1108,Z1108⟩,⟨(R u36 Z1821 36),Z6452,(R u36 Z1821 36),(R u36 Z1821 36)⟩,⟨(R u113 Z2554 113),(R (R Z7305 u16 16) u80 80),(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨(R u103 Z342 103),Z3761,(R u103 Z342 103),(R u103 Z342 103)⟩,⟨(R (R Z1248 u72 72) u84 84),Z5601,(R (R Z1248 u72 72) u84 84),(R (R Z1248 u72 72) u84 84)⟩,⟨(R u103 Z2027 103),Z6660,(R u103 Z2027 103),(R u103 Z2027 103)⟩,⟨Z2796,(R (R Z7445 u16 16) u80 80),Z2796,Z2796⟩⟩,⟨⟨Z548,(R (R Z4762 u8 8) u72 72),Z548,Z548⟩,⟨Z1403,Z5982,Z1403,Z1403⟩,⟨Z2229,Z6820,Z2229,Z2229⟩,⟨Z2891,Z7556,Z2891,Z2891⟩⟩,⟨⟨(R Z747 u16 16),(R (R Z4900 u8 8) u72 72),(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R u93 Z1534 93),(R (R Z6294 u16 16) u80 80),(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R u109 Z2362 109),Z6972,(R u109 Z2362 109),(R u109 Z2362 109)⟩,⟨(R u124 Z3096 124),Z7684,(R u124 Z3096 124),(R u124 Z3096 124)⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3496,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1137,Z5427,Z1137,Z1137⟩,⟨(R u36 Z1837 36),Z6494,(R u36 Z1837 36),(R u36 Z1837 36)⟩,⟨(R u113 Z2603 113),Z7362,(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨Z466,Z3823,Z466,Z466⟩,⟨Z1307,Z5658,Z1307,Z1307⟩,⟨(R u109 Z2115 109),(R (R Z6749 u16 16) u80 80),(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨(R u103 Z2830 103),(R (R Z7462 u16 16) u80 80),(R u103 Z2830 103),(R u103 Z2830 103)⟩⟩,⟨⟨Z568,(R (R Z4800 u8 8) u72 72),Z568,Z568⟩,⟨Z1425,Z6016,Z1425,Z1425⟩,⟨Z2249,Z6838,Z2249,Z2249⟩,⟨(R (R Z2972 u60 60) u62 62),Z7606,(R (R Z2972 u60 60) u62 62),(R (R Z2972 u60 60) u62 62)⟩⟩,⟨⟨Z929,Z4980,Z929,Z929⟩,⟨(R u93 Z1583 93),(R (R Z6322 u16 16) u80 80),(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨(R u109 Z2421 109),Z7169,(R u109 Z2421 109),(R u109 Z2421 109)⟩,⟨Z3234,Z7705,Z3234,Z3234⟩⟩⟩,⟨⟨⟨(R u1 Z207 1),Z3596,(R u1 Z207 1),(R u1 Z207 1)⟩,⟨Z1177,Z5474,Z1177,Z1177⟩,⟨Z1954,Z6546,Z1954,Z1954⟩,⟨(R (R Z2677 u84 84) u100 100),(R (R Z7405 u16 16) u80 80),(R (R Z2677 u84 84) u100 100),(R (R Z2677 u84 84) u100 100)⟩⟩,⟨⟨Z498,Z3866,Z498,Z498⟩,⟨Z1345,Z5737,Z1345,Z1345⟩,⟨Z2166,Z6778,Z2166,Z2166⟩,⟨Z2853,(R (R Z7482 u16 16) u80 80),Z2853,Z2853⟩⟩,⟨⟨Z599,(R (R Z4825 u8 8) u72 72),Z599,Z599⟩,⟨(R u29 Z1473 29),Z6074,(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u124 Z2287 124),Z6857,(R u124 Z2287 124),(R u124 Z2287 124)⟩,⟨(R Z3023 u60 60),Z7642,(R Z3023 u60 60),(R Z3023 u60 60)⟩⟩,⟨⟨(R Z988 u81 81),Z5047,(R Z988 u81 81),(R Z988 u81 81)⟩,⟨Z1641,Z6360,Z1641,Z1641⟩,⟨Z2475,(R (R Z7200 u16 16) u80 80),Z2475,Z2475⟩,⟨(R u124 Z3296 124),Z7740,(R u124 Z3296 124),(R u124 Z3296 124)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z40 1),Z3373,Z7776,(R u1 Z40 1)⟩,⟨(R u20 Z1009 20),(R (R Z5181 u62 62) u126 126),(R u20 Z1009 20),(R u20 Z1009 20)⟩,⟨(R (R Z1762 u97 97) u100 100),Z6416,(R (R Z1762 u97 97) u100 100),(R (R Z1762 u97 97) u100 100)⟩,⟨(R u49 Z2523 49),Z7282,(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨Z293,Z3715,Z293,Z293⟩,⟨Z1205,(R (R Z5540 u62 62) u126 126),Z1205,Z1205⟩,⟨(R u103 Z2009 103),Z6622,(R u103 Z2009 103),(R u103 Z2009 103)⟩,⟨Z2770,(R (R Z7432 u16 16) u80 80),Z2770,Z2770⟩⟩,⟨⟨Z525,(R (R Z4745 u8 8) u72 72),Z525,Z525⟩,⟨Z1381,Z5954,Z1381,Z1381⟩,⟨Z2210,Z6801,Z2210,Z2210⟩,⟨Z2879,Z7515,Z2879,Z2879⟩⟩,⟨⟨(R Z694 u16 16),(R (R Z4869 u8 8) u72 72),(R Z694 u16 16),(R Z694 u16 16)⟩,⟨Z1500,Z6246,Z1500,Z1500⟩,⟨(R u109 Z2328 109),(R (R Z6902 u16 16) u80 80),(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨(R u124 Z3084 124),Z7662,(R u124 Z3084 124),(R u124 Z3084 124)⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3455,Z7819,(R u1 Z89 1)⟩,⟨Z1117,(R (R Z5266 u62 62) u126 126),Z1117,Z1117⟩,⟨(R u36 Z1825 36),Z6460,(R u36 Z1825 36),(R u36 Z1825 36)⟩,⟨(R u113 Z2558 113),Z7333,(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨(R u103 Z346 103),Z3765,(R u103 Z346 103),(R u103 Z346 103)⟩,⟨(R (R Z1253 u72 72) u84 84),Z5607,(R (R Z1253 u72 72) u84 84),(R (R Z1253 u72 72) u84 84)⟩,⟨(R u36 Z2041 36),Z6680,(R u36 Z2041 36),(R u36 Z2041 36)⟩,⟨Z2815,(R (R Z7449 u16 16) u80 80),Z2815,Z2815⟩⟩,⟨⟨Z555,(R (R Z4769 u8 8) u72 72),Z555,Z555⟩,⟨Z1409,Z5990,Z1409,Z1409⟩,⟨Z2235,Z6824,Z2235,Z2235⟩,⟨(R u113 Z2921 113),Z7570,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R Z772 u80 80),(R (R Z4919 u62 62) u126 126),(R Z772 u80 80),(R Z772 u80 80)⟩,⟨(R u29 Z1555 29),(R (R Z6302 u16 16) u80 80),(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u45 Z2383 45),Z7008,(R u45 Z2383 45),(R u45 Z2383 45)⟩,⟨(R u124 Z3100 124),Z7689,(R u124 Z3100 124),(R u124 Z3100 124)⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3528,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1144,Z5434,Z1144,Z1144⟩,⟨(R (R Z1894 u33 33) u39 39),Z6508,(R (R Z1894 u33 33) u39 39),(R (R Z1894 u33 33) u39 39)⟩,⟨(R u113 Z2613 113),Z7371,(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨Z476,Z3842,Z476,Z476⟩,⟨Z1321,(R (R Z5691 u62 62) u126 126),Z1321,Z1321⟩,⟨(R u109 Z2128 109),Z6758,(R u109 Z2128 109),(R u109 Z2128 109)⟩,⟨Z2835,(R (R Z7467 u16 16) u80 80),Z2835,Z2835⟩⟩,⟨⟨Z575,(R (R Z4807 u8 8) u72 72),Z575,Z575⟩,⟨Z1442,Z6026,Z1442,Z1442⟩,⟨(R u36 Z2257 36),Z6842,(R u36 Z2257 36),(R u36 Z2257 36)⟩,⟨(R u124 Z2986 124),Z7615,(R u124 Z2986 124),(R u124 Z2986 124)⟩⟩,⟨⟨(R (R Z933 u81 81) u84 84),Z4996,(R (R Z933 u81 81) u84 84),(R (R Z933 u81 81) u84 84)⟩,⟨(R u93 Z1593 93),(R (R Z6330 u16 16) u80 80),(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨Z2435,Z7183,Z2435,Z2435⟩,⟨Z3258,Z7712,Z3258,Z3258⟩⟩⟩,⟨⟨⟨(R u65 Z233 65),Z3616,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1182,Z5493,Z1182,Z1182⟩,⟨Z1962,Z6556,Z1962,Z1962⟩,⟨(R u113 Z2708 113),(R (R Z7412 u16 16) u80 80),(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨Z502,Z3881,Z502,Z502⟩,⟨Z1353,(R (R Z5748 u62 62) u126 126),Z1353,Z1353⟩,⟨Z2176,(R (R Z6782 u16 16) u80 80),Z2176,Z2176⟩,⟨Z2858,Z7489,Z2858,Z2858⟩⟩,⟨⟨Z606,(R (R Z4831 u8 8) u72 72),Z606,Z606⟩,⟨(R u93 Z1484 93),Z6090,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u45 Z2301 45),Z6862,(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨(R u124 Z3029 124),Z7646,(R u124 Z3029 124),(R u124 Z3029 124)⟩⟩,⟨⟨(R u20 Z993 20),(R (R Z5071 u62 62) u126 126),(R u20 Z993 20),(R u20 Z993 20)⟩,⟨(R Z1655 u80 80),Z6376,(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨(R Z2484 u80 80),Z7238,(R Z2484 u80 80),(R Z2484 u80 80)⟩,⟨(R u124 Z3307 124),Z7746,(R u124 Z3307 124),(R u124 Z3307 124)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z20 65),Z3318,Z7752,(R u65 Z20 65)⟩,⟨(R u20 Z998 20),Z5114,(R u20 Z998 20),(R u20 Z998 20)⟩,⟨(R u36 Z1723 36),Z6392,(R u36 Z1723 36),(R u36 Z1723 36)⟩,⟨(R u49 Z2492 49),Z7249,(R u49 Z2492 49),(R u49 Z2492 49)⟩⟩,⟨⟨Z264,Z3635,Z264,Z264⟩,⟨Z1191,(R (R Z5508 u62 62) u126 126),Z1191,Z1191⟩,⟨Z1969,Z6572,Z1969,Z1969⟩,⟨Z2734,(R (R Z7417 u16 16) u80 80),Z2734,Z2734⟩⟩,⟨⟨Z507,Z3886,Z507,Z507⟩,⟨Z1358,(R (R Z5812 u62 62) u126 126),Z1358,Z1358⟩,⟨Z2183,(R (R Z6787 u16 16) u80 80),Z2183,Z2183⟩,⟨Z2868,Z7500,Z2868,Z2868⟩⟩,⟨⟨Z615,(R (R Z4840 u8 8) u72 72),Z615,Z615⟩,⟨(R u93 Z1489 93),Z6182,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u109 Z2316 109),Z6869,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨(R u124 Z3034 124),Z7651,(R u124 Z3034 124),(R u124 Z3034 124)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3390,Z7790,(R u65 Z62 65)⟩,⟨(R u93 Z1077 93),Z5218,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨(R (R Z1791 u33 33) u39 39),Z6428,(R (R Z1791 u33 33) u39 39),(R (R Z1791 u33 33) u39 39)⟩,⟨(R u49 Z2531 49),(R (R Z7298 u16 16) u80 80),(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨(R Z299 u72 72),Z3729,(R Z299 u72 72),(R Z299 u72 72)⟩,⟨(R u20 Z1214 20),(R (R Z5582 u62 62) u126 126),(R u20 Z1214 20),(R u20 Z1214 20)⟩,⟨(R u103 Z2016 103),Z6636,(R u103 Z2016 103),(R u103 Z2016 103)⟩,⟨(R Z2781 u126 126),(R (R Z7437 u16 16) u80 80),(R Z2781 u126 126),(R Z2781 u126 126)⟩⟩,⟨⟨Z541,(R (R Z4753 u8 8) u72 72),Z541,Z541⟩,⟨Z1389,Z5968,Z1389,Z1389⟩,⟨Z2218,Z6810,Z2218,Z2218⟩,⟨Z2884,Z7530,Z2884,Z2884⟩⟩,⟨⟨(R Z718 u80 80),(R (R Z4885 u8 8) u72 72),(R Z718 u80 80),(R Z718 u80 80)⟩,⟨(R u29 Z1506 29),Z6264,(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u45 Z2334 45),(R (R Z6935 u16 16) u80 80),(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨(R u124 Z3089 124),Z7670,(R u124 Z3089 124),(R u124 Z3089 124)⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3463,Z7833,(R u1 Z102 1)⟩,⟨Z1127,(R (R Z5296 u62 62) u126 126),Z1127,Z1127⟩,⟨(R u36 Z1830 36),Z6472,(R u36 Z1830 36),(R u36 Z1830 36)⟩,⟨(R u49 Z2586 49),Z7353,(R u49 Z2586 49),(R u49 Z2586 49)⟩⟩,⟨⟨(R u65 Z440 65),Z3813,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R Z1278 u17 17),Z5639,(R Z1278 u17 17),(R Z1278 u17 17)⟩,⟨(R u103 Z2059 103),Z6724,(R u103 Z2059 103),(R u103 Z2059 103)⟩,⟨Z2820,(R (R Z7454 u16 16) u80 80),Z2820,Z2820⟩⟩,⟨⟨Z560,(R (R Z4775 u8 8) u72 72),Z560,Z560⟩,⟨Z1414,Z6000,Z1414,Z1414⟩,⟨Z2240,Z6829,Z2240,Z2240⟩,⟨(R u113 Z2939 113),Z7578,(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩,⟨⟨(R u20 Z894 20),Z4960,(R u20 Z894 20),(R u20 Z894 20)⟩,⟨(R u29 Z1566 29),(R (R Z6310 u16 16) u80 80),(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R u45 Z2398 45),(R (R Z7071 u16 16) u80 80),(R u45 Z2398 45),(R u45 Z2398 45)⟩,⟨(R u45 (R u29 Z3121 29) 45),Z7694,(R u45 (R u29 Z3121 29) 45),(R u45 (R u29 Z3121 29) 45)⟩⟩⟩,⟨⟨⟨(R (R Z188 u72 72) u84 84),Z3566,(R (R Z188 u72 72) u84 84),(R (R Z188 u72 72) u84 84)⟩,⟨Z1154,Z5443,Z1154,Z1154⟩,⟨(R u109 (R u103 Z1912 103) 109),Z6528,(R u109 (R u103 Z1912 103) 109),(R u109 (R u103 Z1912 103) 109)⟩,⟨Z2626,(R (R Z7398 u16 16) u80 80),Z2626,Z2626⟩⟩,⟨⟨Z488,Z3852,Z488,Z488⟩,⟨Z1330,(R (R Z5703 u62 62) u126 126),Z1330,Z1330⟩,⟨Z2152,(R (R Z6764 u16 16) u80 80),Z2152,Z2152⟩,⟨Z2844,(R (R Z7472 u16 16) u80 80),Z2844,Z2844⟩⟩,⟨⟨(R Z586 u16 16),(R (R Z4814 u8 8) u72 72),(R Z586 u16 16),(R Z586 u16 16)⟩,⟨Z1451,Z6048,Z1451,Z1451⟩,⟨Z2272,Z6848,Z2272,Z2272⟩,⟨Z2999,Z7633,Z2999,Z2999⟩⟩,⟨⟨Z979,(R (R Z5010 u62 62) u126 126),Z979,Z979⟩,⟨Z1624,(R (R Z6346 u16 16) u80 80),Z1624,Z1624⟩,⟨(R Z2458 u16 16),(R (R Z7192 u16 16) u80 80),(R Z2458 u16 16),(R Z2458 u16 16)⟩,⟨Z3264,Z7729,Z3264,Z3264⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3326,Z7758,(R u65 Z28 65)⟩,⟨(R u20 Z1002 20),(R (R Z5146 u62 62) u126 126),(R u20 Z1002 20),(R u20 Z1002 20)⟩,⟨Z1755,Z6400,Z1755,Z1755⟩,⟨(R u113 Z2507 113),Z7258,(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨(R Z270 u8 8),Z3647,(R Z270 u8 8),(R Z270 u8 8)⟩,⟨Z1197,Z5521,Z1197,Z1197⟩,⟨Z1974,Z6580,Z1974,Z1974⟩,⟨Z2753,(R (R Z7424 u16 16) u80 80),Z2753,Z2753⟩⟩,⟨⟨Z511,(R (R Z4736 u8 8) u72 72),Z511,Z511⟩,⟨Z1368,(R (R Z5848 u62 62) u126 126),Z1368,Z1368⟩,⟨Z2187,(R (R Z6791 u16 16) u80 80),Z2187,Z2187⟩,⟨Z2872,Z7505,Z2872,Z2872⟩⟩,⟨⟨(R u45 (R u29 Z634 29) 45),(R (R (R (R Z4847 u8 8) u62 62) u72 72) u126 126),(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨(R u93 Z1493 93),Z6202,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u109 Z2320 109),Z6873,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z3044,Z7655,Z3044,Z3044⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3427,Z7797,(R u65 Z66 65)⟩,⟨Z1095,(R (R Z5233 u62 62) u126 126),Z1095,Z1095⟩,⟨(R (R Z1815 u97 97) u100 100),Z6440,(R (R Z1815 u97 97) u100 100),(R (R Z1815 u97 97) u100 100)⟩,⟨(R u113 Z2551 113),(R (R Z7302 u16 16) u80 80),(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨(R (R Z323 u8 8) u39 39),Z3758,(R (R Z323 u8 8) u39 39),(R (R Z323 u8 8) u39 39)⟩,⟨Z1231,Z5592,Z1231,Z1231⟩,⟨(R u103 Z2024 103),Z6652,(R u103 Z2024 103),(R u103 Z2024 103)⟩,⟨(R Z2785 u126 126),(R (R Z7442 u16 16) u80 80),(R Z2785 u126 126),(R Z2785 u126 126)⟩⟩,⟨⟨Z545,(R (R Z4757 u8 8) u72 72),Z545,Z545⟩,⟨Z1400,Z5976,Z1400,Z1400⟩,⟨Z2223,Z6817,Z2223,Z2223⟩,⟨Z2888,Z7547,Z2888,Z2888⟩⟩,⟨⟨Z722,(R (R Z4893 u8 8) u72 72),Z722,Z722⟩,⟨(R u93 Z1529 93),Z6276,(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨(R u109 Z2357 109),(R (R Z6944 u16 16) u80 80),(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨(R u124 Z3093 124),Z7677,(R u124 Z3093 124),(R u124 Z3093 124)⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3489,Z7841,(R u65 Z116 65)⟩,⟨Z1134,(R (R Z5308 u62 62) u126 126),Z1134,Z1134⟩,⟨(R u36 Z1834 36),Z6486,(R u36 Z1834 36),(R u36 Z1834 36)⟩,⟨(R u49 Z2590 49),Z7357,(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨Z455,Z3818,Z455,Z455⟩,⟨(R u93 Z1292 93),(R (R Z5652 u62 62) u126 126),(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨Z2083,Z6736,Z2083,Z2083⟩,⟨(R u103 Z2827 103),(R (R Z7459 u16 16) u80 80),(R u103 Z2827 103),(R u103 Z2827 103)⟩⟩,⟨⟨Z564,(R (R (R (R Z4782 u8 8) u62 62) u72 72) u126 126),Z564,Z564⟩,⟨Z1419,Z6008,Z1419,Z1419⟩,⟨(R u36 Z2244 36),Z6833,(R u36 Z2244 36),(R u36 Z2244 36)⟩,⟨(R (R Z2968 u60 60) u62 62),Z7593,(R (R Z2968 u60 60) u62 62),(R (R Z2968 u60 60) u62 62)⟩⟩,⟨⟨Z926,(R (R Z4977 u62 62) u126 126),Z926,Z926⟩,⟨(R u93 Z1580 93),(R (R Z6317 u16 16) u80 80),(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u109 Z2412 109),Z7122,(R u109 Z2412 109),(R u109 Z2412 109)⟩,⟨Z3211,Z7699,Z3211,Z3211⟩⟩⟩,⟨⟨⟨(R (R (R Z192 u72 72) u84 84) u100 100),Z3589,(R (R (R Z192 u72 72) u84 84) u100 100),(R (R (R Z192 u72 72) u84 84) u100 100)⟩,⟨Z1169,Z5458,Z1169,Z1169⟩,⟨Z1940,Z6540,Z1940,Z1940⟩,⟨(R u36 (R u20 Z2647 20) 36),(R (R Z7402 u16 16) u80 80),(R u36 (R u20 Z2647 20) 36),(R u36 (R u20 Z2647 20) 36)⟩⟩,⟨⟨Z495,Z3856,Z495,Z495⟩,⟨Z1342,Z5732,Z1342,Z1342⟩,⟨Z2159,Z6771,Z2159,Z2159⟩,⟨Z2850,(R (R Z7477 u16 16) u80 80),Z2850,Z2850⟩⟩,⟨⟨Z593,(R (R Z4820 u8 8) u72 72),Z593,Z593⟩,⟨(R Z1460 u84 84),Z6062,(R Z1460 u84 84),(R Z1460 u84 84)⟩,⟨(R u124 Z2280 124),Z6854,(R u124 Z2280 124),(R u124 Z2280 124)⟩,⟨(R Z3020 u60 60),Z7637,(R Z3020 u60 60),(R Z3020 u60 60)⟩⟩,⟨⟨(R (R Z984 u81 81) u84 84),(R (R Z5040 u62 62) u126 126),(R (R Z984 u81 81) u84 84),(R (R Z984 u81 81) u84 84)⟩,⟨(R Z1630 u16 16),Z6354,(R Z1630 u16 16),(R Z1630 u16 16)⟩,⟨Z2466,(R (R Z7196 u16 16) u80 80),Z2466,Z2466⟩,⟨Z3284,Z7735,Z3284,Z3284⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z3335,Z7770,(R u1 Z37 1)⟩,⟨(R u20 Z1006 20),(R (R Z5176 u62 62) u126 126),(R u20 Z1006 20),(R u20 Z1006 20)⟩,⟨(R (R Z1759 u97 97) u100 100),Z6408,(R (R Z1759 u97 97) u100 100),(R (R Z1759 u97 97) u100 100)⟩,⟨(R u113 Z2515 113),Z7272,(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨Z290,Z3670,Z290,Z290⟩,⟨Z1201,Z5531,Z1201,Z1201⟩,⟨(R u103 Z2006 103),Z6606,(R u103 Z2006 103),(R u103 Z2006 103)⟩,⟨(R Z2760 u62 62),(R (R Z7428 u16 16) u80 80),(R Z2760 u62 62),(R Z2760 u62 62)⟩⟩,⟨⟨Z519,(R (R Z4740 u8 8) u72 72),Z519,Z519⟩,⟨Z1375,(R (R Z5862 u62 62) u126 126),Z1375,Z1375⟩,⟨Z2198,Z6795,Z2198,Z2198⟩,⟨Z2876,Z7511,Z2876,Z2876⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),(R (R Z4855 u8 8) u72 72),(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u93 Z1497 93),(R (R Z6234 u16 16) u80 80),(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u109 Z2324 109),Z6882,(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨(R u124 Z3081 124),Z7659,(R u124 Z3081 124),(R u124 Z3081 124)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3451,Z7803,(R u65 Z70 65)⟩,⟨Z1111,(R (R Z5256 u62 62) u126 126),Z1111,Z1111⟩,⟨(R u36 Z1822 36),Z6454,(R u36 Z1822 36),(R u36 Z1822 36)⟩,⟨(R u113 Z2555 113),(R (R Z7306 u16 16) u80 80),(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨Z343,Z3762,Z343,Z343⟩,⟨(R (R Z1250 u72 72) u84 84),Z5602,(R (R Z1250 u72 72) u84 84),(R (R Z1250 u72 72) u84 84)⟩,⟨(R u103 Z2028 103),Z6664,(R u103 Z2028 103),(R u103 Z2028 103)⟩,⟨Z2802,(R (R Z7446 u16 16) u80 80),Z2802,Z2802⟩⟩,⟨⟨Z550,(R (R Z4764 u8 8) u72 72),Z550,Z550⟩,⟨Z1406,Z5984,Z1406,Z1406⟩,⟨Z2230,Z6821,Z2230,Z2230⟩,⟨Z2892,Z7565,Z2892,Z2892⟩⟩,⟨⟨(R Z748 u16 16),(R (R (R (R Z4903 u8 8) u62 62) u72 72) u126 126),(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R Z1552 u126 126),(R (R Z6296 u16 16) u80 80),(R Z1552 u126 126),(R Z1552 u126 126)⟩,⟨(R u109 Z2364 109),Z6979,(R u109 Z2364 109),(R u109 Z2364 109)⟩,⟨(R u124 Z3097 124),Z7686,(R u124 Z3097 124),(R u124 Z3097 124)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3500,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1140,(R (R Z5429 u62 62) u126 126),Z1140,Z1140⟩,⟨(R u36 Z1838 36),Z6496,(R u36 Z1838 36),(R u36 Z1838 36)⟩,⟨(R u113 Z2604 113),Z7364,(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨Z471,Z3826,Z471,Z471⟩,⟨Z1310,(R (R Z5661 u62 62) u126 126),Z1310,Z1310⟩,⟨(R u109 Z2116 109),Z6754,(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨Z2831,(R (R Z7463 u16 16) u80 80),Z2831,Z2831⟩⟩,⟨⟨Z569,(R (R Z4802 u8 8) u72 72),Z569,Z569⟩,⟨(R u20 Z1427 20),Z6018,(R u20 Z1427 20),(R u20 Z1427 20)⟩,⟨(R u36 Z2251 36),Z6839,(R u36 Z2251 36),(R u36 Z2251 36)⟩,⟨(R u124 Z2975 124),Z7611,(R u124 Z2975 124),(R u124 Z2975 124)⟩⟩,⟨⟨(R (R Z930 u81 81) u84 84),(R (R Z4989 u62 62) u126 126),(R (R Z930 u81 81) u84 84),(R (R Z930 u81 81) u84 84)⟩,⟨(R u93 Z1590 93),(R (R Z6324 u16 16) u80 80),(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u109 (R u103 Z2422 103) 109),(R (R Z7173 u16 16) u80 80),(R u109 (R u103 Z2422 103) 109),(R u109 (R u103 Z2422 103) 109)⟩,⟨Z3235,Z7706,Z3235,Z3235⟩⟩⟩,⟨⟨⟨(R u65 Z221 65),Z3613,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1179,Z5475,Z1179,Z1179⟩,⟨Z1956,Z6548,Z1956,Z1956⟩,⟨Z2681,(R (R Z7409 u16 16) u80 80),Z2681,Z2681⟩⟩,⟨⟨Z499,Z3868,Z499,Z499⟩,⟨Z1347,(R (R Z5741 u62 62) u126 126),Z1347,Z1347⟩,⟨Z2170,(R (R Z6779 u16 16) u80 80),Z2170,Z2170⟩,⟨Z2854,(R (R Z7484 u16 16) u80 80),Z2854,Z2854⟩⟩,⟨⟨Z600,(R (R Z4826 u8 8) u72 72),Z600,Z600⟩,⟨(R u29 Z1474 29),Z6078,(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R Z2290 u100 100),Z6858,(R Z2290 u100 100),(R Z2290 u100 100)⟩,⟨(R Z3024 u60 60),Z7643,(R Z3024 u60 60),(R Z3024 u60 60)⟩⟩,⟨⟨(R u20 Z990 20),(R (R Z5052 u62 62) u126 126),(R u20 Z990 20),(R u20 Z990 20)⟩,⟨Z1650,Z6362,Z1650,Z1650⟩,⟨Z2478,(R (R Z7201 u16 16) u80 80),Z2478,Z2478⟩,⟨(R u124 Z3297 124),Z7741,(R u124 Z3297 124),(R u124 Z3297 124)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z42 1),Z3378,Z7777,(R u1 Z42 1)⟩,⟨Z1042,Z5182,Z1042,Z1042⟩,⟨(R Z1763 u97 97),Z6418,(R Z1763 u97 97),(R Z1763 u97 97)⟩,⟨(R u49 Z2527 49),(R (R Z7293 u16 16) u80 80),(R u49 Z2527 49),(R u49 Z2527 49)⟩⟩,⟨⟨(R Z294 u72 72),Z3716,(R Z294 u72 72),(R Z294 u72 72)⟩,⟨(R u20 Z1206 20),(R (R Z5557 u62 62) u126 126),(R u20 Z1206 20),(R u20 Z1206 20)⟩,⟨(R u103 Z2010 103),Z6626,(R u103 Z2010 103),(R u103 Z2010 103)⟩,⟨Z2772,(R (R Z7433 u16 16) u80 80),Z2772,Z2772⟩⟩,⟨⟨Z528,(R (R Z4747 u8 8) u72 72),Z528,Z528⟩,⟨Z1382,Z5958,Z1382,Z1382⟩,⟨Z2211,Z6805,Z2211,Z2211⟩,⟨Z2880,Z7516,Z2880,Z2880⟩⟩,⟨⟨(R Z695 u16 16),(R (R Z4872 u8 8) u72 72),(R Z695 u16 16),(R Z695 u16 16)⟩,⟨(R u29 Z1501 29),Z6248,(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨Z2329,Z6910,Z2329,Z2329⟩,⟨(R u124 Z3085 124),Z7665,(R u124 Z3085 124),(R u124 Z3085 124)⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3456,Z7822,(R u1 Z90 1)⟩,⟨Z1119,Z5267,Z1119,Z1119⟩,⟨(R u36 Z1826 36),Z6462,(R u36 Z1826 36),(R u36 Z1826 36)⟩,⟨Z2574,Z7335,Z2574,Z2574⟩⟩,⟨⟨(R Z347 u72 72),Z3767,(R Z347 u72 72),(R Z347 u72 72)⟩,⟨Z1254,Z5618,Z1254,Z1254⟩,⟨(R u36 Z2042 36),Z6714,(R u36 Z2042 36),(R u36 Z2042 36)⟩,⟨(R u103 Z2816 103),(R (R Z7450 u16 16) u80 80),(R u103 Z2816 103),(R u103 Z2816 103)⟩⟩,⟨⟨Z556,(R (R Z4770 u8 8) u72 72),Z556,Z556⟩,⟨Z1410,Z5992,Z1410,Z1410⟩,⟨Z2236,Z6825,Z2236,Z2236⟩,⟨(R u113 Z2927 113),Z7571,(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨(R Z773 u80 80),Z4923,(R Z773 u80 80),(R Z773 u80 80)⟩,⟨(R u29 Z1556 29),(R (R Z6303 u16 16) u80 80),(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u45 Z2385 45),Z7021,(R u45 Z2385 45),(R u45 Z2385 45)⟩,⟨(R u124 Z3101 124),Z7690,(R u124 Z3101 124),(R u124 Z3101 124)⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3531,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1145,Z5436,Z1145,Z1145⟩,⟨(R u109 (R u103 Z1899 103) 109),Z6510,(R u109 (R u103 Z1899 103) 109),(R u109 (R u103 Z1899 103) 109)⟩,⟨(R u113 Z2614 113),Z7376,(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨Z477,Z3845,Z477,Z477⟩,⟨Z1322,Z5694,Z1322,Z1322⟩,⟨(R Z2133 u97 97),Z6759,(R Z2133 u97 97),(R Z2133 u97 97)⟩,⟨Z2840,(R (R Z7468 u16 16) u80 80),Z2840,Z2840⟩⟩,⟨⟨Z579,(R (R Z4809 u8 8) u72 72),Z579,Z579⟩,⟨(R u124 Z1443 124),Z6028,(R u124 Z1443 124),(R u124 Z1443 124)⟩,⟨(R u36 Z2260 36),Z6843,(R u36 Z2260 36),(R u36 Z2260 36)⟩,⟨(R u124 Z2987 124),Z7617,(R u124 Z2987 124),(R u124 Z2987 124)⟩⟩,⟨⟨(R Z934 u81 81),(R (R Z5000 u62 62) u126 126),(R Z934 u81 81),(R Z934 u81 81)⟩,⟨(R u93 Z1594 93),(R (R Z6334 u16 16) u80 80),(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨Z2443,Z7187,Z2443,Z2443⟩,⟨Z3259,Z7717,Z3259,Z3259⟩⟩⟩,⟨⟨⟨Z244,Z3617,Z244,Z244⟩,⟨Z1183,(R (R Z5497 u62 62) u126 126),Z1183,Z1183⟩,⟨Z1963,Z6560,Z1963,Z1963⟩,⟨(R u113 Z2713 113),(R (R Z7413 u16 16) u80 80),(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨Z503,Z3882,Z503,Z503⟩,⟨Z1354,(R (R Z5752 u62 62) u126 126),Z1354,Z1354⟩,⟨Z2177,(R (R Z6783 u16 16) u80 80),Z2177,Z2177⟩,⟨Z2859,Z7490,Z2859,Z2859⟩⟩,⟨⟨Z611,(R (R Z4834 u8 8) u72 72),Z611,Z611⟩,⟨(R u93 Z1485 93),Z6146,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u45 Z2312 45),Z6863,(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨(R u124 Z3030 124),Z7647,(R u124 Z3030 124),(R u124 Z3030 124)⟩⟩,⟨⟨(R u20 Z994 20),Z5093,(R u20 Z994 20),(R u20 Z994 20)⟩,⟨(R Z1656 u80 80),Z6378,(R Z1656 u80 80),(R Z1656 u80 80)⟩,⟨(R Z2485 u80 80),Z7239,(R Z2485 u80 80),(R Z2485 u80 80)⟩,⟨(R u124 Z3308 124),Z7747,(R u124 Z3308 124),(R u124 Z3308 124)⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p38342 ok38342)
