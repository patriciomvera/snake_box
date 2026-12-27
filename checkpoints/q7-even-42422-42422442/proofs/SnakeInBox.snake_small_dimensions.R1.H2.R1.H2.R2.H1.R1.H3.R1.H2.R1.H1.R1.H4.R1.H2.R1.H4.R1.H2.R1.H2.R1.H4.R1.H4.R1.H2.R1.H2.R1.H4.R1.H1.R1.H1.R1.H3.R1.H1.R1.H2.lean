import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1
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
private def s31281 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 14020088509751603462204) (lf 57349) (lf 57349)) (node (lf 8486322021408760414342) (lf 16643981379) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 56630687899719) (lf 139650862661696) (lf 56630687899719) (lf 56630687899719)) (node (lf 1876131) (lf 90169483231246) (lf 1876131) (lf 1876131))) (node (node (lf 22541129293831) (lf 3162407) (lf 22541129293831) (lf 22541129293831)) (node (lf 131403384971407) (lf 1144014371850010678) (lf 131403384971407) (lf 131403384971407)) (node (lf 130305886822541) (lf 7527172394363048755240) (lf 130305886822541) (lf 130305886822541)) (node (lf 136905372803241) (lf 108862657576996) (lf 136905372803241) (lf 136905372803241))) (node (node (lf 1187857) (lf 3440987) (lf 1187857) (lf 1187857)) (node (lf 101717107957927) (lf 131951059927056) (lf 101717107957927) (lf 101717107957927)) (node (lf 134705007239381) (lf 9297978767246163886132) (lf 134705007239381) (lf 134705007239381)) (node (lf 16175194287) (lf 134153707094086) (lf 16175194287) (lf 16175194287))) (node (node (lf 1288063580368977934) (lf 878297594512916496) (lf 1288063580368977934) (lf 1288063580368977934)) (node (lf 8389107765) (lf 105564391079976) (lf 8389107765) (lf 8389107765)) (node (lf 778315) (lf 6789140484234552836104) (lf 778315) (lf 778315)) (lf 9298276040563618382004))) (node (node (node (lf 1597579) (lf 140203706269886) (lf 1597579) (lf 1597579)) (node (lf 128104447402121) (lf 918821190502998046) (lf 128104447402121) (lf 128104447402121)) (node (lf 48933166964745) (lf 117661971955796) (lf 48933166964745) (lf 48933166964745)) (node (lf 7852564517) (lf 9076473705580984451092) (lf 7852564517) (lf 7852564517))) (node (node (lf 9597722763) (lf 3178809) (lf 9597722763) (lf 9597722763)) (node (lf 16308936883) (lf 954875276826345539) (lf 16308936883) (lf 16308936883)) (node (lf 1679561) (lf 8264925065921484406828) (lf 1679561) (lf 1679561)) (node (lf 1941613) (lf 101166210285606) (lf 1941613) (lf 1941613))) (node (node (lf 10134659219) (lf 3309923) (lf 10134659219) (lf 10134659219)) (node (lf 9076653869361651826838) (lf 6715398548333900709904) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 65426915254295) (lf 9298167918430513791028) (lf 65426915254295) (lf 65426915254295)) (lf 16175194345)) (node (node (lf 123158188507280) (lf 1144021517400522768) (lf 123158188507280) (lf 123158188507280)) (node (lf 12953575599) (lf 116559775957036) (lf 12953575599) (lf 12953575599)) (node (lf 8389369941) (lf 127552476479496) (lf 8389369941) (lf 8389369941)) (lf 140204444672215))) (node (node (node (lf 10000343173) (lf 3383707) (lf 10000343173) (lf 10000343173)) (node (lf 11745452171) (lf 819749701120606252) (lf 11745452171) (lf 11745452171)) (node (lf 13490495625) (lf 138554572243056) (lf 13490495625) (lf 13490495625)) (node (lf 7047274535) (lf 134150351650836) (lf 7047274535) (lf 7047274535))) (node (node (lf 95117487743109) (lf 3178821) (lf 95117487743109) (lf 95117487743109)) (node (lf 93091568025198314593222676) (lf 1117010366271782998) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 16174882961) (lf 8265060173910305767468) (lf 16174882961) (lf 16174882961)) (node (lf 130307900154029) (lf 129755526299716) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 954862087049461892) (lf 3342709) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 106115288719541) (lf 8855337954478412857360) (lf 106115288719541) (lf 106115288719541)) (node (lf 9076770979996205891734) (lf 8265060184905422045248) (lf 9076770979996205891734) (lf 9076770979996205891734)) (lf 68727329415221)) (node (node (lf 88255274378863047984037892) (lf 12215148598) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 175926223011896) (lf 136351119769646) (lf 175926223011896) (lf 175926223011896)) (node (lf 8523604055) (lf 118756383326216) (lf 8523604055) (lf 8523604055)) (lf 9372063017957162926262))) (node (node (node (lf 4764852231) (lf 3375389) (lf 4764852231) (lf 4764852231)) (node (lf 95119165653132) (lf 954862087988478004) (lf 95119165653132) (lf 95119165653132)) (node (lf 1679437) (lf 9371909846634584522782) (lf 1679437) (lf 1679437)) (node (lf 66528037642343) (lf 8560036937906308562980) (lf 66528037642343) (lf 66528037642343))) (node (node (lf 9961448981879698046982) (lf 3457357) (lf 9961448981879698046982) (lf 9961448981879698046982)) (node (lf 31339772796967) (lf 1144050653250650179) (lf 31339772796967) (lf 31339772796967)) (node (lf 46734814781461) (lf 8264961095818015064110) (lf 46734814781461) (lf 46734814781461)) (node (lf 1957999) (lf 107764488110136) (lf 1957999) (lf 1957999))) (node (node (lf 100615985488007) (lf 3359103) (lf 100615985488007) (lf 100615985488007)) (node (lf 499763) (lf 98966650126366) (lf 499763) (lf 499763)) (node (lf 123709622509781) (lf 9298167936022699835476) (lf 123709622509781) (lf 123709622509781)) (lf 136905641320629)) (node (node (lf 8412526040113556504708) (lf 14228414548) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 97926681115941660810297348) (lf 112162400469046) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 1585320401457348696) (lf 1146892) (lf 1585320401457348696) (lf 1585320401457348696)) (lf 136905775456441)))) (node (node (node (node (lf 77978150488493595035746308) (lf 16980541660) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 22542605918217) (lf 16912449603) (lf 22542605918217) (lf 22542605918217)) (node (lf 98531217821732469624815622) (lf 123158724870216) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 1892515) (lf 108861181181966) (lf 1892515) (lf 1892515))) (node (node (lf 9740205152083120300038) (lf 3391789) (lf 9740205152083120300038) (lf 9740205152083120300038)) (node (lf 1071961176664260774) (lf 963875879145463872) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 1958091) (lf 9298059825442386935848) (lf 1958091) (lf 1958091)) (node (lf 9150666052579048063144) (lf 130852890460196) (lf 9150666052579048063144) (lf 9150666052579048063144))) (node (node (lf 149534722326536) (lf 3318163) (lf 149534722326536) (lf 149534722326536)) (node (lf 135802505339063) (lf 6420178585559972954128) (lf 135802505339063) (lf 135802505339063)) (node (lf 121510330671253) (lf 7527172400960118521908) (lf 121510330671253) (lf 121510330671253)) (node (lf 17114718439) (lf 134154915053656) (lf 17114718439) (lf 17114718439))) (node (node (lf 10671546511) (lf 918841536031588368) (lf 10671546511) (lf 10671546511)) (node (lf 1564735) (lf 117659019165736) (lf 1564735) (lf 1564735)) (node (lf 1810643) (lf 90169080578056) (lf 1810643) (lf 1810643)) (lf 2023543))) (node (node (node (lf 1089541) (lf 3195139) (lf 1089541) (lf 1089541)) (node (lf 828755251310133384) (lf 963877533244899358) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 57729259970569) (lf 138552693194836) (lf 57729259970569) (lf 57729259970569)) (node (lf 15638241477) (lf 6789149498030877360148) (lf 15638241477) (lf 15638241477))) (node (node (lf 1140957195) (lf 3391803) (lf 1140957195) (lf 1140957195)) (node (lf 8929043885775664726162) (lf 1008918477656555596) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 1843401) (lf 7527082324569524437036) (lf 1843401) (lf 1843401)) (node (lf 68727060930661) (lf 129753513033766) (lf 68727060930661) (lf 68727060930661))) (node (node (lf 1220629) (lf 3359083) (lf 1220629) (lf 1220629)) (node (lf 31339772813353) (lf 9150368766067990708240) (lf 31339772813353) (lf 31339772813353)) (node (lf 119311441748167) (lf 8855337975369133785142) (lf 119311441748167) (lf 119311441748167)) (lf 7986896979)) (node (node (lf 303139) (lf 11275624488) (lf 303139) (lf 303139)) (node (lf 12819292319) (lf 136350985551916) (lf 12819292319) (lf 12819292319)) (node (lf 1024093) (lf 7231952413996934955016) (lf 1024093) (lf 1024093)) (lf 136905775308983))) (node (node (node (lf 11074117765) (lf 3178765) (lf 11074117765) (lf 11074117765)) (node (lf 59926403964941) (lf 1008913530458210348) (lf 59926403964941) (lf 59926403964941)) (node (lf 15638012041) (lf 139654889193596) (lf 15638012041) (lf 15638012041)) (node (lf 7986798631) (lf 90170020102166) (lf 7986798631) (lf 7986798631))) (node (node (lf 918813498284261508) (lf 3162439) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 99517816152213) (lf 1080987066810892384) (lf 99517816152213) (lf 99517816152213)) (node (lf 5839167571) (lf 9371900847131911159852) (lf 5839167571) (lf 5839167571)) (node (lf 139104396091565) (lf 134153707094086) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 30238650327059) (lf 3424633) (lf 30238650327059) (lf 30238650327059)) (node (lf 136902151184567) (lf 9298077826646756917264) (lf 136902151184567) (lf 136902151184567)) (node (lf 53332287348821) (lf 8855446067257749012544) (lf 53332287348821) (lf 53332287348821)) (lf 66528306044981)) (node (node (lf 95119098552453) (lf 12886237248) (lf 95119098552453) (lf 95119098552453)) (node (lf 565315) (lf 105565196386356) (lf 565315) (lf 565315)) (node (lf 1843423) (lf 7231790286609372577804) (lf 1843423) (lf 1843423)) (lf 66528440393785))) (node (node (node (lf 79187223900077411688054791) (lf 3490077) (lf 79187223900077411688054791) (lf 79187223900077411688054791)) (node (lf 129753983254668) (lf 1116991674574110772) (lf 129753983254668) (lf 129753983254668)) (node (lf 59928551661581) (lf 9298239963929923944478) (lf 59928551661581) (lf 59928551661581)) (node (lf 62129453998121) (lf 127554355527716) (lf 62129453998121) (lf 62129453998121))) (node (node (lf 96216999387271) (lf 3375445) (lf 96216999387271) (lf 96216999387271)) (node (lf 65424767508519) (lf 86871082516496) (lf 65424767508519) (lf 65424767508519)) (node (lf 64327403610133) (lf 8265060175009817395246) (lf 64327403610133) (lf 64327403610133)) (node (lf 69826572574767) (lf 129754720993336) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 963857191810515078) (lf 3473791) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 417835) (lf 112160789856286) (lf 417835) (lf 417835)) (node (lf 136904298930391) (lf 9298167937122211463254) (lf 136904298930391) (lf 136904298930391)) (lf 139104933028069)) (node (node (lf 56628540203047) (lf 14362632278) (lf 56628540203047) (lf 56628540203047)) (node (lf 125908377215173) (lf 131953610063926) (lf 125908377215173) (lf 125908377215173)) (node (lf 1843423) (lf 8707745985290935238668) (lf 1843423) (lf 1843423)) (lf 136904835801273)))) (node (node (node (node (lf 1335429) (lf 1720444884563640414) (lf 1335429) (lf 1335429)) (node (lf 57727112241161) (lf 17046683715) (lf 57727112241161) (lf 57727112241161)) (node (lf 15503909063) (lf 139651399532616) (lf 15503909063) (lf 15503909063)) (node (lf 1990851) (lf 135249460641806) (lf 1990851) (lf 1990851))) (node (node (lf 110512261177481) (lf 3408175) (lf 110512261177481) (lf 110512261177481)) (node (lf 1466419) (lf 1144021520621748288) (lf 1466419) (lf 1466419)) (node (lf 1630351) (lf 8265096200508301541416) (lf 1630351) (lf 1630351)) (node (lf 9150666052578913616040) (lf 108862791794726) (lf 9150666052578913616040) (lf 9150666052578913616040))) (node (node (lf 9731940489) (lf 3473761) (lf 9731940489) (lf 9731940489)) (node (lf 100617327796375) (lf 9371657637358869921808) (lf 100617327796375) (lf 100617327796375)) (node (lf 8117540287063797563540) (lf 9371846808334429126708) (lf 8117540287063797563540) (lf 8117540287063797563540)) (lf 9372026984762366017710)) (node (node (lf 999903581552427150) (lf 1008913528579162128) (lf 999903581552427150) (lf 999903581552427150)) (node (lf 8523358271) (lf 138549740404776) (lf 8523358271) (lf 8523358271)) (node (lf 1728715) (lf 7305658325498614562824) (lf 1728715) (lf 1728715)) (lf 69826975260759))) (node (node (node (lf 4630585349) (lf 3293443) (lf 4630585349) (lf 4630585349)) (node (lf 1044936279962452104) (lf 1134993975838007326) (lf 1044936279962452104) (lf 1044936279962452104)) (node (lf 128106595147973) (lf 136353804124246) (lf 128106595147973) (lf 128106595147973)) (node (lf 15906676901) (lf 101165002326036) (lf 15906676901) (lf 15906676901))) (node (node (lf 5167521805) (lf 3350935) (lf 5167521805) (lf 5167521805)) (node (lf 64324987412501) (lf 1135019269370642508) (lf 64324987412501) (lf 64324987412501)) (node (lf 1843345) (lf 8264961094718503436332) (lf 1843345) (lf 1843345)) (node (lf 62129722466349) (lf 118759604551736) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 5704425477) (lf 3285391) (lf 5704425477) (lf 5704425477)) (node (lf 66524279136297) (lf 7822230214356251344912) (lf 66524279136297) (lf 66524279136297)) (node (lf 135804116164807) (lf 8855446061760190873654) (lf 135804116164807) (lf 135804116164807)) (lf 16577880275)) (node (node (lf 1351843) (lf 13087637548) (lf 1351843) (lf 1351843)) (node (lf 17114325151) (lf 100067235512366) (lf 17114325151) (lf 17114325151)) (node (lf 14832804045) (lf 101164197019656) (lf 14832804045) (lf 14832804045)) (lf 140204310323415))) (node (node (node (lf 13221798021) (lf 3326223) (lf 13221798021) (lf 13221798021)) (node (lf 11068532857727317475340) (lf 819750800632234030) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 7181279307) (lf 8855211861385427648542) (lf 7181279307) (lf 7181279307)) (node (lf 15638257863) (lf 108861718052886) (lf 15638257863) (lf 15638257863))) (node (node (lf 1171471) (lf 3424585) (lf 1171471) (lf 1171471)) (node (lf 134702591025301) (lf 1135039055815114819) (lf 134702591025301) (lf 134702591025301)) (node (lf 14430150867) (lf 9150593961442522431532) (lf 14430150867) (lf 14430150867)) (node (lf 130307497500845) (lf 1769560) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 47832447049751) (lf 3219847) (lf 47832447049751) (lf 47832447049751)) (node (lf 136901614280873) (lf 8855446040869469945872) (lf 136901614280873) (lf 136901614280873)) (node (lf 66526963769431) (lf 7896161338824648720460) (lf 66526963769431) (lf 66526963769431)) (lf 68727329169461)) (node (node (lf 99517413499013) (lf 13423108168) (lf 99517413499013) (lf 99517413499013)) (node (lf 1614019) (lf 117659824472116) (lf 1614019) (lf 1614019)) (node (lf 17114587351) (lf 82472767504396) (lf 17114587351) (lf 17114587351)) (lf 13872496543863466164312))) (node (node (node (lf 13355786375) (lf 3440927) (lf 13355786375) (lf 13355786375)) (node (lf 61026049810447) (lf 1144021519816441908) (lf 61026049810447) (lf 61026049810447)) (node (lf 12249124504285601153036) (lf 7822194198753371848744) (lf 12249124504285601153036) (lf 12249124504285601153036)) (node (lf 136904835915977) (lf 7969822192339821985828) (lf 136904835915977) (lf 136904835915977))) (node (node (lf 96217938911371) (lf 3359063) (lf 96217938911371) (lf 96217938911371)) (node (lf 65424633258007) (lf 98965710602256) (lf 65424633258007) (lf 65424633258007)) (node (lf 102762974726248130400632852) (lf 9371909855430677545006) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 140203907735787) (lf 8707836088069808390212) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 156134677839884) (lf 1335363) (lf 156134677839884) (lf 156134677839884)) (node (lf 1466539) (lf 131951999451166) (lf 1466539) (lf 1466539)) (node (lf 1008925627905638600) (lf 9372063005305799114848) (lf 1008925627905638600) (lf 1008925627905638600)) (lf 136905641205941)) (node (node (lf 96218610196615) (lf 15033720928) (lf 96218610196615) (lf 96218610196615)) (node (lf 125907840311429) (lf 109964048269376) (lf 125907840311429) (lf 125907840311429)) (node (lf 942181) (lf 9002983962463372509196) (lf 942181) (lf 942181)) (lf 9187586568371679461560)))) (node (node (node (node (lf 1335431) (lf 14093884494345342271550) (lf 1335431) (lf 1335431)) (node (lf 57728185999369) (lf 819744752982736926) (lf 57728185999369) (lf 57728185999369)) (node (lf 1646665) (lf 131955086458956) (lf 1646665) (lf 1646665)) (node (lf 7047258181) (lf 6051207677487115059220) (lf 7047258181) (lf 7047258181))) (node (node (lf 900812293645844612) (lf 3359031) (lf 900812293645844612) (lf 900812293645844612)) (node (lf 7717969971) (lf 1135017065582231619) (lf 7717969971) (lf 7717969971)) (node (lf 13624729743) (lf 9298167911833444024360) (lf 13624729743) (lf 13624729743)) (node (lf 15906726091) (lf 135251071254566) (lf 15906726091) (lf 15906726091))) (node (node (lf 1543675923) (lf 3162467) (lf 1543675923) (lf 1543675923)) (node (lf 7010591510958326464662) (lf 8855211853688846254096) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 9003002018649834291348) (lf 9150548929844295155764) (lf 9003002018649834291348) (lf 9003002018649834291348)) (lf 202317723713640)) (node (node (lf 15101075601) (lf 1116999919636250640) (lf 15101075601) (lf 15101075601)) (node (lf 4228243487) (lf 100067101294636) (lf 4228243487) (lf 4228243487)) (node (lf 6510321741) (lf 101164197019656) (lf 6510321741) (lf 6510321741)) (lf 140204444672243))) (node (node (node (lf 2483200005) (lf 3449251) (lf 2483200005) (lf 2483200005)) (node (lf 90068884478223274941366282) (lf 774711505823563816) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 13490512009) (lf 136354475212896) (lf 13490512009) (lf 13490512009)) (node (lf 9003074085041038983332) (lf 1212436) (lf 9003074085041038983332) (lf 9003074085041038983332))) (node (node (lf 5167751181) (lf 3473729) (lf 5167751181) (lf 5167751181)) (node (lf 64324987297813) (lf 1117009266760155220) (lf 64324987297813) (lf 64324987297813)) (node (lf 16175079629) (lf 7822284272944942678060) (lf 16175079629) (lf 16175079629)) (node (lf 139104396091627) (lf 1507384) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 117110136283269) (lf 3482023) (lf 117110136283269) (lf 117110136283269)) (node (lf 66524816023593) (lf 7822239221555506102288) (lf 66524816023593) (lf 66524816023593)) (node (lf 135804116066455) (lf 9298239977124063477814) (lf 135804116066455) (lf 135804116066455)) (lf 2007157)) (node (node (lf 1351717) (lf 12080930868) (lf 1351717) (lf 1351717)) (node (lf 1441187619047702584) (lf 116559910174766) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 1826911) (lf 8560181037701221892104) (lf 1826911) (lf 1826911)) (lf 9372063017957968363734))) (node (node (node (lf 1543577607) (lf 3522833) (lf 1543577607) (lf 1543577607)) (node (lf 95119232770189) (lf 1008913530592428078) (lf 95119232770189) (lf 95119232770189)) (node (lf 15772262603) (lf 8264961087021922041886) (lf 15772262603) (lf 15772262603)) (node (lf 16577781959) (lf 107762206408726) (lf 16577781959) (lf 16577781959))) (node (node (lf 25840603766799) (lf 3293515) (lf 25840603766799) (lf 25840603766799)) (node (lf 1098979476296319124) (lf 1135043456478969976) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 14430134419) (lf 9298276000423524368428) (lf 14430134419) (lf 14430134419)) (node (lf 8855504637150434525356) (lf 1998964) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 10256777044238822162438) (lf 3441021) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 1116994424628740264) (lf 9372080975723843518480) (lf 1116994424628740264) (lf 1116994424628740264)) (node (lf 66526426865737) (lf 9150593979034708475980) (lf 66526426865737) (lf 66526426865737)) (lf 112434676543674628493180980)) (node (node (lf 6641602578041397330052) (lf 13691543628) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 1613893) (lf 138550545711156) (lf 1613893) (lf 1613893)) (node (lf 17114587295) (lf 101164465455116) (lf 17114587295) (lf 17114587295)) (lf 13872496542763149099064))) (node (node (node (lf 13355901063) (lf 3178789) (lf 13355901063) (lf 13355901063)) (node (lf 11142328842320922066958) (lf 1008906378532118582) (lf 11142328842320922066958) (lf 11142328842320922066958)) (node (lf 15906480325) (lf 8264925063722461151272) (lf 15906480325) (lf 15906480325)) (node (lf 136904835899593) (lf 7305793448880598712356) (lf 136904835899593) (lf 136904835899593))) (node (node (lf 10671480967) (lf 3211609) (lf 10671480967) (lf 10671480967)) (node (lf 93696104730989123407855638) (lf 112159850332176) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 119311307530389) (lf 9371954891426951331886) (lf 119311307530389) (lf 119311307530389)) (node (lf 16175194343) (lf 129755526299716) (lf 16175194343) (lf 16175194343))) (node (node (lf 1279072875734794252) (lf 711647910458277904) (lf 1279072875734794252) (lf 1279072875734794252)) (node (lf 532541) (lf 94569274638376) (lf 532541) (lf 532541)) (node (lf 778333) (lf 81372987424776) (lf 778333) (lf 778333)) (lf 139104664330421)) (node (node (lf 127005875364007) (lf 16107462768) (lf 127005875364007) (lf 127005875364007)) (node (lf 8412634141899923931268) (lf 123158187999296) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 1892581) (lf 81373390077966) (lf 1892581) (lf 1892581)) (lf 68727329366109))))) (node (node (node (node (node (lf 155655) (lf 139104664527069) (lf 155655) (lf 155655)) (node (lf 8486322024707295297670) (lf 16644595832) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 56630687883271) (lf 112163608428616) (lf 56630687883271) (lf 56630687883271)) (node (lf 1925351) (lf 91268994875406) (lf 1925351) (lf 1925351))) (node (node (lf 40133315338247) (lf 3162411) (lf 40133315338247) (lf 40133315338247)) (node (lf 105015105872015) (lf 1144021519950659638) (lf 105015105872015) (lf 105015105872015)) (node (lf 130306960629901) (lf 7822320299542938452008) (lf 130306960629901) (lf 130306960629901)) (node (lf 132506789159081) (lf 8707836070477622345764) (lf 132506789159081) (lf 132506789159081))) (node (node (lf 9346855575561) (lf 3473755) (lf 9346855575561) (lf 9346855575561)) (node (lf 101717107957911) (lf 136349106503696) (lf 101717107957911) (lf 101717107957911)) (node (lf 121510599237781) (lf 7527136372163099492404) (lf 121510599237781) (lf 121510599237781)) (node (lf 17114718443) (lf 127557845188696) (lf 17114718443) (lf 17114718443))) (node (node (lf 1288081172555022350) (lf 819744752043212816) (lf 1288081172555022350) (lf 1288081172555022350)) (node (lf 499757) (lf 109962437656616) (lf 499757) (lf 499757)) (node (lf 680011) (lf 7231862342004387381256) (lf 680011) (lf 680011)) (lf 9150688575524852891828))) (node (node (node (lf 1335443) (lf 1148553160883421374) (lf 1335443) (lf 1335443)) (node (lf 101716168319113) (lf 918841536971112478) (lf 101716168319113) (lf 101716168319113)) (node (lf 57729259986953) (lf 123159530176596) (lf 57729259986953) (lf 57729259986953)) (node (lf 6778560549) (lf 6125057704176870785044) (lf 6778560549) (lf 6778560549))) (node (node (lf 11476787339) (lf 3211577) (lf 11476787339) (lf 11476787339)) (node (lf 12282388627) (lf 954875284275494988) (lf 12282388627) (lf 12282388627)) (node (lf 1843405) (lf 9297942734051098345516) (lf 1843405) (lf 1843405)) (node (lf 68727060930667) (lf 107763280150566) (lf 68727060930667) (lf 68727060930667))) (node (node (lf 12013723795) (lf 3342691) (lf 12013723795) (lf 12013723795)) (node (lf 9076653868811560468630) (lf 7379481334988652527632) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 65426780905495) (lf 9150666023434607001652) (lf 65426780905495) (lf 65426780905495)) (lf 16175177961)) (node (node (lf 123158188507280) (lf 10940039198) (lf 123158188507280) (lf 123158188507280)) (node (lf 12953575583) (lf 117659287601196) (lf 12953575583) (lf 12953575583)) (node (lf 761941) (lf 129751499767816) (lf 761941) (lf 761941)) (lf 140204444672183))) (node (node (node (lf 11074084997) (lf 3522823) (lf 11074084997) (lf 11074084997)) (node (lf 15772016811) (lf 918828887084392492) (lf 15772016811) (lf 15772016811)) (node (lf 128106595131529) (lf 139654083887216) (lf 128106595131529) (lf 128106595131529)) (node (lf 7986864231) (lf 6125057705276382412822) (lf 7986864231) (lf 7986864231))) (node (node (lf 112711552868493) (lf 3195205) (lf 112711552868493) (lf 112711552868493)) (node (lf 101716973740197) (lf 1135024764781297750) (lf 101716973740197) (lf 101716973740197)) (node (lf 16175079569) (lf 8855355984270085161004) (lf 16175079569) (lf 16175079569)) (node (lf 139104396091621) (lf 1605700) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 954862087049461892) (lf 3252619) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 101717107974313) (lf 9371846788543219826704) (lf 101717107974313) (lf 101717107974313)) (node (lf 9076798002144061472918) (lf 8855355995265201438784) (lf 9076798002144061472918) (lf 9076798002144061472918)) (lf 68727597867109)) (node (node (lf 88255274414891845003001860) (lf 12214362166) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 12953575609) (lf 138550143057966) (lf 12953575609) (lf 12953575609)) (node (lf 6376054815) (lf 129751499767816) (lf 6376054815) (lf 6376054815)) (lf 9372058511608756486326))) (node (node (node (lf 2617434119) (lf 3391773) (lf 2617434119) (lf 2617434119)) (node (lf 129753983303844) (lf 963869287243235380) (lf 129753983303844) (lf 129753983303844)) (node (lf 59928551710789) (lf 8855446048566051340318) (lf 59928551710789) (lf 59928551710789)) (node (lf 66528037642341) (lf 91270471270436) (lf 66528037642341) (lf 66528037642341))) (node (node (lf 87420906365067) (lf 3490125) (lf 87420906365067) (lf 87420906365067)) (node (lf 31339772796951) (lf 1144052854756982908) (lf 31339772796951) (lf 31339772796951)) (node (lf 64327135158293) (lf 9150404811357684154414) (lf 64327135158293) (lf 64327135158293)) (node (lf 62129856929839) (lf 108863999754296) (lf 62129856929839) (lf 62129856929839))) (node (node (lf 118208171532423) (lf 3383707) (lf 118208171532423) (lf 118208171532423)) (node (lf 499755) (lf 100066161770526) (lf 499755) (lf 499755)) (node (lf 119311441764553) (lf 9371954912317672259668) (lf 119311441764553) (lf 119311441764553)) (lf 139104664576213)) (node (node (lf 1368103) (lf 14227767363) (lf 1368103) (lf 1368103)) (node (lf 97926681115943859833552900) (lf 116560447045686) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 193520556818524) (lf 8707691942095406694412) (lf 193520556818524) (lf 193520556818524)) (lf 136905775325369)))) (node (node (node (node (lf 1106053) (lf 16980476124) (lf 1106053) (lf 1106053)) (node (lf 57727112241189) (lf 16913031292) (lf 57727112241189) (lf 57727112241189)) (node (lf 12027736550504384708614) (lf 131954818023496) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 1990891) (lf 118756785979406) (lf 1990891) (lf 1990891))) (node (node (lf 9740205152083120300036) (lf 3440941) (lf 9740205152083120300036) (lf 9740205152083120300036)) (node (lf 1071952929991475342) (lf 1080971125838446656) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 1663119) (lf 9371846801737359360040) (lf 1663119) (lf 1663119)) (node (lf 8855486620552901755048) (lf 134151425392676) (lf 8855486620552901755048) (lf 8855486620552901755048))) (node (node (lf 9731956877) (lf 3375457) (lf 9731956877) (lf 9731956877)) (node (lf 101717107859607) (lf 6715326490739862650896) (lf 101717107859607) (lf 101717107859607)) (node (lf 134705007206549) (lf 7822320306140008218676) (lf 134705007206549) (lf 134705007206549)) (node (lf 140203773452463) (lf 135254426697816) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 12819095703) (lf 954870333050617872) (lf 12819095703) (lf 12819095703)) (node (lf 4362592311) (lf 123156577386536) (lf 4362592311) (lf 4362592311)) (node (lf 1810635) (lf 91268592222216) (lf 1810635) (lf 1810635)) (lf 69827109511255))) (node (node (node (lf 872488965) (lf 3219847) (lf 872488965) (lf 872488965)) (node (lf 1044936279962468516) (lf 1080950779504255006) (lf 1044936279962468516) (lf 1044936279962468516)) (node (lf 12101532535098123534404) (lf 139652204838996) (lf 12101532535098123534404) (lf 12101532535098123534404)) (node (lf 15638241445) (lf 9002758786880050085908) (lf 15638241445) (lf 15638241445))) (node (node (lf 5167489035) (lf 3473723) (lf 5167489035) (lf 5167489035)) (node (lf 1482805) (lf 1008918479804039244) (lf 1482805) (lf 1482805)) (node (lf 1974473) (lf 7822230229749414133804) (lf 1974473) (lf 1974473)) (node (lf 62129722662989) (lf 134151559610406) (lf 62129722662989) (lf 62129722662989))) (node (node (lf 3556941843) (lf 3244397) (lf 3556941843) (lf 3556941843)) (node (lf 66524279136309) (lf 9297942718657935556624) (lf 66524279136309) (lf 66524279136309)) (node (lf 122610110881991) (lf 7896125297933001785398) (lf 122610110881991) (lf 122610110881991)) (lf 16577896691)) (node (node (lf 319523) (lf 13087604776) (lf 319523) (lf 319523)) (node (lf 17114325175) (lf 138550008840236) (lf 17114325175) (lf 17114325175)) (node (lf 15101305045) (lf 7305739390291907379208) (lf 15101305045) (lf 15101305045)) (lf 140204310421719))) (node (node (node (lf 13221601413) (lf 3244301) (lf 13221601413) (lf 13221601413)) (node (lf 59926403915789) (lf 1144008874291871788) (lf 59926403915789) (lf 59926403915789)) (node (lf 128107668906121) (lf 8264898036627138740254) (lf 128107668906121) (lf 128107668906121)) (node (lf 6912794663) (lf 91269531746326) (lf 6912794663) (lf 6912794663))) (node (node (lf 918828891648401546) (lf 3211591) (lf 918828891648401546) (lf 918828891648401546)) (node (lf 134702322573477) (lf 1080987068958376032) (lf 134702322573477) (lf 134702322573477)) (node (lf 7718232147) (lf 8855401020266358947884) (lf 7718232147) (lf 7718232147)) (node (lf 132507057627309) (lf 1622086) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 47830836371475) (lf 3449251) (lf 47830836371475) (lf 47830836371475)) (node (lf 136901614297257) (lf 8855391997673941401616) (lf 136901614297257) (lf 136901614297257)) (node (lf 48934106603593) (lf 9298077857433082495048) (lf 48934106603593) (lf 48934106603593)) (lf 66528305913909)) (node (node (lf 125905692598437) (lf 12885450816) (lf 125905692598437) (lf 125905692598437)) (node (lf 581699) (lf 109963242962996) (lf 581699) (lf 581699)) (node (lf 17114603743) (lf 7969660049559096819724) (lf 17114603743) (lf 17114603743)) (lf 66528440295513))) (node (node (node (lf 9597689991) (lf 3522845) (lf 9597689991) (lf 9597689991)) (node (lf 1433647) (lf 1135006073083625524) (lf 1433647) (lf 1433647)) (node (lf 12249124504285601153092) (lf 9372026940224896368670) (lf 12249124504285601153092) (lf 12249124504285601153092)) (node (lf 108807751456828358694338600) (lf 129753378816036) (lf 108807751456828358694338600) (lf 108807751456828358694338600))) (node (node (lf 96217938927759) (lf 3391829) (lf 96217938927759) (lf 96217938927759)) (node (lf 65424767508503) (lf 92368640737296) (lf 65424767508503) (lf 65424767508503)) (node (lf 64327135043605) (lf 8265096203806836424750) (lf 64327135043605) (lf 64327135043605)) (node (lf 69826438324271) (lf 130854232637496) (lf 69826438324271) (lf 69826438324271))) (node (node (lf 963870386419851410) (lf 3506559) (lf 963870386419851410) (lf 963870386419851410)) (node (lf 1414164371881738282) (lf 116558836432926) (lf 1414164371881738282) (lf 1414164371881738282)) (node (lf 136903762043081) (lf 9150666047623862812768) (lf 136903762043081) (lf 136903762043081)) (lf 139104933028053)) (node (node (lf 88859811120682653817520134) (lf 14362001475) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 125907571875973) (lf 136351656640566) (lf 125907571875973) (lf 125907571875973)) (node (lf 1843421) (lf 107761535320076) (lf 1843421) (lf 1843421)) (lf 1121531563521933528)))) (node (node (node (node (lf 1597573) (lf 1720444884563640382) (lf 1597573) (lf 1597573)) (node (lf 31338833158153) (lf 17047249022) (lf 31338833158153) (lf 31338833158153)) (node (lf 14430036103) (lf 116561923440716) (lf 14430036103) (lf 14430036103)) (node (lf 1990819) (lf 1163278) (lf 1990819) (lf 1990819))) (node (node (lf 756683911430455428) (lf 3457327) (lf 756683911430455428) (lf 756683911430455428)) (node (lf 3691421747) (lf 954873085252239432) (lf 3691421747) (lf 3691421747)) (node (lf 1958111) (lf 8855392010868080934952) (lf 1958111) (lf 1958111)) (node (lf 7449976939) (lf 118758396592166) (lf 7449976939) (lf 7449976939))) (node (node (lf 9731940489) (lf 3490145) (lf 9731940489) (lf 9731940489)) (node (lf 135801968418967) (lf 8264898028930557345808) (lf 135801968418967) (lf 135801968418967)) (node (lf 9003002018649834406036) (lf 7822338320538517733428) (lf 9003002018649834406036) (lf 9003002018649834406036)) (lf 1974385)) (node (node (lf 12953313425) (lf 1080953530431176720) (lf 12953313425) (lf 12953313425)) (node (lf 4228309039) (lf 139649252048936) (lf 4228309039) (lf 4228309039)) (node (lf 122060556353738) (lf 8560036922513145774088) (lf 122060556353738) (lf 122060556353738)) (lf 69826975162455))) (node (node (node (lf 1409392645) (lf 3318163) (lf 1409392645) (lf 1409392645)) (node (lf 1400875) (lf 1135014319085289502) (lf 1400875) (lf 1400875)) (node (lf 110514274869385) (lf 138552827412566) (lf 110514274869385) (lf 110514274869385)) (node (lf 16443547845) (lf 127553281785876) (lf 16443547845) (lf 16443547845))) (node (node (lf 42334217707533) (lf 3375425) (lf 42334217707533) (lf 42334217707533)) (node (lf 31339638464533) (lf 1144026463994478659) (lf 31339638464533) (lf 31339638464533)) (node (lf 1974417) (lf 9297978762848117375020) (lf 1974417) (lf 1974417)) (node (lf 68726792429613) (lf 127555697705016) (lf 68726792429613) (lf 68726792429613))) (node (node (lf 5704687637) (lf 3375473) (lf 5704687637) (lf 5704687637)) (node (lf 35737953542185) (lf 8855247882485865283600) (lf 35737953542185) (lf 35737953542185)) (node (lf 118211661586583) (lf 9150593966940080570422) (lf 118211661586583) (lf 118211661586583)) (lf 16577880243)) (node (node (lf 1368227) (lf 11677319203) (lf 1368227) (lf 1368227)) (node (lf 9371810785588483047582) (lf 105564793733166) (lf 9371810785588483047582) (lf 9371810785588483047582)) (node (lf 16980353237) (lf 7305793433487435923464) (lf 16980353237) (lf 16980353237)) (lf 140204310323383))) (node (node (node (lf 7231862348606289805445) (lf 3375377) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 11068532865973856059404) (lf 918829986596020270) (lf 11068532865973856059404) (lf 11068532865973856059404)) (node (lf 5167996939) (lf 7895990176750040891422) (lf 5167996939) (lf 5167996939)) (node (lf 15638257831) (lf 135249997512726) (lf 15638257831) (lf 15638257831))) (node (node (lf 25839664226315) (lf 3457353) (lf 25839664226315) (lf 25839664226315)) (node (lf 134702322458773) (lf 1135039060579942512) (lf 134702322458773) (lf 134702322458773)) (node (lf 16309199059) (lf 9298167914032467279916) (lf 16309199059) (lf 16309199059)) (node (lf 139104127393965) (lf 1900648) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 47832446984199) (lf 3375485) (lf 47832446984199) (lf 47832446984199)) (node (lf 136902151184553) (lf 9298239956233342550032) (lf 136902151184553) (lf 136902151184553)) (node (lf 66526426882121) (lf 8265096220299510841420) (lf 66526426882121) (lf 66526426882121)) (lf 112434676557187077582389300)) (node (node (lf 125906229502117) (lf 13422362691) (lf 125906229502117) (lf 125906229502117)) (node (lf 1630403) (lf 123157382692916) (lf 1630403) (lf 1630403)) (node (lf 14967038111) (lf 90169349013516) (lf 14967038111) (lf 14967038111)) (lf 13872496543863466164280))) (node (node (node (lf 10134610055) (lf 3473695) (lf 10134610055) (lf 10134610055)) (node (lf 61026049777679) (lf 878307492667850806) (lf 61026049777679) (lf 61026049777679)) (node (lf 12249124504285601103884) (lf 7895981175048344272936) (lf 12249124504285601103884) (lf 12249124504285601103884)) (node (lf 136904835915945) (lf 8560118002699601379364) (lf 136904835915945) (lf 136904835915945))) (node (node (lf 10671480971) (lf 3408215) (lf 10671480971) (lf 10671480971)) (node (lf 65424633159703) (lf 100065222246416) (lf 65424633159703) (lf 65424633159703)) (node (lf 102762974726246480931749908) (lf 8855446057362144362542) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 16175194347) (lf 9002983993249698086980) (lf 16175194347) (lf 16175194347))) (node (node (lf 156136825323532) (lf 10939924496) (lf 156136825323532) (lf 156136825323532)) (node (lf 12752142506) (lf 136350046027806) (lf 12752142506) (lf 12752142506)) (node (lf 1117015867454570708) (lf 9298276037806919712880) (lf 1117015867454570708) (lf 1117015867454570708)) (lf 136905641074869)) (node (node (lf 127005338443943) (lf 15033172035) (lf 127005338443943) (lf 127005338443943)) (node (lf 125908377182341) (lf 112163071557696) (lf 125908377182341) (lf 125908377182341)) (node (lf 827427) (lf 118756651761676) (lf 827427) (lf 827427)) (lf 1121531562716496056)))) (node (node (node (node (lf 1597575) (lf 140204243271902) (lf 1597575) (lf 1597575)) (node (lf 101716168335525) (lf 878307491057238046) (lf 101716168335525) (lf 101716168335525)) (node (lf 48933166964805) (lf 136353133035596) (lf 48933166964805) (lf 48933166964805)) (node (lf 7852630117) (lf 6124994653782087483412) (lf 7852630117) (lf 7852630117))) (node (node (lf 900812294115631238) (lf 3408183) (lf 900812294115631238) (lf 900812294115631238)) (node (lf 92487031301390908245950482) (lf 1135017070347386952) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 14966907023) (lf 9371954888128416448552) (lf 14966907023) (lf 14966907023)) (node (lf 15906726059) (lf 1359910) (lf 15906726059) (lf 15906726059))) (node (node (lf 3422724115) (lf 3195235) (lf 3422724115) (lf 3422724115)) (node (lf 9076653869361651925158) (lf 9297933711458680799248) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1761367) (lf 9298122882434240004148) (lf 1761367) (lf 1761367)) (lf 202317723697256)) (node (node (lf 12886196368) (lf 1134986279256612880) (lf 12886196368) (lf 12886196368)) (node (lf 8523341871) (lf 105564659515436) (lf 8523341871) (lf 8523341871)) (node (lf 8389402717) (lf 107761266884616) (lf 8389402717) (lf 8389402717)) (lf 136905775538391))) (node (node (node (lf 4630683653) (lf 3482023) (lf 4630683653) (lf 4630683653)) (node (lf 11745468587) (lf 819747502097350696) (lf 11745468587) (lf 11745468587)) (node (lf 128106595147913) (lf 138553498501216) (lf 128106595147913) (lf 128106595147913)) (node (lf 1892455) (lf 9076626827968315326484) (lf 1892455) (lf 1892455))) (node (node (lf 81000834017446539126980612) (lf 3506497) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 93089501971846011145191444) (lf 1135023665269669972) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 15101173905) (lf 8265006130714777223212) (lf 15101173905) (lf 15101173905)) (node (lf 132507057873069) (lf 108864805060676) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 98966046916740) (lf 3195253) (lf 98966046916740) (lf 98966046916740)) (node (lf 11511308769138242404404) (lf 9150404794865009737744) (lf 11511308769138242404404) (lf 11511308769138242404404)) (node (lf 9076798002144061571270) (lf 8855337980866691924032) (lf 9076798002144061571270) (lf 9076798002144061571270)) (lf 68727597867123)) (node (node (lf 29140078370853) (lf 12080144436) (lf 29140078370853) (lf 29140078370853)) (node (lf 1441187619047702584) (lf 117659421818926) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 6510338135) (lf 8707754990291166740488) (lf 6510338135) (lf 6510338135)) (lf 9372063017957968363702))) (node (node (node (lf 2617319431) (lf 3277077) (lf 2617319431) (lf 2617319431)) (node (lf 130303739125925) (lf 1135014320159031342) (lf 130303739125925) (lf 130303739125925)) (node (lf 13758980235) (lf 9371765731446508404766) (lf 13758980235) (lf 13758980235)) (node (lf 16577781927) (lf 118757322850326) (lf 16577781927) (lf 16577781927))) (node (node (lf 25840603750411) (lf 3342667) (lf 25840603750411) (lf 25840603750411)) (node (lf 1098977826827436180) (lf 1135043453861691459) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 8929188018558074372242) (lf 9372080991117006307372) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 9298240007368015970476) (lf 2015350) (lf 9298240007368015970476) (lf 9298240007368015970476))) (node (node (lf 10256777044239291965446) (lf 3473789) (lf 10256777044239291965446) (lf 10256777044239291965446)) (node (lf 1116998273120780456) (lf 92369580261406) (lf 1116998273120780456) (lf 1116998273120780456)) (node (lf 66526963769417) (lf 9298167931624653324364) (lf 66526963769417) (lf 66526963769417)) (lf 112434676557187076642734132)) (node (node (lf 8412526040113757855906) (lf 13690830915) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 46734412161093) (lf 139650057355316) (lf 46734412161093) (lf 46734412161093)) (node (lf 1843297) (lf 107761535320076) (lf 1843297) (lf 1843297)) (lf 136905775554793))) (node (node (node (lf 13356032135) (lf 3195173) (lf 13356032135) (lf 13356032135)) (node (lf 11142328850567594852366) (lf 1008913531129298998) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 13758931085) (lf 7379508369780556333096) (lf 13758931085) (lf 13758931085)) (node (lf 136904835899561) (lf 7969876235535350530084) (lf 136904835899561) (lf 136904835899561))) (node (node (lf 11745222791) (lf 3277145) (lf 11745222791) (lf 11745222791)) (node (lf 93696104703966975552176150) (lf 116557896908816) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 134704470319301) (lf 7379517383576880857140) (lf 134704470319301) (lf 134704470319301)) (node (lf 132507192058031) (lf 134153572876356) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 1302559) (lf 878288798419763216) (lf 1302559) (lf 1302559)) (node (lf 8389140541) (lf 95668786282536) (lf 8389140541) (lf 8389140541)) (node (lf 761939) (lf 7231799291609604079624) (lf 761939) (lf 761939)) (lf 134705544077493)) (node (node (lf 6715398561535624495238) (lf 16107044931) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 8412670170696942895236) (lf 131954281152576) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 1925349) (lf 6124994650483552600078) (lf 1925349) (lf 1925349)) (lf 68727329366077))))) (node (node (node (node (node (lf 286727) (lf 139104597410012) (lf 286727) (lf 286727)) (node (lf 1384489) (lf 16912449571) (lf 1384489) (lf 1384489)) (node (lf 12027664485213765386246) (lf 116561655005256) (lf 12027664485213765386246) (lf 12027664485213765386246)) (node (lf 1990887) (lf 91268994875406) (lf 1990887) (lf 1990887))) (node (node (lf 40134926016521) (lf 3244331) (lf 40134926016521) (lf 40134926016521)) (node (lf 131403384938639) (lf 900827140743299136) (lf 131403384938639) (lf 131403384938639)) (node (lf 8707854107422429315212) (lf 7896107275837910876200) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 136904835670185) (lf 118758262374436) (lf 136904835670185) (lf 136904835670185))) (node (node (lf 149534722342924) (lf 3490139) (lf 149534722342924) (lf 149534722342924)) (node (lf 135802102669491) (lf 138548129792016) (lf 135802102669491) (lf 135802102669491)) (node (lf 134704738771141) (lf 7822284277342989189172) (lf 134704738771141) (lf 134704738771141)) (node (lf 140203773485231) (lf 9003074076237361938520) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 1288081174635470870) (lf 864770297789153296) (lf 1288081174635470870) (lf 1288081174635470870)) (node (lf 8389107757) (lf 112161460944936) (lf 8389107757) (lf 8389107757)) (node (lf 1558297154291384394) (lf 7305649318299359805448) (lf 1558297154291384394) (lf 1558297154291384394)) (lf 9298262528114529304756))) (node (node (node (lf 1597587) (lf 3162371) (lf 1597587) (lf 1597587)) (node (lf 128105521160357) (lf 954870333990141982) (lf 128105521160357) (lf 128105521160357)) (node (lf 57730333745221) (lf 131955623329876) (lf 57730333745221) (lf 57730333745221)) (node (lf 15906709733) (lf 90169885884436) (lf 15906709733) (lf 15906709733))) (node (node (lf 909820592747806859) (lf 3326265) (lf 909820592747806859) (lf 909820592747806859)) (node (lf 16308953267) (lf 963882476215304259) (lf 16308953267) (lf 16308953267)) (node (lf 1974477) (lf 7084360466799689891884) (lf 1974477) (lf 1974477)) (node (lf 62129722712141) (lf 108862791794726) (lf 62129722712141) (lf 62129722712141))) (node (node (lf 14161207443) (lf 3211625) (lf 14161207443) (lf 14161207443)) (node (lf 1515577) (lf 7527055287578597376016) (lf 1515577) (lf 1515577)) (node (lf 103367511432038939215151174) (lf 9372062981116543303732) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (lf 132507124990184)) (node (node (lf 15033958544) (lf 10603749406) (lf 15033958544) (lf 15033958544)) (node (lf 17114341567) (lf 123156845821996) (lf 17114341567) (lf 17114341567)) (node (lf 8389369933) (lf 134149546344456) (lf 8389369933) (lf 8389369933)) (lf 136905775440087))) (node (node (node (lf 13221568645) (lf 3293449) (lf 13221568645) (lf 13221568645)) (node (lf 8633859947400709554314) (lf 954870334929666092) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 15638143177) (lf 138555109113976) (lf 15638143177) (lf 15638143177)) (node (lf 7449927719) (lf 9002749780780306956310) (lf 7449927719) (lf 7449927719))) (node (node (lf 112711552835717) (lf 3260741) (lf 112711552835717) (lf 112711552835717)) (node (lf 101716973740181) (lf 1144031961552699459) (lf 101716973740181) (lf 101716973740181)) (node (lf 1080987069563076752) (lf 8265096202707324796972) (lf 1080987069563076752) (lf 1080987069563076752)) (node (lf 132507057823917) (lf 127556637229126) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 116560313360516) (lf 3309943) (lf 116560313360516) (lf 116560313360516)) (node (lf 136901614297269) (lf 7822338300747308433424) (lf 136901614297269) (lf 136901614297269)) (node (lf 9076798001593970114710) (lf 9298077853035035983936) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 68727597867093)) (node (node (lf 88255274414894044026257412) (lf 13087719478) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 12953567416) (lf 139649654702126) (lf 12953567416) (lf 12953567416)) (node (lf 8523603999) (lf 134149546344456) (lf 8523603999) (lf 8523603999)) (lf 2039929))) (node (node (node (lf 4764917767) (lf 3440925) (lf 4764917767) (lf 4764917767)) (node (lf 129753983303820) (lf 1008905283517022260) (lf 129753983303820) (lf 129753983303820)) (node (lf 42336231399437) (lf 9150593953745941037086) (lf 42336231399437) (lf 42336231399437)) (node (lf 66528037642313) (lf 101166076067876) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 96216999387275) (lf 3539277) (lf 96216999387275) (lf 96216999387275)) (node (lf 65424767508531) (lf 1144052852273938499) (lf 65424767508531) (lf 65424767508531)) (node (lf 64327403610181) (lf 9371765740242601426990) (lf 64327403610181) (lf 64327403610181)) (node (lf 69826572574823) (lf 118759604551736) (lf 69826572574823) (lf 69826572574823))) (node (node (lf 118209782210711) (lf 3408255) (lf 118209782210711) (lf 118209782210711)) (node (lf 516147) (lf 105563719991326) (lf 516147) (lf 516147)) (node (lf 136903762043093) (lf 9372062998708729348180) (lf 136903762043093) (lf 136903762043093)) (lf 139104664576181)) (node (node (lf 30239724216359) (lf 14228676692) (lf 30239724216359) (lf 30239724216359)) (node (lf 117111747322053) (lf 117659958689846) (lf 117111747322053) (lf 117111747322053)) (node (lf 193520556818520) (lf 101164465455116) (lf 193520556818520) (lf 193520556818520)) (lf 136905641238713)))) (node (node (node (node (lf 1138821) (lf 139104597410012) (lf 1138821) (lf 1138821)) (node (lf 31338833174537) (lf 17046683683) (lf 31338833174537) (lf 31338833174537)) (node (lf 14430052551) (lf 136352864600136) (lf 14430052551) (lf 14430052551)) (node (lf 1925315) (lf 127552879132686) (lf 1925315) (lf 1925315))) (node (node (lf 92918464454789) (lf 3457325) (lf 92918464454789) (lf 92918464454789)) (node (lf 1071961176664260750) (lf 1135012670153392192) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 1827015) (lf 8265060171711282511912) (lf 1827015) (lf 1827015)) (node (lf 9150634525732254580904) (lf 101166210285606) (lf 9150634525732254580904) (lf 9150634525732254580904))) (node (node (lf 9731956873) (lf 3408225) (lf 9731956873) (lf 9731956873)) (node (lf 135802102669479) (lf 8855148803294062952464) (lf 135802102669479) (lf 135802102669479)) (node (lf 134704470204565) (lf 7896107282434980642868) (lf 134704470204565) (lf 134704470204565)) (node (lf 16040911023) (lf 134155988795496) (lf 16040911023) (lf 16040911023))) (node (node (lf 14966579351) (lf 963849490866397200) (lf 14966579351) (lf 14966579351)) (node (lf 4362592303) (lf 131952670539816) (lf 4362592303) (lf 4362592303)) (node (lf 1827027) (lf 6789149491433807593480) (lf 1827027) (lf 1827027)) (lf 69827109511223))) (node (node (node (lf 1409359877) (lf 3227907) (lf 1409359877) (lf 1409359877)) (node (lf 1044928033423917192) (lf 1080971123556745246) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 12101532535098123517960) (lf 123159664394326) (lf 12101532535098123517960) (lf 12101532535098123517960)) (node (lf 16443613413) (lf 9076545763175022510100) (lf 16443613413) (lf 16443613413))) (node (node (lf 1140957189) (lf 3506491) (lf 1140957189) (lf 1140957189)) (node (lf 29140480991253) (lf 1117004870861127756) (lf 29140480991253) (lf 29140480991253)) (node (lf 1646737) (lf 8264952087519248678956) (lf 1646737) (lf 1646737)) (node (lf 68727060930637) (lf 107764488110136) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 5704425491) (lf 3211631) (lf 5704425491) (lf 5704425491)) (node (lf 35737953558569) (lf 9371729694952907980816) (lf 35737953558569) (lf 35737953558569)) (node (lf 119311441649815) (lf 8265096208204882935862) (lf 119311441649815) (lf 119311441649815)) (lf 16443662547)) (node (node (lf 352291) (lf 11543085091) (lf 352291) (lf 352291)) (node (lf 12819226783) (lf 139649520484396) (lf 12819226783) (lf 12819226783)) (node (lf 15101305037) (lf 8560117987306438590472) (lf 15101305037) (lf 15101305037)) (lf 140204310421687))) (node (node (node (lf 11074183301) (lf 3162383) (lf 11074183301) (lf 11074183301)) (node (lf 11068316684945203691532) (lf 1144008871808360492) (lf 11068316684945203691532) (lf 11068316684945203691532)) (node (lf 8560262138234951729288) (lf 6420241643651337650206) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 16040927463) (lf 91269531746326) (lf 16040927463) (lf 16040927463))) (node (node (lf 918828891447050372) (lf 3260743) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 101716973625493) (lf 1135030262339436640) (lf 101716973625493) (lf 101716973625493)) (node (lf 5839151123) (lf 9371909854331165917228) (lf 5839151123) (lf 5839151123)) (node (lf 139104127590605) (lf 129756868477016) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 30238650327047) (lf 3539321) (lf 30238650327047) (lf 30238650327047)) (node (lf 106115288703145) (lf 9298113855443775946768) (lf 106115288703145) (lf 106115288703145)) (node (lf 66526426882133) (lf 8855392028460266979400) (lf 66526426882133) (lf 66526426882133)) (lf 68727329300565)) (node (node (lf 99517145063557) (lf 13087801408) (lf 99517145063557) (lf 99517145063557)) (node (lf 614467) (lf 112162266251316) (lf 614467) (lf 614467)) (node (lf 15101321375) (lf 8559955859918876213260) (lf 15101321375) (lf 15101321375)) (lf 66528440164409))) (node (node (node (lf 10134560903) (lf 3359007) (lf 10134560903) (lf 10134560903)) (node (lf 25841409253391) (lf 1144013272338382900) (lf 25841409253391) (lf 25841409253391)) (node (lf 12249052438445024641036) (lf 9372080983420424912926) (lf 12249052438445024641036) (lf 12249052438445024641036)) (node (lf 136905372803303) (lf 1343524) (lf 136905372803303) (lf 136905372803303))) (node (node (lf 10671497359) (lf 3424597) (lf 10671497359) (lf 10671497359)) (node (lf 30239992635415) (lf 94567664025616) (lf 30239992635415) (lf 30239992635415)) (node (lf 102762974726248130400632900) (lf 8855392014166615818286) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 69826438291503) (lf 134152767569976) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 963870385950048390) (lf 3539327) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 1564851) (lf 117658348077086) (lf 1564851) (lf 1564851)) (node (lf 136904298930389) (lf 9298240000213807661152) (lf 136904298930389) (lf 136904298930389)) (lf 139104933028021)) (node (node (lf 88859811120685952352403462) (lf 14362894422) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 125908377247941) (lf 138550679928886) (lf 125908377247941) (lf 125908377247941)) (node (lf 1843417) (lf 108861046964236) (lf 1843417) (lf 1843417)) (lf 1121531563521933496)))) (node (node (node (node (lf 1138823) (lf 1720444884563509310) (lf 1138823) (lf 1138823)) (node (lf 57728185999397) (lf 878296495940796446) (lf 57728185999397) (lf 57728185999397)) (node (lf 15503777927) (lf 117661435084876) (lf 15503777927) (lf 15503777927)) (node (lf 8929278100447367282850) (lf 101164599672846) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 900799099506311300) (lf 3277107) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 7717953587) (lf 963880277192015907) (lf 7717953587) (lf 7717953587)) (node (lf 1958031) (lf 8855401018067335692328) (lf 1958031) (lf 1958031)) (node (lf 13355938164705535279146) (lf 127554489745446) (lf 13355938164705535279146) (lf 13355938164705535279146))) (node (node (lf 1187981) (lf 3514795) (lf 1187981) (lf 1187981)) (node (lf 105015642742935) (lf 6420241635954756255760) (lf 105015642742935) (lf 105015642742935)) (node (lf 9002984002601856041108) (lf 8265060178308352278580) (lf 9002984002601856041108) (lf 9002984002601856041108)) (lf 1657386792662171752)) (node (node (lf 15100797073) (lf 1080943082922860560) (lf 15100797073) (lf 15100797073)) (node (lf 4228309023) (lf 95669054717996) (lf 4228309023) (lf 4228309023)) (node (lf 1810525) (lf 9002758780282980319240) (lf 1810525) (lf 1810525)) (lf 69826975031351))) (node (node (node (lf 2483134469) (lf 3326211) (lf 2483134469) (lf 2483134469)) (node (lf 3154485291) (lf 1144001175226966046) (lf 3154485291) (lf 3154485291)) (node (lf 14564270279) (lf 139652339056726) (lf 14564270279) (lf 14564270279)) (node (lf 16443547813) (lf 130851816718356) (lf 16443547813) (lf 16443547813))) (node (node (lf 3020005381) (lf 3408193) (lf 3020005381) (lf 3020005381)) (node (lf 64325255864357) (lf 1144026468625399884) (lf 64325255864357) (lf 64325255864357)) (node (lf 16174915785) (lf 9371765739143089799212) (lf 16174915785) (lf 16174915785)) (node (lf 68726792233005) (lf 129754720993336) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 10182981059645083369476) (lf 3408241) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 66524816023605) (lf 9297969740255699828752) (lf 66524816023605) (lf 66524816023605)) (node (lf 135804116164759) (lf 9298167919530025418806) (lf 135804116164759) (lf 135804116164759)) (lf 16309182643)) (node (node (lf 1400995) (lf 11678277678) (lf 1400995) (lf 1400995)) (node (lf 1581121) (lf 109962840309806) (lf 1581121) (lf 1581121)) (node (lf 16980353229) (lf 9002893888271801679880) (lf 16980353229) (lf 16980353229)) (lf 140204310192311))) (node (node (node (lf 1105927) (lf 3408145) (lf 1105927) (lf 1105927)) (node (lf 90673421238057828838834188) (lf 918841538044854318) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 12175328511995280900106) (lf 8264925058224903012382) (lf 12175328511995280900106) (lf 12175328511995280900106)) (node (lf 16577847527) (lf 1228822) (lf 16577847527) (lf 16577847527))) (node (node (lf 17043571204103) (lf 3162443) (lf 17043571204103) (lf 17043571204103)) (node (lf 828761849185206420) (lf 1144046255204073539) (lf 828761849185206420) (lf 828761849185206420)) (node (lf 14295916691) (lf 9371954890327439704108) (lf 14295916691) (lf 14295916691)) (node (lf 9298240007368016167116) (lf 1933420) (lf 9298240007368016167116) (lf 9298240007368016167116))) (node (node (lf 10256777031044682629126) (lf 3391869) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 864792845495992488) (lf 9372026932528314974224) (lf 864792845495992488) (lf 864792845495992488)) (node (lf 53332287332425) (lf 9150548943038434689100) (lf 53332287332425) (lf 53332287332425)) (lf 112434676557187077582258228)) (node (node (lf 125905692565637) (lf 13423370312) (lf 125905692565637) (lf 125905692565637)) (node (lf 1663171) (lf 131953475846196) (lf 1663171) (lf 1663171)) (node (lf 2089183) (lf 90169349013516) (lf 2089183) (lf 2089183)) (lf 13872496543863466033208))) (node (node (node (lf 11208351879) (lf 3490079) (lf 11208351879) (lf 11208351879)) (node (lf 11142112669538808283150) (lf 1008906378532012067) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 13758980293) (lf 8264916056523206393896) (lf 13758980293) (lf 13758980293)) (node (lf 128108608430249) (lf 9002839860469435924516) (lf 128108608430249) (lf 128108608430249))) (node (node (lf 11745222795) (lf 3424599) (lf 11745222795) (lf 11745222795)) (node (lf 93694038668630720082395158) (lf 105562780467216) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 119311307530437) (lf 9150593962542034059310) (lf 119311307530437) (lf 119311307530437)) (node (lf 132507192090799) (lf 118760409858116) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 156136825651220) (lf 9664225296) (lf 156136825651220) (lf 156136825651220)) (node (lf 4362575925) (lf 138549069316126) (lf 4362575925) (lf 4362575925)) (node (lf 1117015867454570696) (lf 76974940848136) (lf 1117015867454570696) (lf 1117015867454570696)) (lf 139104664461525)) (node (node (lf 127005875314855) (lf 15033983072) (lf 127005875314855) (lf 127005875314855)) (node (lf 8412670172896167502018) (lf 116561118134336) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 942183) (lf 129751768203276) (lf 942183) (lf 942183)) (lf 1121530463204868280)))) (node (node (node (node (lf 1204363) (lf 140204243271870) (lf 1204363) (lf 1204363)) (node (lf 101716168335497) (lf 900806791725080606) (lf 101716168335497) (lf 101716168335497)) (node (lf 57729259987013) (lf 138552156323916) (lf 57729259987013) (lf 57729259987013)) (node (lf 7315693605) (lf 6789077440436839301140) (lf 7315693605) (lf 7315693605))) (node (node (lf 900812294115631236) (lf 3424567) (lf 900812294115631236) (lf 900812294115631236)) (node (lf 12282405043) (lf 1144024264971190339) (lf 12282405043) (lf 12282405043)) (node (lf 16040648847) (lf 9298239969427482083368) (lf 16040648847) (lf 16040648847)) (node (lf 16040943787) (lf 7231952430489609371686) (lf 16040943787) (lf 16040943787))) (node (node (lf 3422740499) (lf 3228003) (lf 3422740499) (lf 3422740499)) (node (lf 9076653869361651925142) (lf 9371720687753653223440) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 65426915254343) (lf 9371909858729212428340) (lf 65426915254343) (lf 65426915254343)) (lf 132507192107241)) (node (node (lf 15033680016) (lf 1135014318145765392) (lf 15033680016) (lf 15033680016)) (node (lf 8523341855) (lf 109962706092076) (lf 8523341855) (lf 8523341855)) (node (lf 794717) (lf 108860778528776) (lf 794717) (lf 794717)) (lf 136905775538359))) (node (node (node (lf 4630814725) (lf 3514795) (lf 4630814725) (lf 4630814725)) (node (lf 11611234443) (lf 810742501865848876) (lf 11611234443) (lf 11611234443)) (node (lf 14564270277) (lf 139653010145376) (lf 14564270277) (lf 14564270277)) (node (lf 7986815079) (lf 101165002326036) (lf 7986815079) (lf 7986815079))) (node (node (lf 95117487743115) (lf 3522881) (lf 95117487743115) (lf 95117487743115)) (node (lf 93091568025198314593337380) (lf 1144030866671910996) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 16174915729) (lf 9371846803936382615596) (lf 16174915729) (lf 16174915729)) (node (lf 139104127639757) (lf 118760409858116) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 116558232961156) (lf 3277173) (lf 116558232961156) (lf 116558232961156)) (node (lf 11511308765289750364200) (lf 9371765723749927010320) (lf 11511308765289750364200) (lf 11511308765289750364200)) (node (lf 8191327264458147414166) (lf 9298059838636526469184) (lf 8191327264458147414166) (lf 8191327264458147414166)) (lf 66528306159669)) (node (node (lf 24741763391493) (lf 13087703092) (lf 24741763391493) (lf 24741763391493)) (node (lf 175926223028284) (lf 123156980039726) (lf 175926223028284) (lf 175926223028284)) (node (lf 8523620447) (lf 9002902895471056437256) (lf 8523620447) (lf 8523620447)) (lf 9372063017957968232630))) (node (node (node (lf 4764803079) (lf 3211543) (lf 4764803079) (lf 4764803079)) (node (lf 130303739125901) (lf 918833285130903604) (lf 130303739125901) (lf 130303739125901)) (node (lf 1925323) (lf 9298077834343338311710) (lf 1925323) (lf 1925323)) (node (lf 15503777959) (lf 91270471270436) (lf 15503777959) (lf 15503777959))) (node (node (lf 25840603750407) (lf 3391821) (lf 25840603750407) (lf 25840603750407)) (node (lf 1098979476296204436) (lf 1135043458626453624) (lf 1098979476296204436) (lf 1098979476296204436)) (node (lf 1744981) (lf 8264952088618760306734) (lf 1744981) (lf 1744981)) (node (lf 9298226494919463764140) (lf 7305793459875714990136) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 100615985488019) (lf 3506557) (lf 100615985488019) (lf 100615985488019)) (node (lf 1116998273120764072) (lf 94568603549726) (lf 1116998273120764072) (lf 1116998273120764072)) (node (lf 12691900407449987498068) (lf 8265105231896812109908) (lf 12691900407449987498068) (lf 12691900407449987498068)) (lf 139104933028083)) (node (node (lf 8412490009117514285188) (lf 13691805772) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 46734143692805) (lf 105565330604086) (lf 46734143692805) (lf 46734143692805)) (node (lf 1585320401457348696) (lf 134149814779916) (lf 1585320401457348696) (lf 1585320401457348696)) (lf 136905775554745))) (node (node (node (lf 7305658333200028598407) (lf 3260709) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 11142328850567594819598) (lf 1116992774085738550) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 15906611405) (lf 7379517376979811090472) (lf 15906611405) (lf 15906611405)) (node (lf 128108474212521) (lf 8707745998485074772004) (lf 128108474212521) (lf 128108474212521))) (node (node (lf 11745353871) (lf 3359067) (lf 11745353871) (lf 11745353871)) (node (lf 93696104730989123407757334) (lf 117657408552976) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 117112149942421) (lf 7896026217641687826484) (lf 117112149942421) (lf 117112149942421)) (node (lf 17114734831) (lf 118760544075846) (lf 17114734831) (lf 17114734831))) (node (node (lf 34636696838159) (lf 774708755769425936) (lf 34636696838159) (lf 34636696838159)) (node (lf 4094074925) (lf 98967321215016) (lf 4094074925) (lf 4094074925)) (node (lf 761931) (lf 6125057697579801018376) (lf 761931) (lf 761931)) (lf 9298276040563618513108)) (node (node (lf 8486322024707362447522) (lf 16107724912) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 8412670172895966150788) (lf 136352327729216) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 1990885) (lf 82472901722126) (lf 1990885) (lf 1990885)) (lf 1711436585662906428))))) (node (node (node (node (node (lf 548871) (lf 16980541676) (lf 548871) (lf 548871)) (node (lf 31338833174565) (lf 16912769148) (lf 31338833174565) (lf 31338833174565)) (node (lf 12027736542807803314182) (lf 117661166649416) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 1892547) (lf 107761669537806) (lf 1892547) (lf 1892547))) (node (node (lf 9740205152082650513412) (lf 3375405) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 855780147877691534) (lf 918841539252813888) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 1663175) (lf 8855337967672552390696) (lf 1663175) (lf 1663175)) (node (lf 9150666052579048063176) (lf 129753378816036) (lf 9150666052579048063176) (lf 9150666052579048063176))) (node (node (lf 149534722342920) (lf 3539291) (lf 149534722342920) (lf 149534722342920)) (node (lf 105015777091735) (lf 139647641436176) (lf 105015777091735) (lf 105015777091735)) (node (lf 134705007206597) (lf 8265006135112823734324) (lf 134705007206597) (lf 134705007206597)) (node (lf 16040943791) (lf 129756868477016) (lf 16040943791) (lf 16040943791))) (node (node (lf 1288081174635470862) (lf 918813493921603600) (lf 1288081174635470862) (lf 1288081174635470862)) (node (lf 1024061) (lf 116559507521576) (lf 1024061) (lf 1024061)) (node (lf 1827037) (lf 8560027915313891016712) (lf 1827037) (lf 1827037)) (lf 9298276040562678857908))) (node (node (node (lf 7158066364012550996100) (lf 3187075) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 128104447385737) (lf 963857187447791646) (lf 128104447385737) (lf 128104447385737)) (node (lf 48933166948361) (lf 136353669906516) (lf 48933166948361) (lf 48933166948361)) (node (lf 16443580645) (lf 91269397528596) (lf 16443580645) (lf 16443580645))) (node (node (lf 1155085) (lf 3359035) (lf 1155085) (lf 1155085)) (node (lf 16308920467) (lf 963882483530252364) (lf 16308920467) (lf 16308920467)) (node (lf 1679505) (lf 7379508371979579588652) (lf 1679505) (lf 1679505)) (node (lf 68726792478765) (lf 118758396592166) (lf 68726792478765) (lf 68726792478765))) (node (node (lf 945853788350218387) (lf 3342697) (lf 945853788350218387) (lf 945853788350218387)) (node (lf 35737953558581) (lf 7822203192758487072784) (lf 35737953558581) (lf 35737953558581)) (node (lf 103367511432038939215151126) (lf 9372080995515052818484) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (lf 7986913395)) (node (node (lf 1335331) (lf 13087522846) (lf 1335331) (lf 1335331)) (node (lf 12819292335) (lf 131952938975276) (lf 12819292335) (lf 12819292335)) (node (lf 761933) (lf 1114120) (lf 761933) (lf 761933)) (lf 136905775440055))) (node (node (node (lf 10000375941) (lf 3326217) (lf 10000375941) (lf 10000375941)) (node (lf 1417261) (lf 1008900885470511148) (lf 1417261) (lf 1417261)) (node (lf 14564270217) (lf 139654620758136) (lf 14564270217) (lf 14564270217)) (node (lf 7986798663) (lf 9076536757075279380502) (lf 7986798663) (lf 7986798663))) (node (node (lf 774698310208405636) (lf 3293509) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 134702591025331) (lf 1144031966183538774) (lf 134702591025331) (lf 134702591025331)) (node (lf 1728595) (lf 8855392013067104190508) (lf 1728595) (lf 1728595)) (node (lf 139104396091597) (lf 129755660517446) (lf 139104396091597) (lf 139104396091597))) (node (node (lf 1237015) (lf 3408249) (lf 1237015) (lf 1237015)) (node (lf 106115288719529) (lf 8855355968876922372112) (lf 106115288719529) (lf 106115288719529)) (node (lf 1777753) (lf 8855392024062220468288) (lf 1777753) (lf 1777753)) (lf 68727597867061)) (node (node (lf 99517413531813) (lf 12885426211) (lf 99517413531813) (lf 99517413531813)) (node (lf 1597507) (lf 100067638165556) (lf 1597507) (lf 1597507)) (node (lf 15101321431) (lf 6124985642184786214924) (lf 15101321431) (lf 15101321431)) (lf 66528440393817))) (node (node (node (lf 4765048839) (lf 3473693) (lf 4765048839) (lf 4765048839)) (node (lf 1062944631225090188) (lf 1008913530995081268) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 59928551710733) (lf 9371954882630858309662) (lf 59928551710733) (lf 59928551710733)) (node (lf 66528037642281) (lf 118758262374436) (lf 66528037642281) (lf 66528037642281))) (node (node (lf 87420906365063) (lf 3342675) (lf 87420906365063) (lf 87420906365063)) (node (lf 31339772698647) (lf 1144052856904466556) (lf 31339772698647) (lf 31339772698647)) (node (lf 48933972254741) (lf 7822338317239982850094) (lf 48933972254741) (lf 48933972254741)) (node (lf 62129856897071) (lf 127555697705016) (lf 62129856897071) (lf 62129856897071))) (node (node (lf 819742003734659206) (lf 3441023) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 516139) (lf 109961766567966) (lf 516139) (lf 516139)) (node (lf 123709622509769) (lf 9150593984532266614870) (lf 123709622509769) (lf 123709622509769)) (lf 134706483601589)) (node (node (lf 30239724199943) (lf 14362001443) (lf 30239724199943) (lf 30239724199943)) (node (lf 125907840344261) (lf 123157516910646) (lf 125907840344261) (lf 125907840344261)) (node (lf 193520556802136) (lf 7969876222341210996748) (lf 193520556802136) (lf 193520556802136)) (lf 136905641107641)))) (node (node (node (node (lf 1204357) (lf 2089087) (lf 1204357) (lf 1204357)) (node (lf 57728185999399) (lf 17046986878) (lf 57728185999399) (lf 57728185999399)) (node (lf 127008023060679) (lf 138551887888456) (lf 127008023060679) (lf 127008023060679)) (node (lf 1925283) (lf 134149948997646) (lf 1925283) (lf 1925283))) (node (node (lf 110512261111941) (lf 3359023) (lf 110512261111941) (lf 110512261111941)) (node (lf 1071961176664227982) (lf 1135014321366990912) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 1958087) (lf 8855355982071061905448) (lf 1958087) (lf 1958087)) (node (lf 9150666052579047833768) (lf 107763280150566) (lf 9150666052579047833768) (lf 9150666052579047833768))) (node (node (lf 1187983) (lf 3440993) (lf 1187983) (lf 1187983)) (node (lf 135802102669463) (lf 9150296708473952649232) (lf 135802102669463) (lf 135802102669463)) (node (lf 9003002018649834406084) (lf 9298059832039456702516) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 17114718383) (lf 134156257230956) (lf 17114718383) (lf 17114718383))) (node (node (lf 12819095695) (lf 963877532305375248) (lf 12819095695) (lf 12819095695)) (node (lf 4362592287) (lf 136350717116456) (lf 4362592287) (lf 4362592287)) (node (lf 1827019) (lf 7231871349203642138632) (lf 1827019) (lf 1827019)) (lf 66528440148023))) (node (node (node (lf 2483101701) (lf 3260675) (lf 2483101701) (lf 2483101701)) (node (lf 1044936279962468488) (lf 1116999920575774750) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 13490512069) (lf 131955757547606) (lf 13490512069) (lf 13490512069)) (node (lf 15906676933) (lf 91269397528596) (lf 15906676933) (lf 15906676933))) (node (node (lf 3020038157) (lf 3522875) (lf 3020038157) (lf 3020038157)) (node (lf 64324987412517) (lf 1135019264605519939) (lf 64324987412517) (lf 64324987412517)) (node (lf 1974497) (lf 9297969755648862617644) (lf 1974497) (lf 1974497)) (node (lf 68727060930605) (lf 108863999754296) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 3556941829) (lf 3244399) (lf 3556941829) (lf 3556941829)) (node (lf 66524816023607) (lf 7084360451406527102992) (lf 66524816023607) (lf 66524816023607)) (node (lf 135804250415255) (lf 9371909859828724056118) (lf 135804250415255) (lf 135804250415255)) (lf 16443662515)) (node (node (lf 417827) (lf 11544059948) (lf 417827) (lf 417827)) (node (lf 17114325167) (lf 98967723868206) (lf 17114325167) (lf 17114325167)) (node (lf 16980386013) (lf 9002839845076273135624) (lf 16980386013) (lf 16980386013)) (lf 135805995245751))) (node (node (node (lf 13221666949) (lf 3244303) (lf 13221666949) (lf 13221666949)) (node (lf 11068532865973856059428) (lf 1144021519279570988) (lf 11068532865973856059428) (lf 11068532865973856059428)) (node (lf 1663051) (lf 8264916051025648255006) (lf 1663051) (lf 1663051)) (node (lf 16577798375) (lf 101165136543766) (lf 16577798375) (lf 16577798375))) (node (node (lf 918828891648401540) (lf 3293511) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 134702591025317) (lf 1135030264486920288) (lf 134702591025317) (lf 134702591025317)) (node (lf 102158438002440724053245970) (lf 8855446056262632734764) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 139104127590573) (lf 134154915053656) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 47830836371463) (lf 3187075) (lf 47830836371463) (lf 47830836371463)) (node (lf 136902151184565) (lf 9371900831738748370960) (lf 136902151184565) (lf 136902151184565)) (node (lf 53332287348809) (lf 8855401035659521736776) (lf 53332287348809) (lf 53332287348809)) (lf 68727329300533)) (node (node (lf 125906229469349) (lf 13422362659) (lf 125906229469349) (lf 125906229469349)) (node (lf 680003) (lf 116560312827956) (lf 680003) (lf 680003)) (node (lf 1827031) (lf 8707529812508821061644) (lf 1827031) (lf 1827031)) (lf 66528305946681))) (node (node (node (lf 11208302727) (lf 3408159) (lf 11208302727) (lf 11208302727)) (node (lf 61026049810471) (lf 1144013269854871604) (lf 61026049810471) (lf 61026049810471)) (node (lf 12249124496039062568972) (lf 7379472340983537303592) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 132506789404841) (lf 7231952429390097743908) (lf 132506789404841) (lf 132506789404841))) (node (node (lf 11745239183) (lf 3539285) (lf 11745239183) (lf 11745239183)) (node (lf 65424633258023) (lf 95667175669776) (lf 65424633258023) (lf 65424633258023)) (node (lf 102762089264516544363790356) (lf 9298113871936450363438) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 13503521126143666995246) (lf 108864805060676) (lf 13503521126143666995246) (lf 13503521126143666995246))) (node (node (lf 963870386419851398) (lf 1597475) (lf 963870386419851398) (lf 963870386419851398)) (node (lf 1564843) (lf 123155906297886) (lf 1564843) (lf 1564843)) (node (lf 136903762026697) (lf 9298276029010826690656) (lf 136903762026697) (lf 136903762026697)) (lf 136905641205973)) (node (node (lf 100617059377319) (lf 15033172003) (lf 100617059377319) (lf 100617059377319)) (node (lf 117111747289221) (lf 139650191573046) (lf 117111747289221) (lf 117111747289221)) (node (lf 843877) (lf 8707836057283482812428) (lf 843877) (lf 843877)) (lf 1121531563521802424)))) (node (node (node (node (lf 1204359) (lf 1720444884026638398) (lf 1204359) (lf 1204359)) (node (lf 57727112224777) (lf 878297595452440606) (lf 57727112224777) (lf 57727112224777)) (node (lf 8486466154191170060422) (lf 123158993305676) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 1876069) (lf 118756785979406) (lf 1876069) (lf 1876069))) (node (node (lf 7379454313395251101828) (lf 3424565) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 3691405331) (lf 963880277192015939) (lf 3691405331) (lf 3691405331)) (node (lf 16040681671) (lf 8855446054063609479208) (lf 16040681671) (lf 16040681671)) (node (lf 16040960235) (lf 129753513033766) (lf 16040960235) (lf 16040960235))) (node (node (lf 1187977) (lf 3539297) (lf 1187977) (lf 1187977)) (node (lf 135801968320663) (lf 7527046280379342618640) (lf 135801968320663) (lf 135801968320663)) (node (lf 9003002017000365523092) (lf 8265105214304626065460) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 202317723713644)) (node (node (lf 15101075615) (lf 1080971122617221136) (lf 15101075615) (lf 15101075615)) (node (lf 8523341879) (lf 98967589650476) (lf 8523341879) (lf 8523341879)) (node (lf 6510321749) (lf 91268592222216) (lf 6510321749) (lf 6510321749)) (lf 113038991888536552793096246))) (node (node (node (lf 4630618117) (lf 3416479) (lf 4630618117) (lf 4630618117)) (node (lf 7181033515) (lf 1144021518340046878) (lf 7181033515) (lf 7181033515)) (node (lf 15638012103) (lf 131956428636256) (lf 15638012103) (lf 15638012103)) (node (lf 15369543845) (lf 134150351650836) (lf 15369543845) (lf 15369543845))) (node (node (lf 5167489029) (lf 3440961) (lf 5167489029) (lf 5167489029)) (node (lf 64325255864341) (lf 1008922877850550356) (lf 64325255864341) (lf 64325255864341)) (node (lf 13758963857) (lf 7527136367765052981292) (lf 13758963857) (lf 13758963857)) (node (lf 110016382146554406048989228) (lf 135252279214136) (lf 110016382146554406048989228) (lf 110016382146554406048989228))) (node (node (lf 117110136283283) (lf 3457393) (lf 117110136283283) (lf 117110136283283)) (node (lf 66524279119913) (lf 9371756716550672252944) (lf 66524279119913) (lf 66524279119913)) (node (lf 135804653068487) (lf 9371954895824997842998) (lf 135804653068487) (lf 135804653068487)) (lf 1108019665060905138)) (node (node (lf 1466531) (lf 13087653934) (lf 1466531) (lf 1466531)) (node (lf 1441187619047702584) (lf 112161863598126) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 1135030266232471756) (lf 107761266884616) (lf 1135030266232471756) (lf 1135030266232471756)) (lf 135805189939383))) (node (node (node (lf 1006706695) (lf 3457297) (lf 1006706695) (lf 1006706695)) (node (lf 11068532865973856010252) (lf 1008901984982138926) (lf 11068532865973856010252) (lf 11068532865973856010252)) (node (lf 1679563) (lf 9150395795362336374814) (lf 1679563) (lf 1679563)) (node (lf 16040911015) (lf 101165136543766) (lf 16040911015) (lf 16040911015))) (node (node (lf 25839664226311) (lf 3244363) (lf 25839664226311) (lf 25839664226311)) (node (lf 1098979476296319140) (lf 1144046259834699888) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 16309215443) (lf 9298239971626505338924) (lf 16309215443) (lf 16309215443)) (node (lf 9298240007368016167084) (lf 1949806) (lf 9298240007368016167084) (lf 9298240007368016167084))) (node (node (lf 10256777044239291965458) (lf 3416479) (lf 10256777044239291965458) (lf 10256777044239291965458)) (node (lf 1116998273120780468) (lf 9372062961325334003728) (lf 1116998273120780468) (lf 1116998273120780468)) (node (lf 66526963769429) (lf 8855446073854818779212) (lf 66526963769429) (lf 66526963769429)) (lf 112434528969722038816768052)) (node (node (lf 125906229436549) (lf 13690830883) (lf 125906229436549) (lf 125906229436549)) (node (lf 1728707) (lf 136351522422836) (lf 1728707) (lf 1728707)) (node (lf 1826975) (lf 91268860657676) (lf 1826975) (lf 1826975)) (lf 13872496543862660726840))) (node (node (node (lf 11208417415) (lf 3522847) (lf 11208417415) (lf 11208417415)) (node (lf 11142328850567594852390) (lf 1008906383028650038) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 14832738501) (lf 6715398561528040243240) (lf 14832738501) (lf 14832738501)) (node (lf 136905372803301) (lf 101166076067876) (lf 136905372803301) (lf 136905372803301))) (node (node (lf 96217938911367) (lf 3490135) (lf 96217938911367) (lf 96217938911367)) (node (lf 93696104730989123407855654) (lf 109960827043856) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 134704738771155) (lf 9298167915131978907694) (lf 134704738771155) (lf 134704738771155)) (node (lf 140203907735783) (lf 127556503011396) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 156136825651212) (lf 13087408144) (lf 156136825651212) (lf 156136825651212)) (node (lf 4362575917) (lf 139648580960286) (lf 4362575917) (lf 4362575917)) (node (lf 1117015867454554312) (lf 7305541231908302716936) (lf 1117015867454554312) (lf 1117015867454554312)) (lf 139104664461493)) (node (node (lf 100617059360903) (lf 16107044899) (lf 100617059360903) (lf 100617059360903)) (node (lf 7822338331541218279556) (lf 117660629778496) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 106994141370981130044981282) (lf 135249326424076) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 2072701)))) (node (node (node (node (lf 1335435) (lf 140204243140798) (lf 1335435) (lf 1335435)) (node (lf 128105521160359) (lf 900827138461597726) (lf 128105521160359) (lf 128105521160359)) (node (lf 40136939708425) (lf 139651667968076) (lf 40136939708425) (lf 40136939708425)) (node (lf 7852564549) (lf 9002686729286012026900) (lf 7852564549) (lf 7852564549))) (node (node (lf 1006739467) (lf 3473719) (lf 1006739467) (lf 1006739467)) (node (lf 12148170899) (lf 1144024269602144328) (lf 12148170899) (lf 12148170899)) (node (lf 1071978770662473870) (lf 9372026945722454507560) (lf 1071978770662473870) (lf 1071978770662473870)) (node (lf 1071986469458493610) (lf 8560118003799113007142) (lf 1071986469458493610) (lf 1071986469458493610))) (node (node (lf 5570224147) (lf 3260771) (lf 5570224147) (lf 5570224147)) (node (lf 9076626847213796245654) (lf 6641611572038928285712) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 48934106488855) (lf 8855446060660679245876) (lf 48934106488855) (lf 48934106488855)) (lf 16175194349)) (node (node (lf 15033958558) (lf 1143993478645571600) (lf 15033958558) (lf 15033958558)) (node (lf 12953575607) (lf 112161729380396) (lf 12953575607) (lf 12953575607)) (node (lf 6241820749) (lf 118756383326216) (lf 6241820749) (lf 6241820749)) (lf 140204444672231))) (node (node (node (lf 9463472261) (lf 3547567) (lf 9463472261) (lf 9463472261)) (node (lf 15772000427) (lf 878300894926897196) (lf 15772000427) (lf 15772000427)) (node (lf 15638012101) (lf 136355548954736) (lf 15638012101) (lf 15638012101)) (node (lf 7047274567) (lf 118757188632596) (lf 7047274567) (lf 7047274567))) (node (node (lf 112711552835723) (lf 3547567) (lf 112711552835723) (lf 112711552835723)) (node (lf 93091568025198314593337364) (lf 1008923977362178134) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 15101141137) (lf 7896125292435443646508) (lf 15101141137) (lf 15101141137)) (node (lf 139104127639725) (lf 127556503011396) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 116560313360530) (lf 3309941) (lf 116560313360530) (lf 116560313360530)) (node (lf 11511308769138242388008) (lf 7822284257551779889168) (lf 11511308769138242388008) (lf 11511308769138242388008)) (node (lf 9076798002144061571222) (lf 7822338327135587500096) (lf 9076798002144061571222) (lf 9076798002144061571222)) (lf 68727329415253)) (node (node (lf 88253503491431971867082756) (lf 12214255651) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 175926223028280) (lf 131953073193006) (lf 175926223028280) (lf 175926223028280)) (node (lf 6510338079) (lf 108860778528776) (lf 6510338079) (lf 6510338079)) (lf 9150697582724241866934))) (node (node (node (lf 1543626759) (lf 3277079) (lf 1543626759) (lf 1543626759)) (node (lf 130303739076749) (lf 918841538447507508) (lf 130303739076749) (lf 130303739076749)) (node (lf 1663115) (lf 8265096195010743402526) (lf 1663115) (lf 1663115)) (node (lf 1908841) (lf 6789149506826970382372) (lf 1908841) (lf 1908841))) (node (node (lf 9961448974183116652550) (lf 3440973) (lf 9961448974183116652550) (lf 9961448974183116652550)) (node (lf 1499191) (lf 1144050655733727352) (lf 1499191) (lf 1499191)) (node (lf 64327135158341) (lf 9150395804158429397038) (lf 64327135158341) (lf 64327135158341)) (node (lf 9298240007367613317292) (lf 7969876246530466807864) (lf 9298240007367613317292) (lf 9298240007367613317292))) (node (node (lf 118208171532435) (lf 3539325) (lf 118208171532435) (lf 118208171532435)) (node (lf 516157) (lf 95668115193886) (lf 516157) (lf 516157)) (node (lf 12691900407449987481672) (lf 8855446078252865290324) (lf 12691900407449987481672) (lf 12691900407449987481672)) (lf 136905641320661)) (node (node (lf 8412526037914533249156) (lf 14227767331) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 97926681079912863791333380) (lf 109963377180726) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1585320401457348696) (lf 135249326424076) (lf 1585320401457348696) (lf 1585320401457348696)) (lf 136905775456473))) (node (node (node (lf 1122313) (lf 3309861) (lf 1122313) (lf 1122313)) (node (lf 96218744414351) (lf 1135014320695902262) (lf 96218744414351) (lf 96218744414351)) (node (lf 15906480269) (lf 8264961092519480180776) (lf 15906480269) (lf 15906480269)) (node (lf 136905372803273) (lf 107763145932836) (lf 136905372803273) (lf 136905372803273))) (node (node (lf 6420178585566483398790) (lf 3391835) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 93696104730988573316399126) (lf 123154966773776) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 121510599237829) (lf 8264961099116549947444) (lf 121510599237829) (lf 121510599237829)) (node (lf 140203907735727) (lf 129755660517446) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 52228882882575) (lf 774698305241579536) (lf 52228882882575) (lf 52228882882575)) (node (lf 499765) (lf 100066832859176) (lf 499765) (lf 499765)) (node (lf 778323) (lf 90169080578056) (lf 778323) (lf 778323)) (lf 9298276040563618513076)) (node (node (lf 8486285992611741450374) (lf 16644333688) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 1630279) (lf 138551351017536) (lf 1630279) (lf 1630279)) (node (lf 1876163) (lf 90169483231246) (lf 1876163) (lf 1876163)) (lf 1711436585126035516))))))
set_option maxRecDepth 524288 in
private def p31281 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x195c30a4b35843a195c03781fe96633f0c59a874516613f0e3a3874b16993f0611d828691db252c4764fbf808a0fea7dec64d0d1125560d48f75038920de4aa88371f7724342f0494986f20eea41cc83912910f7e1e483de9193253c4644fb9835207027dbc66515ed3ed639685929f6708ec05180fe9f631de44044faf824204f2067c5d907622082065c0cb001a033a7b6cf6d0bc13eb62e887b5103d3eae1d28799103d381e1c68e069f531dd43b186149f4b1e2c4084f8b870a1ad43ff4f798bc63db61de8f279226245445d457d874a172c40f86550b5e202c34b813e88e7172c728446f88de15f42394e918b4a1ab47934e51874a2082704c5271eee21c26fec5e109d205d25bfc5b51015051622e85d50e0620841b7869e827f2024405872b0c5a185204ec13f001e051204dc09d0016026a415c4d9092214f2414c009105620a2283c5e3062b205c169cf1b12150a0e1d7882284ff18a41fa405783660c2c10f820080ab0eac40e4005800a37f2003c4fb0a0e164a002c05b00ba0014748800500ba015c70480550202062413f800701020a0c18a831106e509fe051827f01fd0a0e5bf8df9031209fc14181ef1f490016002805b00ae0b4a708c2a506e510de1e984370ca2105a706c29d0635381e1bd83bc8a6718f44514083824205b2002c65d07a6001c041810100ae015424880051c0e10bc20b8487091a14cc2c985eb17be05940ce400580ae124432e83d30102020c02a8e0d1f0e0c5c7088e51000a105a728c48d090e040429981650b2617ac0ce4e0d80ae020c040865d09220f4c02a8e0d082e12840028e11062e001c0588be09c1b020c0408007081a2f7c0f78b82800f001c6fec05900ba015c6fe443587a23832003c05b00ba001c21a8e909c1f13442c94435800e0b7c080805d00ae10d470480551bf138361fe84a107f510d6003805d00ae382416f8055031209fc1418fa4800f016c02b8055000e0b7c21a400780b6015c00382d29c1716c42c9400780aa1974003808300ae12441e980a71c0e10bc20b8487091a14cc2c98477180621ec0598b9d1bff08ec1304833906624fa492c487091a14cc2c9487b8c6e01441fc400785be016402e8007124a394402c805b00ae01547c3887a9bf724244634925800e0b7c080805d00ae01546fc89251c1137e60c48167003a03fa492c2df000e015402b805b086921ee2488dfa8c7b254443d44359f0e0b4e2488e02800f3e2c080805900b6017402b80551bfa001c70481890335001e2488e030cba123424383d3000e105c29985930bd606920a0c4e71809001e25481a4800b001c0028001086a10dc7058e0d0c3218f47b687cb016619ac492882b10f6230c0e083e11bfe137427384e51bf2383c090804d05a6050247dc93111f521b67bc886c9f17020c0808f8b0162067425184a918050b2e16586350e5e1e127c7cf8f10d93e9e370828c9f4b3e6c1b9484190da21047d1c90b0bc537f672884911bf93e2e04080af032e0e847c58083014e016402d80b11f462e746018b83181208ec7a5859d1eaa0dcc5e586a10d961b4c148837f1816303c3ff895312aa210441b8899121a24d417f85e51eda1c6a7d1c3a100ba015c7d18e090942123c7c98b9e9edb1f2c31e8f6c9f4701640c48e549f43080c32b865b10453e7e32d82009f3b06cc1014f9b8246059a7ccc12102cd3e5e07e828c9f1f258c4854f8d839209827c5c083072a0e4c7c68b5f072e0e240588f891f153e3604183931f1a02c47c74f8d80aa015c02e8059010602bc1cb838901623e2c2ec870f01fa208c6fe8f8d1c113e5607e8f9384760a327c8c5b10a213e3e5db84a117693e36146853907a6196420b823b09422e7a7c5cc110942307a7c4c5d50e1e20827c3c1b30cba080a425c94310953e1662383531725216e498885a9257250c4954f8392a2230a7c0c65d040123c64b188f09eff218c486488992ae22227bec5e30ffe3dee792890c9ef3258c4a948f7922a23da7bbc83911e93dd6463890910fd3dce2da84849ee3225c4a588649edf08ec7a54f6d800e000430c83df0cd6230c4a889249ed71d1c1c087fc92c3258438b4f69912e252c4ac4f6784760a227b2c64f0d0d1a4611d86d10396098a347c68f0bf21a427b1c26106e606e414882bc9ec320f44ae4f5f814e1a847aa4f5d8caa1eea4b0c96112c624ca49bc717107720ec49b4f3d87063cf27adcf1b12a53d667928f4f86fe3d3a7abc1b5036e0dca7aac23b04c92206440894f11813d4e369880c9ea3199c38c4f4f8b521d1c3fe4f3187163cc27a6c8b510c7255c43148839e6a0ee2413c827110608e27a5c1c704c13d261ea83d70b253d1e2a684c909e13d1626485269e870b0c79c4f4182521ce42894f3f8d5e094a79ec5a90d5e1ffa79dc29d1e7308ec1b94f378b5205d279acf2511693cce3c78f3185260be2797c5a90ff93cb64a788809e5725b445ec3b9107f20fc45e4919904e24642fb48939272224a447c963111d3ca626885129e4f1c5c3ff89351e4b255c4aa4f23871e0ef40c38f2191663c7e4b1886c9e3b25ac43ac91510e93c6e4b189609e33029c1324f17877a3c564b0896311653c4e1bc83bd015e22ec0bb883d907a21a21e0c0af02ee0414431895710a90efe1e0835f077d3c462ce837902e9179e2df838f030917962f385790bc9) (ReplayFast.packedGroup 6 0x40de14e83a7063940d62c3853ea06718ac0ee500f89a2403a19fc533067d40c631b81de9097212c4164fe98b9e14ea7d2c04301250a1614286571f392476142891c8a070ea418e44f98a0613e2480c06512013e863ae86149f3f0e7c1e24f838bc222ac4864f3f853a0b52798c2430c29399622b845f0191080e1018e468a1b14341fe4e478bae06426fecc3f0aa230ba6fcc5db033d1c7632686250e3a1a2259ac3ab06e5258e2ed819c8abf01b4049403b8abe00ea4abc55115f9253e09b8126909f175c1d4819081bf213c06f494b808a18a41fc4943853a0b5a49cc22100de025a48fc91f1cc9213e427882c91973e0c20444079196101a414c09f105124c60388912925317640c8445b88b60292491c2e705d2391a490c551180d247e734820f1cb9247632b81fe90b7216c00449158cba105a489c651082d24262ce8dfc8a133d24284475983521d621e0c3830781241e1c28fe8920b01cc6fc490383663e8247fc3851e7d11ee1e8847a824301dc09045ef80c617ba422c3cb108915f62be847291fb17047d241c5835207120dfc1a9037d070e0d481c287c70f241f148bf864e3cc20f6c1ab03d910261e5840888170f2c205403b884a00ea034c8bf00d121de45f887690d722fc4354859917e2162456c9151159238e48a8912916324544714835916220d2452c8b1114921464588850910b24244424831921220c2467c909119d238649c88e091a724e446948579272215a468c94b11a1225e4a588969157255c455482f92ae20ba46ec95711b91a564b1869491ab258c46a489992c6226214dc931053522a64a188a88473250c11c4895929e2252412c94f10491a5649486948bef248c2fb48e7924217da46dc91f0bed236648e85f68b0b241c2c248d79206161246ac8fd0b0922b64828584915723fc2c244cf91ce133a22ac8db08a922a646b8454912b235422a488591b211521b5c8ad06d5210e455836a905f22a41b5429b912a0a6a11cc885047101a64218068801320bc004482d905a0022412c825001120c64188008906b20d400442038366080a0f0c1b103c118760d98b34838318740e0427f87a209fa122c1b5048907fe0d981fe83fb06cc0fe41df8362077a0edc1b103b507760d881dc83f706cc0fd43f787a20fda1fec3d107f9105e1e98416855306dc15444db87ae136a797c3871e5d0fe61e883f887eb0f441fa492d80ee3e7a141c5d50505196632c892c80af01dc02b4fad87563eb27c3c07b1f0d21ee1e8887a9ea716d47a9447b88f60fe2817c37106de0c6a816c50b1f5d3fd61878ff4a05716141b5902b1209400604f80de807700ec80048338c5e20ca79dc3a71e7521a6434836b205724544564121824240aa493c06f043a249a815c31702d940a632a86970c293e7e0d983171f3d232e41488caa04f16442a2502583660c3432d81fc924f06cc4935011921a23ae4ab88eaa0030f2430c9000a0133d341db490187962402284cfb50b26049426d44fd8a1213f21f0c3c907c107ae0d581ea9fbb01dc0d983171fb9254607a80269203147c20448f58a4a161447a894b1201249e32d9008908f249c42342838e1e0a0a29bc537202113e627c85928937126c2c9492d87a601e429c841692371bbc2fb892d12a2246a811c5b10a25141e2de8506a0431554613501f873e0c7280ec4570b2521364a7884c925f250c497501b80820262453c963114e0daa80cc6250d2e1c7436c4f8183663e0228cc0410125145628a85890a310fee1e883fa8b1f16442c7853aa02f00fc0888092a02700fc08880948113110c04445f3861e05b22f7c5f30bde0b9c0f548f98b2214ea419c3d10096404a3cbc8cf10661e5a461c30f06b51ade1ae835b07520b1616283728abf230c273895111f2157a349c6930d6d405639987baa02712041fc50118a62164a807c5cf0b25403602380c8a0171e6430a49458e5e0dca463c5d5104520ce4848944840306cc100408b9066231a044c6290d1900060448001011540261868200a00f218c437500584860dca02bc65300ad191e0238fae8a3b0f2c323851d08113e0e7c188ca9f7f182c38845438792187c27283e0880b0f2c202443387a610cc7df45418a8216342a1500389a214fa800c4e707c13ffe2bb840d0ae53ff60188086908b191c291840886432424422431f863e0db41904ffb80e20262427c943109d3fe6007800b02cd3fde00581689feb1cac3ee87be90bf24c442f4ff38f421e8c0b54ff18b7a0e7440a8fef9e3a06127f6c5cf081a14ea7c0c07b1f013fae2ea86fd10353e261d78f888f0f161c0b7c3ab103d05ae0b7801702d507660d8804903b11e061c785bf1ed91b7e090813a8db71e1c2fe87808bf71b7c2fd86da9fd316940598f8b0d6a094c7f3c95b111b24e444641e18c6e078227ec4fd0b25028605080c69fcb1cac3bf430986120c141b9420387520eb41014fe3874e0c627f0c5f90bf61c42493c8b1124d07060d48035049607023e0c0a101fd1ef63de86050f813f7e0d98fdd8cb6080a7edc3a11f253f664b688af86d622fc4574fd785f2259c44ec94b11393f563c7878b17dd3f4e1318269047a03227e8c0a101913f3e26987369f9b232c49dc95112753f2e0da823d004d101e1e584068eb318840e287591f9321f449ec93112793f1e14e83729f8b013c09e4fc38366)) (q (ReplayFast.packedGroup 6 0x6143c481470a7d46b62cc85e2a2b7169c8ad51ab8b4e0eec7a6915a906721ec4198260a3530e7440a50a3870e16a44318f2502ea428c7974fe383de3f8a83dc5c120f505be2e5816ea34f168c89451a58b8a3c7c78d818505d6205280ec5a72039468e1d680fd032146862de85e0a33f16ec8cec59d0bc1466e37f80ce909f05944274e099c120612177cf1b10260bbc4535199865a0efa09ac09f006604d28cbc5bf0bc6141c48586e11e3e3f6c0688186a32b17848c9c2d310293d162a48f44a0c30e9c83051918bb20ec440f518f8eda201a8c6c6fd019d462e1b89189838e098a845d08b05ad461e1a881c72116429a8c2c37b2109460e2d48176a3031c243cf881aa2ff05dc8bec86b12be1ffa8bdc0751fbd45e63698b7ea2df1c0c30a50419082061a80ec0b102ed402e1d786ff103924a63cf900a86cb0ec449442fd88ae11dc2c942fb85fa0d9417d494b887245ba286c04f0a1910ce29985cf087618a4219894b0b62134480e44318c5210c4820807b07f6244c8bbc5b108ae403a041c06d01050f7e31183dea2eb030c36a43df807a0f7a7dcc03d0c463ee28b9c6cb01910f7e1ef8f751f71458621f9160a05704cc578442f8c320f7a0bfc42f22c105f60be817f205545c608a8484a2df044c01f8096a2db17140c3516b8b520e1c3ff485b9e420eea32ec07b0cb904d642d8134a2d31e8429d50918b8a424210fc7e5043e1a228b3c0b9162900ae02786de800300ac0004fc38d2e3f0a8b2c3d107a611328b0c62f22c1458e0e88260a2c311e41fc432192aa0f7a000c87f06420002896c5bf2259457e1c783baa2bb02441164fb18b663ec28adc0b902ed45661eb83d30a79455e2e987a902ca14fa8aac38b05ea454e1dd9151913a22da8a7c1b503660a1a8a6c1390ee614528a5c15f02c6009a8a4c5bd0b3a22aa8a3c5410a8a13442bb514589a2158c288514384820a328a0c6c30d72185289fc7650eee185289ec5bd20ee44ee16985e0a27318142fc8782a26f16748945077872e41da89ac59d225244ce7bf85e0a26316748948f7f0bc544be2f2810510b3216448b512d830e095e7c785e084a3095c1b18250a2573c6c78f839d2202061c37080d1093d409e2e79027093d3fc626885cf081a158c7f6853d0f12051c7f85129870602bc0bb51279d5a3ac42138d98a24b1dac404512386ee4382890c65f0fe1447e387828a851f1e842e8881e85170a3c1b7828aa23b03bc380828c9fd71e847f5511b8f420a0a7c5c599106e3e2a88cc1ef063d445e37f9112a22b1e2418d5113875e2082888cf151029443e2d7880aa21b196c0fe510b8b363daa884c235120d049e26c8126a20f01d40fd5105846a1ac405c8252a2071ba4880c39d0b8a205a87fc6671da543f633387d8a1f7174472850f986fa06ec19b82c0a1ef117c05250a38252428a7dfc6051f7d43d62d287fe9fb31e341498fd9102943ce0f881f706b143c60688fa6a1df229c443824ea1db175472850eb9cda3b540edc63103b543a63d1881ea1cf11c42c085dca1cb1ba440950e38b2e155c2ee50778b7a41da870c23504a5437e35a85a5100143762d28f8aa1b713242a68526a1b31db440450d783ee3f8a86ac83111cd434e36286bb0c2942be2e090aea1a30e4440a509587021d443fe493592c21c5c2c09095126942ce2d785cb0756202c40f88210d7e42ca865c0c12195433e11d80ef0e1e0ebc14643b986660ee2866c6e9102d432e05e8026a1930a7416c50c791061ff2862c5c520f1430e79a87fea18316bc404506ba0d611aa85fc6670fad42f60f182f6a177227443850b98b5e427285bc65703f942d637f83af051201d4146507d8f1a205483e87d2a167195409f50b184123a52477c86b11dd253641f894ca15f1e2c40a50ad84c218c40ef50ab8cce1c6a786c6671e1942a61c385a90d421ffa853c1c705ad4296268853ca1471ce416c50a183ca0bda84fc6e912c14276364880aa1371b2c0618264a1331e3417c509781de3f6a4b0c961102d425646e847090870a4c0f28843112609da849c5510bc942461ce88151e3a061a847c6a108e142364b28f251ed5422e1b88262a1131344287508786de098a842c5a10e8a1ff2841c58108e142063a28f2ea0ff3d6c3fe507d9072259a27bc4f70b2541ee3ca8814a0f30e5c83bc78d102941d614988a6855f0abc12a506da0da11ba839c49b08d541c6836846c8b3f0df42cf80b902f304cc0bc506f81d60a32836c8e110cd23de47b896aa0d722c44ae50698c6a076a782c7451e09419e4ad88e108e141961ec846aa0c7098411f86d48c1718b43bf860b0da90c760a38789063941860f782869263041442b88728a6710ec4984285a0920ad4299408780ea0a12000c001010d417e3158688923b1c847de463780ea2472295c6370a5541761b9872f0551416e0ff8f3b0401416603b830b0401415e4798524a0ab012c1fb50538c6e01441fe5051848a0dca827c69d0489000600280008a5701441fd4529890e14ac294859288f718a421f804b08f54136238849b91c2235a24cc4990935412615a9048a097188c1ef50498c42070a823c4590d3d411614e831c8a6714cc19e50438fd21114347504188620fe232ec65d03fd40fe223903c9093209442480baa07b045c04d41eb80c60b9c0f5503b822e025281cc63503bd) (ReplayFast.packedGroup 6 0x4c2e384913ea6131ddc3678806a60f00540fd53058d921c9297fc0b102e54bd61c3901ca5cf1e3476d520d870e3cda901d203241a0e8c97852b189ae1e6c3b09218a423434c90886149fdf0e742e28fef2201483690192f125624b9c1e2834d0682040490686572575483611d8201240a006c97a920d0d2e477a973d2e725e14bd6005801503a6098c13086d101914ade1ce92b6a5cf4ac411d92caa5634ac497a92ff17f20d341a0910725a62ef49738e12a5ff4ac497f8bf8a3d701b48f55291870e4a4297fd2f506820d3497f517f870e16a48bf530383ca362a980c95f10014bfe5c58bbd23ce2f9a12dc25b06e54bf60f28be6a5f749fc6d35173a2e6098297cc9531e3641ea97bc03f01254bd695883c517f14bce9168e46a5e304040ce52ef8b0e162c24f52ed88ae127a701cd8b1c06040c6eb52eb8c9e208a7d9cfb30f820992974d1770f794b9e06c8b6e80eb196c03a81fea5cb1a247de864f10394b8e09482d4a5c3199438c52df89b6164a96ec4e9026945be2ea918122de208296dc5c3073a41ec0a88feea5730e6495c52d9873642ba164c2c906e54b5e2278470a5ab3a846cb82131cc54b4e0fd910700ee391a968c6e110414b3e036816ca59b19547df87baa4074ac45fc470b8e1641649018364a59703f414352c980e63eca95bc23b050e3d9c06886e1256e45b2963d0b7221a2072962c06d00d60642961c06d0abe003c0b652c180de080295fc01501914af64318172a57703f47ed52b98dd247f495bcf1d22014ad63c68812a5671e243708812a5630ed494952af8f464642956d14b23454aae8e5895ea553139477051e59b4e479474d52a78b824332952cff90abd4a8e11d8f96a5430eb479c51b98d8a46e27cbc3ad1f2d4a7e1b882d4a53b01ac723529ba04a42dc7c381fb220e4a6603b9026a52f002c0fd5295a21a3e1c0fd80770a814a4e08081a4a5233cdc797920982524822947cbe7065a2e2a946c0851811021e2ec83b1010d326664c8d34a51712ac04d528986e20b6a943c37b0ff948c69188c38a50b313c8fe8ca0a50740748948cc09f2f1c047cb4c5f989e469c62f52818d92463a93fcde10206384a872c78d21c949f61378812a4f7071c13452798ee2073c16e52778d9609a293ac24324210bb606c82eca4e748cc80e4d5f9e9204fa385c3af0e160a2432d91da9207333c8d38d5e810f240c04391daa49b1bf492646c78d8e2dfa938c3792039326664c81e519ed49be370926d8f12476a935d01d1ab149a634287f499a33344658526787b611ba18ed1a9063a0612932c52b24c716242c88484a4c306dc90752578722495a878d10121e245b2909c70f2425497e1b682d4a4bb0344723525b847e0dca92cc1d30ee20b5a176cf1f111e0bb44534cd199a2431462751fd8b8a47f2177c2ef04ed495e4a9895f24ab469445e51218f124482929c7a3244549468e08ca0849f1abc11a824ea49f074c3b882dca49b1754410524ba38a3282924d1c5196148b607c922ca48f16a43ff52458522229a137c36904de0bda4a8c399030d03ee07d8950a4870a7c79c40f78b520e1c91f817481e303dc078524181b20e648e8523f9ec23cba891d123247b2234433523ba03a33a291cc3e5228948de03b81fea46b1ce43ea52339e9a0ef2790cf21077948c619c8b8aa45f1a5c131522d81e6009a481cfdd120601d41b2522b8ad646d2043c087120601dc0c8522983ca3a32913c047027948960539182a447175440f52219ad64704668521f86e23cc290ecc2d02a22dba90dc37105ad03c60788026a4330a8439b521785ae0b6402681dc9597291c524861495932b245658614a42b1abc6605213875e3e52908c45d0d3d483e14f8026a41b3ce47ab82a10c290bb613a82ed030145f61c285a922fa4712905c8632389482639c82daa3af1ecc8eb520780920b6a902c28924060a32798cf571e620dca901c075040148067a683bea3ff0a841b951fd81b2061a8fdd01d1aa547e667a80d918c9099e13382daa3ef0dcc7ab823f0c2947d603b8902a3e73d247e551f180960ff28f7c01d02d91cc63988614a3db03440a38e46a3d701ac1b251e9911e09da8f3c1e51d35479603781fa9e8708ec7a18260a3c70da413b51e1814609128efc26323bb0b0c1b951db8bb20ec441151d98e1618528ebc7ad0c2947563708718a37b1ad48de51d3816604128e1c23f208d15be2b791c2a3a3170c0c351cf90c640728e6c37b21ba241c4af8367239720fc1de51c987520dca8e3c1510b86061287ac6ad21e947162d4912887cf0f9c31c51c387ca14528e0cf3d0b523d8489451bf8c2a1e740fc831a84cf0dc4133479d8f3a1e9c30a51bd8166094a8ddc6f30df21852281c29d0a0546e60e991b78476098a8dac40d0a8146ce37a86fb0c29427e1cd909ea0fb0e5c83e4141884e050201dc425007543361cd90cc9e8b16ec7a2421f8ca6087a732c0471cc924862ad8920899f0f3c267429b835e0a6a413c1ad104d08e60d6823891530f344544455879a1152442c3cd110922561e68894a3630e0c8ad51a98b8a46a283dc39720f5460e1c39182a30317548c0494b80e2252a825c03d209542562d09094a1bf0e1486f484580ca21128d1c5d723451436319850c922b01ec48a41e180a20782814c3a51ca240a440f51af873a3c7c78d85c52352))) (q (q (ReplayFast.packedGroup 6 0x2860509292843f1e3c86d40a1a4060284080821f101216d4947421fa4064b44874834d069e028461b82cf0eee4ccc61c93310cce4cd410f931aa66b4cc433381010136112476953338202028490180cb08fe2dfa10fc21f1da54cc69038c74a65f21cc406532d9f5e33da995c2d9009a0b5a994c04104514c2e2698592a34b0e5c8d28860a5db17141ce8184a5d31de42d9880ca5a70e748d2516d873a45b2968c0a10d8e480c080928f8196291c6f0528d8b6212142c885169aaf1ad46ab4fa784663e9a941d2ed0942196293ed28f17f14946315862705b94726334871a814304048e480a1068206920f4c0fd03d1407e5c58c1709424a32050c0a1252532c637080d1051507a6380828a814304048e483c3069a07a40ce901f187647241a683c3020207a49018ba519620284903c0af1bc102860508047240d32c69018cb11749435e0b090d68daf18b436b524d83ae0b72924d113103a174432d87be851306d40d98288a3f311748074cf785aa33dc0ee51ed83e618528f4c1f3051547268749292a37f1e5440c51a7853a1dc43b091bea22b1c1c3868614a1d34c540f450d589a2158c2d883e50a1d413e0b0815d004d407e1b88e0f81fa468c6efcc9100ee0a1a6b8c3970b8a46a417881849a6335c41cb8d3299631ce478e4c9199220a32050c0a1018e0054120914319230a1c32b8200991b16c47074a47815e02c466040a38146413a483cf1b187242bc61642e381a2291a0f4d293120e07a47d8810124060d341a0819d177a324404380cf191a1b841714ca18d42201a64dc5b516fe1af499142e3846a2f9c5c582e3072607948f44c91a40607a4192834d069e241c7d88bbd020206741e1834105da2e9461e8c3917ce2e2c11a878d03ca0b8c447889923da09d2483c1e9240604040ce8907076206941a68341258e32346488235193634d492480af10ce223447f918d1a61326e1d892c71d3607945c54c9990c644a2648d18d149132366508cb123ce31d2483c10103d2067490181a5069a0d3c1a08ddf203e30e476c8bbd21aa32643a28be7046a241c0f28c9b191a32443c692e91db5407e90181e9020206740d2834d0682377c39c901f21ab07a41a6834107464b4c74d501f9e3a32626efc3a3194232c463a92d323cd37661bb83bc9ba3173c9764d938d0a0252554caa91556009a18ec5c5073a3c7c78d831c9ac70eac8744cf785aa18d416c4cd58f121512668c3a90635319e14e91c894af078c1144935849220ba439c2d70c62485a0f4c1e925250b862d3893483d3480c4398bbd03d20b847d8880710121a842ca85b514ae333c66089352626335249ac0b1126921ce0f482e11f62201c36386a1177a21cc52bc383015e08d452b8c63a47a094a177c39b111e0bba62fc391077907a661d8bbd18be0b8443980af046a319c14e8c6283cf07a40f390d498bf317c61d4c6387060b5c16c81b90252318a62fcbbd05c20e1c43980af046a4714433888d049a06e416b836d053a317a662c3931e36226493e88a698cf08d40578383238a2184433888d049a23fc0dc8d3105ae0e4c9224c658aca3ca2631d30102e1317e1c38873015e08d48e2886110ce223412681b905ae0a44453924d05d931562e98190949333dc9288cf285c30b8494949039e6a3cba170c2e112060e947ab89f514910b86481930f05c1313e332871a94b30e1486f8fe72379291e2e981650321240e43987391e3a30ea439d20317490bb61c9839b1a6d0b8e4438861070602bc52b82530d422dfa13dc3991e3e223c0c3827b0b724b42170c873148e08d43bc876d2406364c17082e3053a0e7c1768c6718be318c43086e91e36223c13b881303c64452176c0d905da358c2d183c085db47f443788632572240a171cd9305c631946338c5f18c631644308f1b21c90b8e11a838305da21848d389032572358a170c6c7078a0e7c08080cb1b2608d41c180af1bb20b8c52b8861111e09d41768c5905c2229a176cf1f05da47f469b4a578706469c8fd42e39b2603648fc8c6718b2317c3c68861114e0b841718dd71bbe3f746e84a4790e61de43b68a5714b233ac5238a499cd243b2523d1a710c23c6c78f8cf518aa33e42e2839d030a051c8d487890f1a338414e901e90e71ddc3b28779240629245238c4f1942331406c83990b46334466792b919aa0e94985818710de21cc43188930baa0e9441090290dc22dfc13d836325054c2e2dc8e69104133466c692031942313c1cc876d078a0e7c66852858cb61eea91fc83d12d53c7691f91c499a333549428f1d19a14c0691e824c842b085474a52eb90d64c02925ccf7247e492a6c9c3990736319a6c6c3a5249935f66c68d7d042a364a95fc867111a094287bd0f7229547ce2ec8f48a16319349754e098f1e13242e18e08926b0e6c37489349cd31c0c9854e5da5ee00fc95f4d7f9afe39a48588da09aff35fc10882171cb906360c6816102ba47ca993d0b71d3547b68f682faa5c706e4971406b80d601bc14353258bae3d22991d191019e176432a8d5ea46348c45fc5321878a0e8c0ce5087a10e0f12872c39321c94c7e24a8364a63b405c98d529d8abe4a74049531b9b4e3a6c1048e6ca6330b0c12d4d7f9afe082c6c5531787fa414c0258260a62b0e841e25313874a0f12988d2f1261f0e8c1e2530d8baa208440f870323ad) (ReplayFast.packedGroup 6 0x46f2566c3a104760dcc7ab8cf90d223d4c39787830d222b3215dc23b01420aec5678d211a2a0e1c97a886b12be43d49b34acf85760e841bf8acf10c2347c8df8d3117ce0e5c14991bc959f0dfc8ad4a658ad6131215dc23b01420aec6908a6714ca4d0c78d91bf159e33fc130907b0392345c8d180fd21ed2b3e05f80c514ca299c8df8cff20f64ab468b42bb8d2208ec15d8a7b014e09840d88acd26a60dfc49b8f371ac12b364fa8d6894f7460c61d4a778dc2204215dc865112e0dfc11d8a770e9234c45f3829314f624dc15d82bf1ac21d2c6b74a7b87420f14435895f0d2229ec3509247159a2b3c6b44a7b874208ec8db821b259529de435895f0d2202846ae8397237e34b453b8a7b1ad316c42eb80fd08ae3f6c98591149abb21ac4af88611e364dfc7aa91b71ad2031405f81b1256647ec696907b1aba1d4461d4d5d956e4ab46ae4d2d9a6a425469652b386a60e840f7911925663d9a9bfc86b12be0dfc3509247187547ee435895f1e5e30ea8dfc23b01fa41826b4c5b11eaa46dc06280bf036203f4435895f10c23c6c1d08fdb0dc2205c2dc85c103221b7c6b48f2f0e7231946164d69959e452c6b44d6786fe4d4c8fd415b8b8246fa0abcd6725e1000e0ad800302ad49ce1bc9272a6fb125439252539e6e3cbc0949252a6f7218c9a95377a6a63d8484a536b877a3d349a9496d870e25944b688bd949222f2987c1b1036608aa935c4951c8d359e6b39292a47f0e8c1ac83c4a24b0d241e24f718b6644926b3cb8b01422f4c0b8874907464dac67c8d31187a2ef4987917906a6359c364880b100e16cc39c837f17ce305c6118293203a35ae0998f709acf0dfc61b8be71872305c872923f203935660e480c504d10b8e6b58d5924d602c443088671e36215c953810505c6359a7b9c5d70b6a115c2c98f491ea61b4c26a84fb26ee3dca9b5c0a126d62f4a9bcc03f01914dde06280bf209e4bca9bac5f90e214db69b68c2ca6e715948015371814e09829b7c95310c20dfc79b82b11e5d4db68bb8c1685770dfc2d482bb1e6d33166628952a6d71d241d183c5064a0d4c61e837f18722f9c1498bbd26d6254c7a78c3aa6d71e34662535fa6be22ca9b4c391269b0cd41dd533b85e646a299cc8b31e3642ba85ec78d217905c60b88ba499e716d4679417182e24a4a85ec39706560a4c2e291a921223f644b380d10466227485e82869f431cac3dd4171820205c40ce42818d42202a0b8c101050205c47d0923b8196481a8add01d182d3e865bf86cd0d7a16d440483a11eae175c07e84571e923ed430a911523d22e2a68fc3a119f30d4c1e24cf38d9a33a63b4880499bb16d45bf88090d7a1b347d04749873e0d1c1e2473d8e7a1d242fb4a478e960afa0b8c17125e109363b5880482e34a4c5d28171231a093249bc13318450936140817107463d5c64d8a47019e1b84050824d06fa3374679923b19d2219c358893699bb0a040b883a31eae326c11a80a1148e09341be8cf8849b347c66e824d1a2a0e0c870d0e1247a456a67ccc37182e1ac4631915a82e305c45d242ad8e5644e43dd4171850205c4363930f177a02845e9823507062e2c1a382ed17ce305c149886922b505c65c582ad02e22ef2444d0e517cd05c617680a117a630f411a80af070630dc0b886e912ca205c2bc912910c20bbc5f342ed85da33841cb8cf8855b0d1c987424d8d421ac45bf8d1482e30e0c4318889105e05c4156824c9fc73f8c83052538e7231927f1c3711fc5492e1d5925285030a049784a49870e4ce2140ca492525028e14080a29493292461d52219e9e30e288cc1ef205e44640c49060949329245c551bd9132229c11991a301fa051c14381e305e93f5e1cb87951fae41ea699c12b025e20d2524ca49261d34c661c832b17cd29260508ba5070a34c45248cdd046a471499d8867111a46f49104a499a6234cc5d280af238a219c446918d149208d447f8c369a670d4c1a38ba524960bb411a8385238a218443588a712be0a4c7a78d329a630d4c1a38ba51f120284698933b22fa1ad4910c4a51a2934c68e2886b12be3d3c91091c510d6257c43083851e9e34cc698829326990c461888286a6cf3e5c68f536585460dca9b1c263009218ac0ef53618ebe3f3a0eccde103b239b29afcf1f22d94d7678f8f1b063a0dc4878427d84763d7c4b2886f21e109e613e836704f14d6e3158268a6b321ac4af8f4ea49733d43a3924a866f2f4c19b8c38a2a7454c45f53579e6e39dc9aac2b91e5d1dbe3b787f4a6a70dfc2d1813302e94d4645a934f87160eea7afc3870b52218c7928f5ea1e30e74878534d914e08cc7cb42bb90ca21ac44b895f05761ffc0dc86a104c54d2e97a8f6121e9471e1ca91c6a6931d1c78e534792a63daa9a2c23b1c1d4d0e1c385a910c2254c7afd1831ebe1ffa846c5a9211a43129a0c23b267f0eb4707533d90c605d299dc0a1195a470468f503180a240c299cc8631e4a3cdc15b8f2ea66f14640208017027542ee0a885c305f242ec0c2533581422f4a999c1bb1ced4c46080931103494cc65f3832917a53dc67b882bea5d7003c00b8092a5a31dbc30a528f8b520e1c9759182a4070994131804920711d6e00f801101911d561eb83d10a1d17c63ad85f10ea9476638291d8a1d33c6c86850db893e1034262425386ee094a34cc699093d)) (q (ReplayFast.packedGroup 6 0x27c44fa8c2d18721eac9ac8d930c2a29ec11981cb26e120065f38ba5046a0dfc1c982930b521abc45390ef10c2254c40082b91e6d259e3a586e684db09b45e9489da19a3d6c87a426d987a48748aa8c3706a64ab4963826d177a0e847cd8c3884db1714149839706a60c9461c837f0f1a43947ec909112ce09b444e82f6a58f064c5b752ad868e2f9a90ec74922aa48745e98c3d078a0e841c48193186e2dbc2e292ad22f22ef4866896512ce25ac44e887522da2f9c14992c70f1a0cac1bf82f704da20ba963c5c5078a0e243748c39182e0dfc7b885a7013a24dc0ba88611e3e3c6c0c2881905d638c2956cba517ce22445de521d986e2f4c0c983c50742487461e52799e3e2264453818104da0bd290ecc3b16de171490e90cd177948761c0896512d63c9443a8be721ea42548e3936d184545560ab8afe91231ba42e28293072e356c11a896510de224285ecf5b0ffd2246448881922aa09da81cc2931ab540be1f4850e9a0f06ec68347c78f8e3b627f9c23b1fa30dcc18082869ec7029c2424acf878a0d641478ff3159e395219bc33717152b3e90e8be68e5f2b3c3974e03868e0d341544d31869607bc817906086270c4c1b9470b86a249e2305c3b1255e0a3c0b64313862642f2171c38b1a61076681c81df0c62201a0abc101034a04040ce82e3074a033c8c883c502ae081405081d9247e0c3c93541d985c607641d28f572322182c0ab820501421c2c8f18799255a45ba305c101033a380c17183a502ae08143058f630c564b927b1c157187243fc61b460b85c646441d28e0302ae0814050923f078a0c3498d81d91c06055c10280a1020201fc30593349c070b8c1d281d9078a055c050810106920a3c0ce870b05c617648c883a5040a3e249638f63040a04040c890bd06e6096496192fd1c053d8e1718495019d1c2e0ec82e3074a0f14080819d23221f847ab828f0692055c10280a1259e08ec13182610e160dcc1438acf21763d8c00786d11fa14b3e17180cf074a081408092c71afe4bac967931e8e633d243988592a55b004c0ef529d8baa123c72851e585520dca8f1c6cf0ed2201a71bc2b5056638da64dcf57193546fe1d292e50c4e189440350bd824642ee39982a8a03f1e241498fd7872a42ea7dac5b3101505e61bf85a302f13cae0f2833123c64282773c5b30a1d38d676b81e5264d241e795907a860705447eb42e3987a4cd408081a503b2241c61b91bf22f202840808e3505c608ec1d083c5033a0dcc181835885c704040ce815701420e8c773835905c633d63338ed3177a1ba467a8ed69dcf02840ab83371f6a3b9c3338c389f6b2ef43748eeb19eb1c747de8627100d0b8e67a837f05c53e6e1bf90bc9c1f01dc7cd490783b246fc0508101120e08ec1d09311033a0dcc7078303247d383e11d83a1020206746698e0e920f407c61b8c3b18722ef48a793771e9e305c611839b12a645dc483460b8bae0e8c9568da7253a00fc02182691cda0ae476c8fb50c15407e61b91bf26220d2480f914f1875407e0ab901f23ca4bf697e8bbc82b70e5c0ad4e359ee2334c0ab80a10202027449b93311c6206741e1934517ce2ef437481e51c6a42dc71351fd873647f2985c5d320054bc61d3935ca5970ac441741d983b24cd2959c1bb1cd907668df81d917494ab66d393371c7107660ab81bb014202bc0ec506983762e920edd06903b6201a910c7a902d1485614986e6a3f709cc74d51bf840a055a8dec3571d710c0e18191a2a35f0eb48de515b8b9e46ba8aac2f30309454e0b291a288270dec748407d82c6104c03e515186f61ffa87bc79b09ae14ea86dc7390fd541d63cd87a521a535b626c85929a6f0e541ce8d369ab708d41be882e90030e044004d578b9e436a669c39f2249333e6678d5b19a61ac46b64ccf999e1ab490a4ccf9aae333a397c72f23b135be149838b269e454417b4d6b839235ba6b3c75d1011354e9aa8f369a630c9c8a946e786fe35ac9a946618dce198438c42bf8762354a0b8c7a126e5055e94992f102e20afc9098156857f04040ce8d3102ae05c415f8b8a99d715cc523c52f24d50afe0508bd3074a0f14192874919f241d42d9917906fe359c49b8865112e0afc67a8ce119d60a4c52342bfa0ea16cc49b91791ace0e941e283250e9233e45f382bf187141d61d28d539eae202c35f9322857f0a4c1c9837f23221e24430886710ca226442b889705f20afc0a387390e960d9440480d10b66354c05881049a632e2c0ab81710e9234c2814c6a104d13da61c990749a6302845e98d6121ee34c461d4f638bb2464439990289a632ef41d28d311ec608cc6c9c37f17ce0e4c14988af1b253d8e1bf8c390e8e35a47b48f62a1ef029c87b8a7a9047175430a91d70e12208a7dac6db08ae16c42c98fb509f61dfc3168484a29f0e1c9a550f790d6364e4af8d689adf03141304d69a44230ea6b0c3a519f11cd639a84d90551055e0ab8c3c9abb0c9c9a7427d874209f20abc157171534b60f783a7256d0af614982bc99ff0a4c67f4d21875a03f48a74d179b2608a267fc32722a9055e0ab9292854f0a9c1b94acf8c220094154401d803a003c0644acd803a03220abc15725e10aee78f8f1b21e1055e0508bd3014205c40ab82bb159a0dfc8ad817102ae0e8411d8373237e0a4467c88611a620dfc1d08be7072e) (ReplayFast.packedGroup 6 0x1d447728e85076a00f419f81c287bb1f7c3ed87e10cf218ac33b86250c5219ec9c9939f076a185c3e28c87192e325477a93a319260f747428f091dca1d449cd53a3990e325c64a8ef508c213749d0ce851e123b9401e90491eeb3dd41f14c958aaa153c649939119294e7e5c68b850d5a0ed43e2939d9e1e3ba47438ef9056a00f49cdc33f20914e6678384e51df14e5e2aa8ef49f933f242f853938cf61f6c3129392a72b44cc0b95393900e2e4295ed2bd12194e462d890889d033a0420d8e7e9e5316ac2b08f2884cf071c133538f8b5217747bd8f2ea6bf4d7c1df538d8b7a0dec1c885e31216243448b8f1b1e4a20fc86887fd07761e2439c83250fe11f261bd91a1232a243448b8f25107e4a1c3e483baa7170dec35790c31bb14e263b6880ca70f326c45d481d875e20729c2c6cd0eea20329c1c39d215d4d361ba934ca70316ec2a885e0a6ff0dfc0ba46dd87420a347ed82430db944661cd9194868f0d1c88c52ff8b4e4bfa7cac3ad1f2949d63839274a32f0e748cb48438726210a895c5c522553df62cd8f7ca0130de480443158b7a0c542f04ce587220e341c58ce4a6e72e1c9b8c55517054db65b9855116d940862ad9020a6cf0e143fe5355870605da9a5d25721b94026804817698c316f42df85bb18c14d1631983fca68703646c953378b7a16fc5884fbb8b7e3eea99acf6121b93c6643190a323060dc478c4949871e25224a8c0d912a1336e97a8cdaa663173c29e4ce18b1a3382993c079082d47b693a91ec966b2cd42f152b3921a178a956c39d0a0d35f6623855b182112062408d7c9d8b4ab457b4ebfa5662bda75dc92d0a75107620e8ebf084610a475d4ebf9d7e107c7624e958ee24c9a1fbce9507ed4c9e0e98638a423185411f92109b4316f41c88d9d86f23de220ecda11b3610746ce53238b22162c2894fd99fb225aa8c9d1930bc54c7e2de90d0a6230db416b52fd9f0e213c48a48f991f2127a975c5bd07220ddc7bc52e58b7a0e447bc4e678362399a96fc3910a0d4386007829f026e33da730d0e115ed253e26a894e85430a847304f8b95f22c1c58285bd1f162bb2968c6c925d14b3e1eb86110c0e1eec29d52c78b7a178a07ac0f504763d54131804901914afe1bc81769ccf06d41314d9f9d62367c1098e6698bf0dec62f52b38aaa2bea956c54f15f92d162cc859716894aae313862b05ad49e60e6804f05b9491e5fa854917ed48761c88f58a41f30a42a48c329d2b014474a51ab870646aa8f8c0fd033947be89f880ca32b16f48ca51bf853e0a8496f5185873a0e545f750f19fba14ea877c39904ad43ae1c18387175536660d88d98a1c3156c5814f8f87f2004430a494f853e253a74fc38f077939ce3bd82d69cc31d9c7e74e5f8b3616645a44957801a002c07f450192ae2c0a27bc50109ed36b601181669b3306cc1144d8790c646c26c0c62f07e935f631791f0966b3e3c0c242578b7e095c0c242199b3215442ab8c20842f0a7459a420f9b0e083c6c0820b042e35f2107cd870432083c6be4d819b02084472f4d879b0e36b410382131af936b674f82091b59361e7398e61041a361a850cb830ab62e3a74ac04b009e099a6cccc310a92309a6c5cd991d1a3a5410c8d8a9b3342846d0820f1b314286108820d1d6541a631586271fa609a41318047251140a61c58a74a00f176c0d24d458b3616646a24ff39eae483c1b94fd991c6178a7ebcf35077d3d6e5b9855716d53d661bd92ab250d3cde8c2837b110538d62ab8b869c6716fc1c790409b270e648964d699446285486e8a329abf0e4c8504d35895602520d1c4b3034533d65d48551174533862c8849e99bb02149814921924230c42a78c0c9937238c2f24c7f8b76149263cc01523dd316678d8f1f04760e9c8784acfa6a6401c8e34a79873249e23afc75f25a129d68d88f4d1bb1251e30885ff0f0522461d88c9a849b16cc126433781721ac495f91b08627460466e426d81721ac487040bb97a602ec13683a5062617548aa8193159e207a189c0bb0baa358c61b826d1ca21c0c38483a5103e1e2419b8b8b062646fc7ab8d5f0b66027449b8c390cce38ca189cc390cce30ec3a387d31eb2251a176c313032102ee5e98c3d05da224461b8cf522aa064c13680bb14f229d41d080ef0476324400581d9022a098253cccf517cd02ee0ab80bb14ea30ec13e8b6e94eb2ef43748e348177091c53a8a7918b234d405d827d19c10bb64488c3719ea45540c9826d05da0e846c981db078a0d647b8809d126e2e94625c1bb1c4922461368b8a85db0bb461e8891177a1ba45d2837f046a210c5f34891989631d463c889118fd33d65e98c3d22aa0e7c6b483c51eb609b461b8cd317163f5c67a8f369faf03bc7f94f5b84da35a40ed8b8b25662e9279bccd3187135a661b915519a63cdc0c98b6f187a35a45de827d187535a62e290cd12ca3c946b44f37a2aa09b45c58d93a0d243ac2538cce909716cc7d48808900307e4386828a81771ba41bf910112ca25ac4318f2510ea460c79b90f522da027c097812b01760374425426d84da20041d28325078920064008bd294f70e1c4318f252306491c0539028900345540c9826d0baa0e9440f8e510e121c0c7c487491ac220045f3829313e227d461c813f0b66259c6114801987630dc5de8b6f0f122f9c40082931fae)))) (q (q (q (ReplayFast.packedGroup 6 0x32a42aa83331dc90f7e1ed83df06664e5c65643df87b63b8219bc337194a32e465d8cb70aaa0f6c7798edf056a39ea19bc3df1a0a34fc0dd833687bf0f7c3588d031a8206ec2aa8e8487bf0f7c1ed8d031a8206ec2aa8e8287bf3bc473e85551a0d0c8619d86250cf21f6c19083df100e34f21efc321012e19ec31486250cf21f6c3ef83df191209348f18cf3190631bc3728c8087bf1f7c3ed87e10cf218943148097064224641ef4a95837639d473784e51ce10f7e1ef8d0f049a478c6798d0b194e3424372c6b127310f7e8c78c0e8643025c19d867b0c52189431586790c2e1f843ed8cc317e21b941ef8c7b06420cb467d43df8dca1f8433c862b0c4a18a433d833b012e2fc454a8c7d064e3b847748e770d5a1abc1ef4a958fc219e419d891917e11b9604b87db0fc219e431586250c5219ec19d8cc317e21e243d487a3199e1b94645891986663ae2372c7890fb61f8430b86790c561894314867b012e0cec6618bf10f521e8c667837b072234346428a95152e0ccc1dc8ee11dda3ba473b88b30e821ab43518f1b2096204c46086e51231343633c833b17e21e244a04ccf9a2225046864cc397e20aac30b83211986250c5ef4cc3865a2e0a190cee11dd239dc35686af007a0c8263ad2331e2117262e48ee496a315248cf4941872217048888c5e867f3bf432c8f811cb60b9c75340978cf619dc5c6867706760cfc5fd832d17d21f6c3f0862b1286025a452c32d17190cfe04b87df0fc219e433b86290cf60cec7728ee1114a0cfc4a08d47229a31d24a0cee107b625046a148a58fb61f8431487df0cf219dc19d8ee51a7622946a685c9a5523bb219fc0970fb61f8431582dd0cf219dc314867b0fbe3b944528b8d184a152c61787a90b920cfc0208c751dc122963ef8629012e45343ed87e10c56189433c86770cf6201c4528ee50c9e3b841bd82dd025231d45a8934f1e9a48325a8cb511a521ea46a74c758836109c7718ffb1b612d465a88c430f462fa25a8c51b0bfa203c4a187c2812f19dc5ea86790cee025c60549158b7a3f6486840978cee0cec5fd8b510fb61f841998eed0fbe1f8431286790c5619dc314867b16a20ccc7728ee11dd239dc20d8427122a06ec7718db1012e252c1348cc298e718a43158e851cfe3a0421385331b112d4633d86771719250677285550946352204bcdb11cee3b8c15c80711c7a01042538096922b11a46d88ee312963792452c6771881172673c84271f0239bc1048e9c867f36a42728dae86770cec3ef87db0fc219e431586770c4a18a419f8b5118e6201c582433b8fbe1f6c3f086790c5619dc31286290cf60cfc5a88ccf18e6021419d809b1b81147e752841b1d450cee33c87df0fb61f8431586770c4a18a433d833f16a231cc04d8ccf010a36246d88d830b921f7c25186790c9e1f6c3f0862b0cee1894314867b067e2d44639809b0bfa333c0428c75100e0ed43e2820706761ea496a892d1f0208048528015002e002c064813d1aea49448438da31c6e092c657433b840e02143e18d9505be0ad496a892d122a0cec6d98d7b0a3e30ca19dc4e50be22504452833a98eb1e8c04d929d1f1231d48868d8f040e36a420d8daa9b1f364420d8d8e9b0b04a428a4d838cee055c3ef87db0fc219e431586250c5219ec19f8b51199e021463988070136324c6e28dc109ca13142a78c2922ee30ca667c807181d0b4e2df85e305a646a2639c807181e31cc66781171b3d333e84388071756333c40381991876155419b8c2922e23072667c80703764c445ec4c759b06106c6c24c73900e31025a8c6770cf21f7c63a8b5109ba31cc0cc93911da131ce3ef87db0fc219e431586290cf60cfc5a8809b1b3e324c2728dc51d16084c7764b5198e631d419f86290c4a19dc31586790fc21f6c3ef939d16a23094843880722e23b740cc8ccea2e34e6c2d891709dbb14540948edd273d324e6498db6a73f166c2f1890d10c6483276ec5bf03262dc25a8cd9f16a2309273cc42708423b741098e789b7b36f46c482071b6136f696a8db7122a106c6df4d959b6a365420d89151b792d4628a81290f124e7c6058c2f0a9e2d440cb8b710b520e1c0ba88611e3e3c6c8e38be90f4646a4621539f89a2143c2d585b109894e7663a867b0c5219dc31586790fc21f6c3ef8c250a2a010404c801700824c4409d539b8b22162c2875399a7323c3a5a8c15716a14c4698883c4a727306405c8ba6a723309461b8555181539ae1098e6a98eb189463a8ed4a6e300f410393711d5621fc2728c879bf60f8a63ac7df0fc231d43ed86170cf218ac31286290cf60cfc64383dca6e3071410382b51d5542267408ea5040e3b8a754c397192b16f48c94c878d5e325464384bb173a2e942a7855517464e445d04c978b62143a64ac6af08c2026c8438c9515da1abc0428db71b1236c46e28955807a139415a8954992b1abc5ce4c939cfe084c7704c758c4a18ac3f08c730d5e1ab48438b9e92ab25541f14c738c4a3b52638cee91d0e081c7544b138f523e021eec7df1da10cfe33d86290c4a19dc31587e10fb64e4c9cf84a30fbe1f6c3f086790c5619dc31286290cf64e4c9cf83b50c2e1f141ee833f273a1abc58993710f8a0ed49ce86af1626421c6378c710a9e16c48448c729627055c63a8b13190f030c134433f88c23bd478493a11dea) (ReplayFast.packedGroup 6 0xf8219ec7a50a750cee1c3888322d50cde03387270a3a3f343ab43338736166c8ca4321895e0672188c5df01410bf66068bdf065e2fc2142c651045d09fe2148ffc844f166c9c6422191ca21ac8d84213869e4c52101c6ad1ef908061008b530d6a2d1a100c6b10d5e2d220f6c64d0cae08b20f5c6410cd507163ed8fe483870e3c1ba8293076e29e445941c186e20c420d4c3910b361f220bec6e90a0d04761c785bf1ef1044e1c286af1ef903862d790d88117218c79288e312123cba03dc32f269d01be1d2881e80a3115c705403580c61f6c3ef87c5083201ec1028681006a0144037822704423a8c7558ea71cc6187c272851f007a4124299887d10fe146c47d8dfb0aba0f8c2ed8461022e1312037c7df006a05f202cc113023a36fa028c0351d861f7c01a841900a219640e040518fbe01ec768842700b201441138da680b31f6c76c40518f8a1f7c031807b1da213941028e6d056a3954173833d1142014479685ee80a3228c450893b1e5a01ba01ac419006a01ec3f084330116014452b8058811710c40454059806a10cc0708419091a124432c83d100f6018c01887e10fb6193c3ef800b002249e40278051091e105c3cd87a90a62121c2c982fd04fe3ca42d981c31b2e3aac7538e4d1c0a38bc7318059056e04640d489bb25b9070e3278fdf040647b436e819e81c311ec6f0408b891a196401887e10fb6193c3ef83fb07f2458423b847509fa319421b8019091e022a01ac47b1bc201ec3ef80e11d36070c03d8227038a00d473641c58832070c022807b0fb6018c10281c51db21f1414282e71caa01b481d41c580f6089c73641c39b4e1f7c0e241bd88423b2a070c22103d501ee20c80310fb6193c3ef868b00f6004c005801101c2013c0de81ff04021e7439187210486411c34f932304fd06f63ef806300f6038402287e100a2012c20c81bd038607ae6d381c59d96108476841c38062193c34584911b4e12cc93f8aea837b4b5410682071b1103860708419037907067688ecb08363b0a0dec0310c9e1a2c259809a81c31f7c0be407b8fbe038403d817d9b4e3b0c2138ed0823b3bbc2138efc8227044c6e0841f1de9044e20d84211b6d038620c903c812f081c74d407b883201ea045c5b1204631942c684d30e62411c1b8836f063220843e1407b80620fe432784a50d15018e3f08eb88063018c31486250c561f843ed807b114618f40458ee91d0e3be40188f0e811719ec01787db0fc218ac314832100c60f7403d88a30c7a03847408ec3083600f477190491e0101ee1ee83210c52189403d808b1df2106c77f408b80f60f740318321012e18a431586170fc21f6c3e28e811d86106c01e8ee31e02412404584e510fe1ab464340e19cda07044a58de080f7193c33d802f0a661ea496086790cb2018c31587e10fb61f1474d8e551d7239b476c82e7056a0cf2037c7570bea07aa018c03d209100be31487df005e3bd43ef802f1b821f7c3f08679064200bc77280630cf618ac3ed8031083e1f147428f09050a0b7c19f402f80c60c8404b867b0c52189431586790c2e1f843ed87c500de00bc03d8dc51b1236c4045c03d09ca0ad47e4904880f71f6c3f086170cf218ac314867b012e0c84031862500de36dc017c421084e39fc77d8ee10f8a00bc15a81c3050a21e443e82df1e5a24f43a985f51dde19647c08ea303d63962037c06f1b86109c77c406f8f8a01bc21084271dc23bbc77d8e7f0cb200bc72c828505be0b9c7c08ea280df1abc3568d891b8a36dc2728fb9007a3dd2031c3210cf618a431586790fc2193c3ef80e100c6324c6cf8427083636f46c487a9040e4b546df807b0401018e3ef8ed10c523b0c045809700de1abc35680e1064219ec314862b0cf2185c3f087db0c9e1f7c20d81130f524b0484493711cc619644a58491091e1b946ea8e011c92018c744803705ce09cc32283e3110207b2089c41b0c2e14cc63989551e0101be190867b0c52189431587e10c9e3be4638841b00de080477f87a90a65038604583210c521f843ef8ee51dc2109c6d883210fbe1f6c3f086251dca18a4770841b0792025c33d862b0cf2185c2e48ee31cee3ba477684910cb214cc4a581a9007a1ab435186af0ff61fe470a8e57091e1ea46f283e300be027c7758f8111822094750884d112a047c08e827301c2209c0be408b81160cdc19d8bfe81170cdc0458bab064219ec31486250c561f843ef82690226449c7568eb11296106c75741138c4a1f6c31587e12116022c19b83210c52185c3ef87c506660cb468087a91a3639b476c8ec31da2084c272841b037a153c6d3811310f906f601e81c4822723ec49e855d0be2146c2998f00811718ac1ef8e6d0642025c33d86290c4a18ac33c86170fc21f6c3ef87c501163b347608eb51cd6106c1038da31d8e3a5c5898532811706f40dd86b10496044c89382131b3636941f1808b0be1044e08983e3100a2314767893d0be1044e7568ddb040e044c01f89391d1d201620d83e3118a24f42f88ec912963772372ce7f1d16139474243df8c521f6c3ef8ed11db2139476143378642025c19d86290c4a18ac3f087db0fbe463c12691e319e620142d7833707be1b9448c8a9706662a5254bcd1507b61ac476049198aaa3b42372c6e51a261ac476a46e586664cca1efc3df123232aa1efc3df1982)) (q (ReplayFast.packedGroup 6 0x27d42ce89bd095a2732511c48d15cd287e54792df15cd28562de85bf146d1b96485890d1e363c946b491010dca2b9a501c3d307aa293c8958a14939b16742de85070bc60d7c1ce890d12f6473c51149bd8dba27d402c8a9f255a287a4a5c60d0bfe1b5436e89f5145a28bc5118a33144a1ab42ab8f048bdf1b744fa887107a6009400d83d7086e17bc29e41438b3a1b8443886fd140627f40a189a70b7e252c4e683a50bc6242c4868911121e3c7c431883b107229142c385b3103e2794451878926a626f41e28325069a1f5c33389aa948b202c35087150cce26ac3a48f49138a17448e389ec9297050c4a589a68287050c43885db23e616cc4aac82712a9050e4388a03002600844bb814313da258c1d891f30b6a16cc06489dd114602c48c88a3f948e37ca4ccc3790779050e4388a030bb6146c2dd8551028647cc0ce41438b6a16cc4ee8573028521c6012801b10e217641d889991ca2182c9354a2994aa1ab452d499990e20ec42ec85db004a006c3058191021e06924c8c37b21e9263e07581a492df12b42b84955895a2752438cdf9134e1754037878924960e9414789ed138a471c0a888711eee3d144f28f710b19252e2ce83790239251e89993529277123452d48278832209a3fdc3af0ff524e679383ba9233361c486490990f21b247da894691f712cc0d248ef891a2b72462c3b1051d228e2ab89e49143297c8d88a3e8dfb12cc37e48959216220e78f91c68dfb0f4c00d83d50042175437e849f231a3e2407f4881891a28ca43fd25f078921f61ed8dc890f31b24403484da6a623bc27848278aee0162412c1670a8920162d9909c8ff71bfc146475387221d4a3fcc3411f3d1f7e3b682d88f9316cc28b475386ea4ce49b44731865641f231ec37b218d108e1e883d70b661442098cf4d02e9017631e813100b90f1e14e834105b104c62d9858c819b0e7c18c405d8a8e18f42c685af0b6a017409880cd100e1a8436483c713ea0f441e98eef07aa27544fe85e5098a244408781171076127c6db86e108461c5231fc351038e0b72066c5b50b5e004c1e88021019a18fc2758deb13ba02e44d8463f956e2a8c5228453a362101e7bf85e482630094009813d1c7101760128013027a163471c863d0b6a16bc2ca89dd13ea2794096813109d625bc650805c878f13ac4f2405d87a20f4c77784190a8e0f1c22284470bca3bdc6db890d0c7e017446e846b08a6101a0c1c0d1030519161cd83148c7b20242c6c48d141513861c8919488cb24347929094862316e42de85bf0b7616320a1c5b313ca11940a180b112ed050e00985b5004203242d98595004a0f446f384e11be213ac6e58143257a165436e831089c313841e880130b6a00840648de70b66165436e8947100637bc23188d512160c4618885df132113861e880130b6a00840648de70b2a1b7426484e109be372c6f8863d272a2afa31ec0130b0e0f4c1eb902d0a79119600985b5004203242d9802507a2119431e8de709c2137c6e586451be118f631e846909be3c1c4018f0888cb1cc431e80b10b2a11943a94755869e0f123a9c6dd1f062642398c0130b6a00840648df28dcb2ad486e8a4e8dbb12a402c89d48d37123454d467b87423f0202cc059022e004c20c801b012a0162335cc9b12b919163b681428c8329c4099937e8c7b0f4475e46298ed617aa2fac10f051501661e983d100b117ae1e883d71dcd17261e983d71fd115762df83951669123620b841f883e27d2210d3352361107e20f84210919147e2dc85e2891b004c010851f0192172420c84c5091a15744ee85c9070e16a42f5901d121a17942f1855b0a9e16f42fa455d8b9216a41e9886310d624344af85e522d6156c20d855d08d237b2246c5c90b52123448685e50bc6156c2a785810b7a15742fa861f8a664bd22fac999131e3fac4d0455d8bc616e42ae8aac8a63006c00980948a3f12cc28f84b3022e045420f85f5084327942d885310842151c301c90d0bc917d62e485a90fee18342ff86d50bea24342f589dc8beb106430385ff07a617942f18425084e106c2dc8db91aee36ec34384690ab910ce0d681af105d107e20f84330bea12cc28fc9fd094e147c4ee45f58b9210cc2aa85e5121a3c941c3908526ee0694792916b0d42218c4de8a0312ee0d3c8e28f19136112364bb886325ea2772219c41f26ee172430686070bfe18442468a67022a045c253843309662b222f8c5a920d645aa219c013004a008400d8aa90fee183430385ff0c220f4438986ad0daa10cc6f4927b01722b2a219c5ff0c0e10641e983d10d16107220fd3770b920f6c219841f121a179424684a7155514c61e883d71f2210c429845ef8f6a059a2e4c5c913ba12844ea45eb90c63c948c1846922d517264ea84ab095a17222f4c47b158d17264fe914f12ed16361e983d7145245a451b455d87a60f5c2f285e30a8e16ec2de8aa722d22ad2299c0b120e114c62d8875489c7138c46a451f870e16a410190f50d5a160483544178bd6105a27ec391077512364c880a114cd11ee8ac83d3259e059451b4437940615444f6443390c63c9490684eb1e5d10c639c812901ed10861e883d710c63c949068f2f02521ce428b441f89ca139c07b44178bd23d221f1c6970d360a321f0c5f90c061b621efc3850d5e166c3ff43dd8d2e4dd436a433f807a) (ReplayFast.packedGroup 6 0x50e14e831c8027004c20b89f4804b16748d08f270035004e2ed8013004a069207fc0eb075a3e4a012c0250026105c0cf40258bae009202cc3ad20dd009602c83d307aa03b424f40218b96206a00dc37909f9004e07f841713ea006c0128a150bc6242c78d80210026050c02c81df146e433484b8a1683bf03fc20b89f50036009450a85e312163c6c01081df136e433450941df81fe105c4fa80250286465c50940ff882e16744fa402580b243b2010c1df13f9006e0c9801380b20d1c009801b08f6268200dc41713ea0d1c00d89890b32004c0ef8997028601642de85e312163c6c86692bb1301006e1a38013091a26742da932480270d1c0a18013091a45e44ce4013882e27d41a389890b3225ec0a1801b0026008406483d101fe00948cb89a087a3105c4fa8347131216640ef8997028601641e983d51fb6127c4c085d5073205f44d04347882e067402c847b14260d1c0a1858d0b9245e447783d107ad17260ef8143091a45e4569458d882e27d42de81df028601644fe89dd235a242c78d90cd257626da1ebc41713ea1674511851f12750d1e20b819d082e27d42e483d700b20f4c1ea85d7093e03f42c68f490b2a16d42d988a30bca24344318a132232465452a835f068d172602c85eb08f7176472843d780b21e2423d85c907ae077c2f745ff873e1b722f7c9fd1426269c95c89b687af1e2402c91db14261e341eb45e98b7a43321ebc0590f12476c509878b07ad17260a180591fb603f42f5451f873605f223dc3a5118d10de70991fb1dad0c461d08f6683bf12cc00d86070622334c1e88f9d0026077c1a986811a6a08ba0efc1df082e4c820efc01b0026024c303831119a60f447ce85ff069e077c98d89aa87a3050c66980590c0e0e8411d8d1f24090c462c68143082e004c36486c7100e24242598fd3059e4c820a1c41713ea050c02c83d307aa26c44bb859d22520f0443180d1121a147c24f4143896626c420b89f50b3a0c442c68f71086e243443186070bfe0f4c1e88143096e1a1c4ea8117083910de20b89f50bc617942dc85bd0b7e151c21b847b032617bc2e44311862212b420b89f510e2209c4ea4311894e064c20b89f50b3a1b942f48863121a0c422f4c60d0bfe1b6420b89f50c2216f434d88a1231e17a2372c41712a91b761a090448d374d4c4f243118bc617942a383108c831e2c16945e9936227f40898a0a842b32644864207923e17a410382148c533dac2a888368c232ad48d88a4e8bd7105c0ce4463906e1ffa02cc46313ea12bc02c45e99d1a082c759453186a64c82231c0590dfa0f4c1e887210a6212ac2598463153d14c637080590b3a141c1cd8701136d0f5e1e983d7138a27b42e981650a8913e62de881089ef1e2486d44df872e141a249c1bb1ba5118e298841c884742f48804143a362277202ec9190bb90166249846300ba050c1d889f510e20164256926b0aea14bc8c8405d88c612b44fe8493028627d443880590a8e1b841e983d507ae15dc2ba85d11e92108c27b85950b6222042df870f0bbe2444487883b10721a6c47786650e2a28a41cc8257028e15143c4805d0fa1124e258846380b217b40d28143074a01644fa88710baa163440f819d084633aa012c23b075e17fc01280130c2209841b983c51c063d0c0ef441f873a0c520b9c129014e05ca0a1c0590bda050c2498059083e1064262846313ea151c37083d307aa0f5c2f2890b1e36288c2de912b102e0e241cb888124d601442b88165091a29fa20fc1430926107c262869b08c716d47a4441f82860164370841e88470f541e883d709f213dc3e4441f8942151c4fa85e512163c6c50985bd102e0d7c4ee854713ea17944868863068f40744bb41438c1a181c24a84930e22016437084a7095a12c44fa85470c1a17fc08a81430742064c2f283470daa3d54372434787a6009400d83d71e9216cc2bb8571224a0f143f18824828727d42ce854713ea179448b883f02862b5c5488ab513322a442a389f50bca2434792835f071e0e2c87a8a371506287c42785710b663d220a1c54713ea179448583d307aa0f441eb85bd0a0e0e5c895835f0722286c5458a8714e6080c4278575151e15c43b584f90f91016637080590dba27d41a38143083e12b454f8a850b3a4b7a20fc6dd0349050e36e8143068e016420f84ad0349107e20f8a9a868f0d1c02c848d0846128454d4423868e16d42498f48868f1b744fa80590dc216741a384630926137c2f485e31216243478d88630bd605d4094842315262a8c25686408bd70d7c1bf881714e22af43bc85ea8bd31b744fa85bd0b7e16ec55e86290bd119060ba901d0252108c4c544df891a16745118a9b156216f428384ad0bc60d7c4ce91cf121909b61c1826c88c7050c2c643478dba27d42ce860d0bfe18441e884dd068e21c44de86d50b6e1df447791f30aae252c32085bf121a123455893991dea3c2423184df115526f61a381438dba050c4fa46418bca178c2ab85bf145d0d1e36e89f50b3a1b8430686070036004c0108711092612541a389bd139a12b451b89a1019216fc2f1890b121a218c3209137140619ec11d8f4b20b50d1e303860d0e220e8436e86e124d6064c2628a1303260e8436e89f50b3a181c2ff80250036004c2de85e312163c6c40887890b9205b41a3809322ca449434449cd8dba))) (q (q (ReplayFast.packedGroup 6 0x29543c689fe94ab06cc74c81e51369211e3098f57074a0e7c30487bb149e0e8c0d98a550c33295c42386191c9d211e17988471d19295e75b88471ca5295600c8dac949f3d5c1cf89c0812f06cc0d88e6d012e3ae2522cf570746268c5228f57074a283a15ac353056929167ab8a4f1eae0e7c52a89c1071229144dc4a558b8a3d5c1c481b312ca21bc0c380d10712291c40b4a4f874226d2523c6e1086d29161498d5b135d28de434859e946706dc0d882d708620b52517c34d261d110622084470a2928b6008801901321304049496d8b76178a491c1b30362375c6ba82091ba523e62618ad914d61d2c55d44c3898629843a28a6890fb03ac143463d836239b2261c7470ea22ae21dfc6d31ccd0c6e09989b885d300440da81b1003e45cc73341718366006401181b702d233440b640c9924a23e2009c01312e60ba40b880c9064a0efc45a886325ea130a174c2e9140d05c606480cd93920f0c7ab40c981920044011813a819326e4064819702e206cc00c8023036e0e7c18d80cc82e305c44e040c985d2032450345f5864e0ede53d9350819326e400982e9076e25cc4fc80c90987128c4ec42b79e4a218c1c084c28193183c3008011003e118435680b101921b546f18dcf056e4a3a1dbc9c9002625cc4dc81b10bea283c2e5816f222e0edc1c5838d14a117d61c08c5f116a218c79284c394924d5a1dbc38102de130c43188b5076e0c9c4e044c3a5ea12e44ec44bf82f6066a15ac1b3002200640d88d17261d03360d981b70199004e31e8023002204ec0ca819905d226e44f089c913460dfc2b68013071e27a42e184bf02de270415a815110b512fe26181b31372281c4e489a3141e27e41c785c512da440486686e10bea26d2009c5ab0c1e1824300861309a2144425d84bf002518f617489b926ee281a1d9c3db1d850ba64dc8011004604ec7b889e11ee212c4173813312e6180400884a309520ff44ec89d1016221f2173c011003e031c8bc875a85671dac632417182e23d5a0e1c5a90c7905c649189c90566008c0088a29027600641738a0f07620ebc0b389a3136a0ba44f0817113d205440e141718ba205c2174c1b302662b3c7148e1d13d20bcc3d08e3a85cf248c4e48293056606cc17389b5075a268c1748a071ee2278437387392182067a174c5c507160dfc4b6885b26763a82173c80f124609ac1d9818b0566008c0088a2902760b9c50382b300460044514813b05d1248e1598023002228a409d80191eae0e8c1d083a502ce26d450782e7140e0ba67b889e1026638c2173c37f052606cc0d88e3d1d4239dc72b82b905e6331479742b3804628a400c82b302ce0ad41d18f56856b26e419389c8856728a415989b90046004409d81b303620ca44d482e71c36386417482b51c4228bc70f42e7865226a40d981b105ce0bac7118e2d056a28bc71542b3945206cc0d8892305ce26e41598e62924728a40d981b11246390c15989b8924706c45168329056e0acc4d48e45124628be3ed930e945b26e4514c011004606dc0d882d705aa1dcc09e43198c1206cc30981b706320c7c1d587b8944b27fc4dc8747140d288e3da82828637488418d469f8d721a7c410858710151a7e1b7880b0b161a7a02ac79d00a905fe3d8817e943f0c9c90a4a1b839208a2100c201162e2c643568b1a942f0a343728286942b3d7c4864107820e21642f14015802a002c0644a138a9a382242dc85b0309282e2d380b1201116862d088aa94070e3453a49fd871e3c844a849f5871e0de478b49ed8a9e17924f2cf7b21c5277642c81068c47188c40f49d58f621eac2c649cda15e3c5400d49c5891e15024dec5bf12a126de0578c63226d26c61bd90c3077920de2de8597106e42522efc40d266113c62a484c90bbe404427843d584760f524d5c23b1f260f561438f5507aa09824d3c5cb00dd268635092d682630de4098801a891b218c79292528057144c015850e82ff174440d404f8b5e171c126876b1e521234852804f02fd26764318f25241a3d043fe49978b9616bc40f8623104121362d181331099262e38487030b19211e17582e71d31186672982e91c9509fe2ea8faa83d720242c3881f1eae1bf202dc61900b6084413f884703d51e8e6b391e310161afc2c646238caa202c34b813e82df1e8c0b7433f8c46139c19f498986f63a7a422c187026b483409a91828f2f2114291879693031efc10b87b88903012c24083fd0c662032009c0131f1d25ee00991f692ef004c9084955802647ba4a5c01324c124ee0098ff29097004c425431380260c4a3afc0130ebd24a6009904e9047004c411491f802641d2484c013234d23be0099114918f004c8ec48a3802639a2450c01323752206009916e90e3004c979482780264c3207dc01301f52096009922c81e3004c078481180263cc23e4c013243d1e7600991d68dfb004c49446e580263f0a36ec01321a51a6e00991b28d17004c3ce46158026452a308c01322811836009913e8c0f004c86545ef802642ca2f5c0131f9517260098fa88afb004c2be413f802604fa2c6c0130c29009e009802688c7166c2de846282fb0e6c2cd817c89fb0664065448d89a21584287402f8d1e193c017868a882f06ec12843d7a48e2fe21eac0130c623f0a1e9c00f1fed0f4619c83be87730dd41dc434786f201ea0efc78b21a1) (ReplayFast.packedGroup 6 0x173c32c879b093e29042c64a4ba346454c26885650b9e28f40f44a4187e64e6a51ecf811d751dbe85b910d1035037e33480850859027e02f809f01bd13d6151812689a7134c028447780621dba01ac7ef006a1fd21fdc3f907f611d623b847509ea164a51dc00f001605b2175c11905d605624d5c3a704760a1c0fb89ab26ca181a4d5c3a7047638444d54a3986f23db249cc33512710a961d38371054a285a50cc375143124261a289088c170e5430541df8b7a077a0e0c36d03810ace2d982b2946701042af46df808e1b7a517c5b52709071631381c48f930dbc3e441e78d82470a0d5c1ab03cd28a61d38fd0944b0e4c795472f836e1cba50cc3271add284e1d48f72941f0dfc6a94a07875e4922484c3a712110fde6c083f692ef22844bb42e386ea0b8a4ffc37519fd208e1d58822849f0e14127426f872609ba03ec0f900f9209e1d5882693f317444ea881e93e317444f4c3a50c45278626885630bbd188e3118e5093a34e0c4b588e321250a3e1d2828e927324e42f049cd818649da4e0c3af06e526d60858260935f004400c8023003e40244c1859d155117d61bc85f49347183c30081b5036209848ba8e6693270d4400949838b4e402231ec1b30c7a3a6c1058ed281231824300930f1b320244343497d8b3a36824b8c37918e90bce3dd81b31d36395476d843705e62942498c6c91ccd23e60d9801903624c72422c37f2039159e2b391b48f730b441ab461981c2004a2d6c1b50362098430c44c381b224c218cc3790b4e05d20b8c1b703620b52049c0110046024c0b88561027a0c6418d85690ac223e430086130efa390218cc09302e215842b485ac82e3281c26180930c02004401186130632281c0b88a328987004c514817182e2024c50384c300260d1419283790022008c422813d12e21ce43dc810c92e3248c0094845802616a42e38379003216ac268877318ca123429f81291f3222d409888c5269e2a02261c093140e130c3dcc3891ead16b630080110046184c0db81b1027a2952261c32506f20eec08688b50e72218c90681291e52248c26141a78e7227e20b8c093034e004c3d08171140d069e50380930c0200440118613034e0c663bf813b1e52130a0d3c32506f206dc0d881710f6a29142d683bb021a22d439c8863135d05c619287b88127024c5038171148a008c00c816906f2069c4ff897113d2268c1c785c3063225f48af8f3710b60aac45988b50296053c78f886310890c664ff8325065e0c644e0497d8b520de44be895f144a1ff24bec379107e457c4d144c389860c6c07b4923836e06c416d4093876a024c423c4b10335024e0b8918d02e20ec430986010c1206dc4bd85cb1ac6281c2d480110032007c0ca80c7108e00944c18093071625f451d80af1245260e00885a9003200940498f1312fb06cc0d8931b1471211e4c9898312fa1abc1c589b082e305c40098847064a28a2423c171140e004c3dcca0f07220de40db81b10b520434904813082e3211c4ff86130c121ee40d989b5064a05c418f49b5941e0e444da89cd158526d6507839106f206dc0d885a9136a043409887390e8e27424dac3911399211e1bc81b70362211c5718a8115be26d41c58347021a22d439c874710c629b44d7d20d02520b6a423c379036e06c41c88847003622cc45a8f1b10c63c944d790af158604349068f4f0e72274609482db14c5211e4ff8325065e0ce44238a3a936b2a041978ade935f2b0483d8a7c92e7172c88b49039ef64e0225dc55104ad00960128a18821b240c1dd4025821a1ce442383250c32180430987c5004a1dfc1a189c9140e27041bc8903269d009601289a3145e211c0128619033e295c192838f135e46ac25d89d88c170544509424ba2da32c488040258c32272452b887d032a211c19289af13e226d41bb859d071a280c1dd8c7513b222ec09485b511c64e044f480250ab6155c4e8923913c100960128a45141d0436525824b021a25cc0ca89f0821b092c0868f57071206dc0d882db025229144238343143228bc1928a4106ee0eec45a88631e21043608688470c320d5c517860b1432176c1258847064a18640d2887d147a167452d80ed109d296e9c089e8947b245c41f83bb071a26d250cc10d13fd16b61c7838b1431092e5178847064a26bc1bb89a322be22d4431838f0c3206c40cf91ab13b216b44048a070676460c1258e6c93f304a4794410d8c3204344e4487d836606d41d6887c821b211c1a880130c3204340cf460b86ea0ddc51e410d935e295c423810d06a2004c1a58325036606c452d89f913e104360d98019004606c4305919106ca1f84086822c93f30ddc6908ce5077622cc78d89b513f217a45074a5b8d02045c1164a57949625ca527c59b0bc5292e0808847149e18641a88013034929065208a4b07160de43c683bb026222cc2bc90e894ab1df416d4a4f8c324a4c2578101149e18642549292949f182430081b3002200640d880950d0e08b2522c3b11ead1f1e76887c71db528be30c89c886370c6c4f04847908e3664987844913a125361dd894d0fad211e6cc80110032106481d47db8b7e0e1410146199eae0e8c1cf8a45108e06dc0d8834f05ae0b5452a8a4f036618643ed8a2f040e26a252ac0191f31211e7ab83a5141e184c7ab83a5073e18243dd8a4f148a0e84423834d1352)) (q (ReplayFast.packedGroup 6 0xf2c2d685331dde12c44c68487091e14dc40d464981c229ba311c5a706f20e3c1e783cd115a22ec1de431b875e0c6a2f8c5f10b521d6c35686490c462aca324c649071e4e2c254875b0d5a290c1bd83c9079e0f347038f59116622d439c88d510c63c942e18175154a04a47948aa1212a13a452e83f71de919263ad86ad0c911d6e1c789b08be30f241e685f114411d667a783351fad1d2e0b287b526151d163a5884c8dfb218c91246dda3164a8235bc68b13b51a6e1c8837b0262069c086469990c64bd2346c5a907920f3c276874514011a2e1e483cd0be11a164c28027133d14ce1e483cd24e2169c299449b8162126c2364683879e0f342d380b12099192e35689b08c93128c7c48a528c471714311463d8d5a45aa2f8c6ad0be1188e1e783cd0b0a20fc62f46218946276a2bdc57b11ee4e0a30cc5d32149185612c91dc8c271d9c0114611929e062a261c0b109862542307c58d0c1b3dfc42242758726079413a46098b4a4b1a303c3cd079e22aa2bdc57b0af21e2c2924601870e3df22f9c32f06562f221dfcbd7064e2ff20e2c7e50c4e193c395830f038a3fd43c18fa106ae16cc1df45ef808e2b3409e45c98e463d922d6c5af101611e46c041a987220dec0d4859b07761f343e7907f263d09261b38249246605da2c6c599258d10ee1d285b5087508366d3820d1d3515f61a78f710139150e45d88e30b7a293a28ec3af1ecd13963568a4088972f2c0998c0488871a5c34c4011802226aa21dc0110c45102600889e8877f00444f8435d802227e202ac01100a90d56008898a867f00444ea433780221e8a18dc011132d0c4e0088976861300444aa43078022212a179c01106250ba6008875e85cf004449442d18022208a162c011123d0ae60088a12856b004448441b7802223ba0dac011118d06ce00888a283630044450418f802222020c5c01110e105c6008882681f7004407d416980222092078c01101e104fe008879c8223004437e40cd80221b7204cc0110d35025e008868a8127004430a408980221842033c0110c19018e0088606807b00442f7403980221722013c0110af90096008813e804700442c6401f8022009a00cc9451011004e07681a4802300442d68013040a23e2008c013040a182430081b3036a06c400f8019007a00441ae835b0c7a4c6c18482c50d1a112c21d83070a81004601e801f0022008c012813a8033004c04b80390032004c102835a807b025c00940398026025c01c8019807a007c00982050366006401181b105be018c3e281691d3618f404b931b1caa1f943f0901b08763b6476d84191d961924393879680c7004c10286090c0206cc0d8863d263628b4344403d8026025c00f8013040a06d435b801f0022008c01c8345027500e600f8013040a0d54012c2d105561f141928013040a06cc00c81b11cda3a6c31e931b00c63b6431087e92036110c21d8edb1da210647618ecb09ca0cda00fc013040a06cc0088019036238e4736863d012e4c6c01c801f0f8a1f943f087e91db23b6c76882b909d218843938757127e37ec04c84190886150c761401f802606cc0d8931b012e18f474d8e6d040a1824300801900461a340448419089610ec7618ed11d960cfc033864b1182232448084090a3a395428d85f31db5004e009801f135216b40d981b11eae0f0c11481112641007e0668013135200943078609036a184c0db81a5033e21f400f893106e629141d4818b031e1c44179401f802606944d480251346033400981a5135200940d889cd007a38e40b88093064a007a0b8c1b11cda1804309877f02e226e200fc0131352009400881b5003206c400f82631e9624ec49186a1014e0e2439c928f135e2a3201ec1b1019a004c7368011135206943418601004a27341fc8ec3007a067c1238609036a008c309813b027a0aac1318f4b01260d0c16884dd0d42291405387bb1db245fc76d87270eb103364d48025036a06c4066826082e30ae476c40cd819a26a401286010366004401181b10222030c114822d06a21a143f487e502760fe428a831b1c71033600989a9056a0692048c37525c9004e00981b1135206d40128261077e1d6c30c893101220c9406681b706e60e2405389c913062762066c19905cd004e4d4802500260ba452b4093935206d40128f4b036606c400f822902e204448064013935206cc0d88013012608a2009c0130127024c0664013802626a43048601036606c411584490d0d004e4d48025036a008c0db80131326429c0b88f4b0ee6489a52bc093139129563d091da8d0706cc0d8868322b90ba60cc82e894a302e489191b094971ab419d4a418b4a26c21dac3b5200d1fce83f93828f53051c66a46598b3626c2190c4d10ac214fa144c4d10aca400c589853c8347013428a41a183421c0419e85cf03460c84268856505160a247c08a3d21490a2614585650f520e9c801828d20b20704144433d89a215942e7841106790a26121936110221d7c33b87f08347196438081b305120a2c1d080ef033506860d08353095e19640d141a18e021a0439286810fe615943cd83210fea12bc3d286590c5a1f2450b84b307420682190c65901de0c823f9c6810cb2159425987f306a6066a32cc7010aca0eb48d180fd09564a8c0b1815f14961a0401281e9051a450c01381f304861d7c3f5875f0aca) (ReplayFast.packedGroup 6 0x208c2a94005986606744128829177636341108afd185e30c44f3914f182a115c42685b110961794486891110c63c94469883b23063cbc8b58661014e1d0c39d86a10d46239c2508485119e301c1ec8665085a10ac002840a909b30c461082190cd64202425c4a1124121268ff898090534abc0438bbb17ca35848f38b88904b30cc0ce8825186a30cc2a9c5bd1862166c2f1890b121a3c6c4318f2520f248347b58f2f17ca04a42a98bd0904b166c57e8bbb186a2094413c51f185d20961d188238eaa2f4430784a518291f3e1c082028f9b08841c2839d0b36178c283890b121a3c6c79291a926ce1ffc39386430c361a9c48d47bba32e2e8a3d1c29d21451d7e37083108e97363461a472d8baa063a35bd18f0eda1a8416b81b904a91a362bc85810ef24ba428a86a120c9136e8f1818e886b16d47a984570da6164c3969263000e18cc21a800f09b5094e53a86b1017246c41b3923d04a5063e40f8799031d181e1c88f172199048e09185ac8a87150c70345c793ca42122dcc38d1ef10706091867b038216b603b816c8b0b4dec48641a99e4e06a22bdd181066d156606d854b90c63c942924537a6de356a292c221070e16a4906817721ea0464019884889df0e7478f8f1b1ae2229a03dc37b20f23c5403d446d921646b21e7c54318bd0f3648c91ac82b3169c1ce8983234a4afa07bc2210e8e017c7a780f712ba0464097883d02b2460c414885c879721bc4b291a925da1e240a385fe844308841e586070b720f343d191770442151c3a5854b0796156c23689cb1386274c4ed832f0716282c2568974879b152c11083cd0b8d088611083cb879a2802110c54b0a4a16ec23683cf15121e8c2dc8221079614dc27743cf8a9614942dd8559079e27aa2acc3790a964e1c03d43cf938616e423682210027004c42743cd8f4615642a5859d079e0f344f585bb0af5156646285b887cf074c1f3446d8a9616742c2846d0ab216b22dcc7bb134911b63d185b90a9616741e783cd08da28247c185bb13c627ac14785e520221a322dcc54b0b3a0f3c1e68f830ab3152c2dd846d14121d7c2ac89eb22ee1ada236c7a30f9a1eec2a587cf0b7210ec2f289db134a064c486897511ba11b23e7c7cd0a4b152c2ce85248f9b1d7c50885ad0f7610242ec89a48f77152c2ce85bf0b091e8e3af8a108f3b45e41fa8d810f2f18cc40345ad8ebe152c2d685c68eff175420446078c0e152a3afc54b0b7a16741e783cd22924aca3adc70306b911de1d285d504fe063c23b881e8d1743648c7876d0b12161c36186b903d604441b6873710361bdc04446858f4a1e6c011468389a2456a324c2930656259a311c6f10d3d13be009836483170fb41f7835509de062c94191da8c430e34939461f8ba6024c0c846078aa227aa2f8c1472149171e4f18557140116b650889e3051e15244f54585879a0f3c2bdc8d51f4515665088d8d13f5154e39c83c682ff1bdc0bf454b844227ca29bd1910a5e14e477e40e79eee243c2f240e381ce038c00f45338b36240c7b544ef89de0142292c3cf079a3e0a277c4d502d110262d9840889db176421d449b8baa10ea1e4c5d5081108861e4849b09ba0884254854b13a50f26292849b0b4614dc2ac822107920f3c1e6858511aa21ac474935309de13b4094873913d626ec1e385328a4b149450845378a4a088429b85c50b862b1229bc5250ab2065c1108a270b8228d2292c5250ab114ce29b87951385126e29989cb09362844292c1970a4a269229bc3cf079614da292c027141208844f589a70f12172c25483cf07960f342e189d30b521614303887711e6471c29289c31ac616b224dc5590aa628044f18f71032e066424d84a30b8d126e31083cf079a126c2e0858510d6282497a89748aa7156430f84a9032e154c4d283cb0af617c230fc22113d5154e2a989d28be30f3c1e583cd0b821e2c47a449b8442289c24d898c88db0f241e680b10b4e11b224dc5c50b4e126a110c2210ab314cc4e542218c4206642ac875b0332169c110861f12e908862d38199032e0f3c1e68221133e266c4ca8979221e42e42e286a10c4625fa110c5a7032e0f241e783cd016211b447088d7044228c42e28ae48443065c01382208ab306640cb86210952169c34585f10ab22a6450e8027221e2a7435085c50d0517c623083c9079e0f344cd868512f2443c2e286a120e515662d3819707920f3c1e680b108da237c47288e111a221ac42288d70ab20a3c2f886490d4217148878a308ab3065c4d285c50ab22b6c0138ae08ab30f241e58665085615645048fb1137517c61e685a7079202c423688e510d6211414785f10c931924572449b87920f3c1e6849a8443443c35082210d0617142578a2a84430f241e68ad50b4e42e42358221149917c62f886828eb7009c23085c71b1a2b444ca861f87920f3430f46858a66261c342868b1335171e2d485a7155d069e7928863241a069c79743218b8e0c822acc55913c516ae29091a8809f16ac26880e1009e1dac01545338a66188234dc5a90d35152e4f1854b13d5188e05c904c8be317144d245ad8aa62802299c533095e27ea29bc60720ad14ce299817b08c217b429b4533934a14cc0ca89748a6f17c44ed85371412169c1bc838f07920f347da86a108d6472c47245378c4628242e185c50b7228442d784a90792))))) (q (q (q (q (ReplayFast.packedGroup 6 0x291e02583eb146124061d18e4702be0aa44804a45909e067251ac1890339272e2ce8a3513962dea521cc81191618246444a35991e327c3048c9c9463418c1344a2d838e486c7a54a2b833a06249854a279f0e3f7c2a04a218ba63f7497e853a943b2ddc25c8bc494270e6c4fd4a119afe096497d4a099f0e441c85b81fb221a4a624fdca470a0d20de4fc89fb010a28049818bc717da2fbc41b8be294032ee45d78bc5106e2f0a4fdcbcb1822303c41b8c0493f32df45c38b9317224dcc41b49f58912164a0a0cda71d86050471c49f3977215545da49f189a215ac1e187dd205e1a12221c4430da927ae5af89e98a3e2dc24f2c06b202d278e132863104c1277670886c093b7310c6248bdb0f9e307a4ecc5bd16ed274e5bb85bd13a5275639a837293a72dc45ba8b690f9e2d824e6c4d70e6a25ea342c6852176496a4e5c51f1725251e2ce8555128d272606791910f560d52045c38712ca022c4b547df8eda1f7c9958fae938700fc7e949c191ae463a319c0c513190fde1fa863307ed26f619e831293770e441c58c5a8aff15fc87149b98aae338a4d7c55718250c262da83088cd742042ab866a925f159498585650f4a24ba4d5cd2526a635924d4d26504d1246e2c484d71012246c40549a58c561a1a4d1c6050bf21e943c287ea83631b248f188790eba0c4c0d8866d0e49267e60f884517b5266e6a588451a1d265e9a98b2e932b2d3c5a5851f164d264e5918b430a3e2d024c6c16908b5262e6778ced229e339a4c3c3790b710fc61f8863983aa18e222dc45b017e007a4c2d02b15f526061ba85b892ff08ec4e049798b7e41021dfc979077e2fac19a8bc68c6f18dc4aa4979877e2f724bbcb3b0aae2ce24bac3911216495448b42278cfe089a4b9c5bd0f12464a4b3cb311e1125462c490348be7254457d43bf8be60efa4aac29d06451b0636886c10045116e22d801e92a3155c58149458b36165c5a6493fa0621132466c76d1ea5217e4ee85e4880b477413040a5888e10f4029409382c6024c2f580a480cb2fbc1938bda8007019420288cd10be000a49ed095185512660b484d909324cc2498c6710cf2008a362c4110f4a1502066c6c5058a14fc26b80cd0f0a19b43f548598bca2164084492f89a20ba434283ed192d116e2f5845a8c3313442e986190a8a151c3c491949257008c53290f69253135c39b49238bb6131248fc3751ab9246e367878292131b247aa4903988e155c61549018bd60dca47fc7470ea2309a40ec363103a42742d988f311430d8c40e842d0bb622840ce48f583624c12450c8790eba478c94086c9074633e41e292030fca08fc98286f9004520764b1842d11fe08ec98a881d01fa28a240ec81d11ea0d8c8bc85db15fa22847d888d491ff23d441348f9869a4c8247ac81d06c60afc2d988f38bb6235240ec963085a334c21683a319f220749a08826903b0d8c8f1881d085923a63c48a77051523262de8c34914330d4474890b11423c6c6aa90771a55209e2ce8c35104e2eea450c90b121a3c6c431884511e63472425c3c3069a4172411c13f201520761d2872c8f330864616442d834a128c21646ff84da2e8a216cafd17ee10b44258391119110b660a8afd17ee10b44119272885b2fdc1b181a50b5e2bf445082bf085a49ca091c123050d1a7e37f869f222e161c805879f0f3220740448ce88223478c08848f39a3241dc67e481d82222072477c5970b323542474c58d1829239e1d885d909b523968f183371ace06d43cf881c8d1b2374346400990be002246fc59d1e25236e07e8a1691b325f461a48d78d9e1afc01148d5843223462b98ed08fab1ce40d9926d0fa9233e2cc851e919349cc60a47cb8f121f2c8ea91da8cc7198c355871a918f1b8c3528716918327d48d448ad8c360882304d2f51efe1822455c39124e51a4e1bf817687cf16fc8d6418f8baa063c40f80310da21dc41f344d58d42498a216c39108590886110869289a706ac17b418b8bb2014426a84d30762062a451cfe711fd228657e80cb10823782414c8851099035697691010e4e190c06a811910522132440c59b0bc63dec86e4853870a171a420c0b1015e32fa25cc5bf108226f21b1c4b9186509ee429885504f6218c1b1901c89732bf400284b91102128c60a46ef8e4e1bba440c88116da0e3c2d289b10d5a12bc6174881a39a2e8c3108bbb229e4a8c617487d8d021fb2377c6ef125e217243bc391071634ba3abc61b0eae24f441842219256217204fc221013d04d611081348e7b088439e4871844234ca0d5c221035520b6110882c801308840044835844220d242ec22111b1213611088e68bef08842fb48318442236a414c2211061209611e82e690470e3c1c68c528973001457e8bf71046209425c8c2f1052065c5b6827d10973e2461a4829a3822e8a412c82317ee001460a882512e630d40cb8b6d04fa10845d14825982a2bf48a78c2e90472fdc002882509462bf45dd8c1510464bd44308f1f1b1a47f461a4825800a2fdc61784a317762bf42d48c150d5a1d0c411c19716d91d0e05885528e7717b477a455381b2041442988551e3e23748418950885b0e346784005834a0014616440b8526357a002c19d15fa30cc002840b233630bc8e092131745102e0028c33033a2bf461a85bd081630bc2cd91c10bc628545d1440b8746) (ReplayFast.packedGroup 6 0x12601f85db1aae401c24384c50746117c30f85d30322058c22e858b109e43ec06692fb0092399402591450abe282498d89571da2111412f455f8b3a4bec05385db098a162c803803f21f6033447c855f0f363e742a391390bca2024486858f90c6296c4cf851f0d75157e2ce858b045a19d42228ed10b1e240c3c48025142632544c58397137100fe24a803e888718b416d43dd920a12741ee857709ae4cc21eec49d0b9e3d74482914686bb477c1e24047874a0d7201fc0cd200e176c990803f148a0d64023871d20d22472023c03f008e397404d84ab088e123c2ed9007264203341ac83dd0086074c2af8313259a15021eec0cd007e176c803932106b2011c04d84ab088e18742e7826104d20dc41b7819d032228cc16d862d14623ec412cced10416255a023c48f007e176c8039321019a4bec5228a0906b209646c686f30df212ac38f83dd04c63f4c1b8804700960b6c033841d1afe290a12cd2fb007e176c8039321019a0d6412c83dd8786185212cc0cd007e176c803932106b22824262848f0b9e09647df8f5d04be13442b1853a84bf35fc4e142598b9e0e9440f870306ba06749848191088614bc226403f807e1c84803874914da005401f801d014e176c47c93210b9e12ac24790130cf2096443d819d0e920e8c142884b0a8e21e4112c41d0c0500fe2ed90072642131401f864d044a19f4189871102cf08fc917403f94da122424785db098a005480388f90e92173c066803f04be097433c844702ce3efc1ee8f5d14ce246c29d4167874a0a140ce403f891e176c2628a6d002a029c80388f90e924c842e780cd007e19e402481cb06263efc7ae890102ce27842a085450b3a151c48d867086270e943ad41e79392021c0f3403f807e0c4a536c5db14e21c7c132826906de07245364a718bb6401c9908a710c9a0894327826106de08fc1ae871094e3401c3a485db2642173c2628a6f033a0f0c0c8809302c6072433c4a6f8446023c130836f14db024c0ce430d861a451a535d28b25f529a62ed91470a76051c2a382569387255c4e147358b32465a301c7350c05293e33d90f308b528462e78fdb0cf61c3470790150a8907de0fb867a82f305e452749f98bca2434431859d133e44f45f149ab8bca243443189ab09be2faa4bdca1113f10c16182897a94cf16cc8074a65970a2e348a78b90948f147c6124a1b988e2f0428f8c3e9423155c7ad84b9177127e67ad84b9178127c62248fa5040d272e6098c25229e30a24d4cb9121022e1a4abce35171d024e723815f0c3e117c049464f8c4a4d6a207c40f0c9e150228cc5191f4a0b72039c18900e51f0624885cf031245dc2bb882b0a7a05a406289a880e7255c48292c900e63f1c7d987c12159270e2f2890b1e3626965c68b7b0bd22e4a03ac65d00ea451a4d1c84f252e187a4cdcb91172618245c2498d9fbe3e7432b902692572434431899f232a44641cb8bb0925331245ed8f4f188d14466ac8498812b1344038806d012901c602280410a2101b6036807121491aee8c18bc2801b003435d8ff8906f1ebc01146c58ba61b123cdc5cf093e33842c78fdd0a791b160af85eb05091aee362861e8ce3179448688630ce21aea114cf8704511cd639a886313351cd643191828ce31a4c33846c5810e286a142c2ed13aa14ea114c285045e269411446718ce244f48c18d008d77460c0bb837f1a4d19e611681ed1f3919c666f934318ad19b611189c304d10c4e1118fd282cf3fe400a816683cf072c11641b18b7a0e6c8c940cda00e176c066823b1a3e334c079d33f0339033680385db264203342b580f322f21f9c43c892281e7401c2ed9321019a15ac803835301360d3c1a485650a8e0a3c94d8836819b401c0f385db033a03340d8900701e6334c1a99295069e45e414787c50bb60e8c262840d1fda48ac338858f0b121cd40c48d5710161b8412d859d04163e145098a4681e71e6c33c40cda00e079c07984ab200e0d4c1a780f3019a19dc33687e10fca0c4c49483710e461a169b18264819b401c1a9809b19a64a541a780f30bb6033419e83f126fa1c940ce807d0c710fc635d83f08c730cf42e786f30e3e123c17490f7137a24041f9863887e30b1417487ea819b401c1a9809b01e6176c0ce85cf069e176c25285b707e20624066937c87e30e8c1a785cf06a60a3c0c889f907e21c9416280c887e3334c1a992950746173c1a784890b2628444ea40f3a00e03cc0f3c5db264103ce2ed80f30339059e566816681e7173c8038cd306a64a541a7828f0746079c20680f309a242947f6815f03121a144f88fe125dd03ce8038cd306a64a540f384a10746173c1a7828f0bb616dc362848b031203e4079922b1ada007c3f083f10d091b16803834f0b9e334c1a9929503ce103487b84a107460a3c2ed819102be058c154925b1262268c495890107e307544e5820b9d363b4c1058e6c83cf401c1d183530bb6131404d807d14ca173c24a84910312079c87b86c5105615043608023131a1f743f083f094cb173c0c8815f131a031497d4a618fc219c233cc7a50fba2982338c6790ce227347f64a63808a4d12530c8d7100d297e6128c4126ee2f5252ed1532681296e53d8c40845707241154a57847642b47aa4a539f4a0982527cbdb09be2f1a526c6091881291e26f8c768887291c7e9862f0885)) (q (ReplayFast.packedGroup 6 0xc11182250bb605042bb8da7020e08440398048820f000c2f985e5121a3c944a286e11fc23efc24a877d03ce18540e88093020e107c58341e7928a2c0c5988f0d03cd08962ed806b038a05042bb84451afd088e1e185cf1f5a20841ac831303a635fc38e90688283000c2f98ed080db28cc28a406ba00e000c036917902820a3c035406d8bb607142e7900700ea088c268856502ce27847f6822500da28cc22087dd13e1089666982252641088e0019007051e334c03a89450446026c11683c507120e8c952922b0f123254583422d80062514803828f069e2c1c2de85e3132a24347928b05212a2bc2111c003128a401c14781c50b9e334c03a8223081a15ac87b8b070b7a08941e28d8b074624c4574845d22563e8a112c56b081a0d3c1e18a61127e35fa111d007038a176c9908003200e0a3c75f8ed1128a1fa46bf852b132610742478491042310dc57741fd8ba21a3c85885630d1218ac327862507d2189c131851521aa08f480641fba1523c620f6c84f260e268a0f3cb331ed62d4a0e2c00300ea2baa0d8c39b16410646374864482d348dc144407580ea401c3a48191120a27840b441918bb6401c00188f9013a06264c28e3882f302744c2818882cf176c8bb84c4814b3e1c8784075a00e176c99083c30bb6401c0b488f9264205e420685cf02ce1d240ce819102c6029426885630a763f7496692ef00ea1b140e4808f0459029680385db033a173c0c8815f02d223e49908179081a12840b38749000602744c28189123606c46ab92ef08be202c404861f10960724156825d014a3fb20d8c5cf0322057c0b18fbf1202380c0e4808f24b607b438841898db62c0c5988e4082f312842e78749074a207c4108703008e067433e82ed03ce08f49bc8a6e82d3248c8bc800302ce401c2ed88f922ee39842ed857716061b6c4b34167a00e176c2984141968a3dc472f4107961a2c2428f8b1081f328d418f40cd90f620cc1314075887e0714287406b96022c1c28f8aee807f38448ff83588007176c0ce80032546176c0ce800314ba00fc8038003262a03342ed8057a3e20d3411d8d6b0d220e847ed867b149e195c10d82a702ce008a021c23b00d608ec4f28a52807f000c01f80fd12c500fe001803f14ba258a01fd00700063e2498a83a104760334830834d13aa248c206803f14220dca01fc923200e000c33d9315043637fc053834d047641847ed8f890742033420689d50dc2173c24482850b26151c2b185950bca26ac48689f910c605e2001c003094200fc04d8042809707f485b86530e49010e4b18003094a401c001803f019a010a024ce9b263608447699043081e417a021c4a10746010c0c483c50ba6176c347807522ee15dc024820b1da2049c295809d028101262ed91770aee428476840438ba6064497d815f02c618ca01fc0030942176c0ce80cd0bb6000c22b85cf200e32342bb8749007e241406880f90b3a289c02190fb09221f0441591470da205a42e481c9045a01fc42f89030b7a041a021c4570b9e32342bb8749120a12741ee9331062616243688510807f258c00184a10bb6401c01f84570b9e45e406683a30322323447c815f02c61b6c2ce845b1ab21b2c23e85930a6a176c2bb87c7143500fe2e783a510420c4c36881cb1ab209a405f861f0339000e2ed819d000612ac0218189000603342ed803f213a20142c484910aee4cc201fd00700ae026c2ed80cd008606242e9807507460f1401f90fb0092049c0254049a00e176c06680430312174c01f90fb0922451c3c4804880af000c25590070bb623e43a480430312000c2e9803f21f60334248848b228e1e24024887914ce0ab2024c59d009206c44cf8f61125101265e28bb70c122f0a021d0070746174c0c88163109e010c0fd80cd247e000c1e2803f21f629ac72e8615095601247d8804ba636266a024c5db0aee191c82a804582823b42021d0070bb623e410283a300060f1401f90fb0956010c336821d04461b242ce80490b7a284c2f1890d14f62f0a021c003200e12ac2ed88f90746174c0c8816302be213c1e2803f21f6033497d86df0086011430f89010bd6117c2fe884b093e0fe42968514808b134497d80a7040a0e8c2e98191078a43ec0e480450e4619bc02b8263047e0c1c2ce8049142616f42f1890d10c61aea024c0490bca2434431899e809330442ad8f84808b4bec02581c9014e0e8c2e98191045a4c1497e8a210a8e0892021c5db0b3a15dc768890313e6284c97e879a80831ebc3db83048007401c1d183c5019a176c02080d10312000c03f8491098a112422389e10bbe15042c489270932010c047820b12ae217a001c0410312401c1d183c502f600fc87d80cd0bb6124426280450092049c91f82df0832146c76580031ca9049e0e882c3059a049c0b440498312278406880490ff2027427a81690b3a286c12c85e51222215c08280a7014a3b4212cc9e10a8e155c2ef891b13950126883931b1385011680380410312176c26289e10b3a124407c83a30ba600fc87d80cd0e9223e402280490392414c0b4844d09b2151c2a285e50f1224aa024c59d045a289c8bd8f9d0a8e15142fc85e51236243451880a70b1d011633a84450cfa27342ef4041a00e0e8c01f80cd0bb6355c427858b08be187c2628049008601040228449088e023c8a2929504b1) (ReplayFast.packedGroup 6 0x20ec47187190bca197c2a384e90fe212b4609832503460eda086c0ed109e2f841bd836507620e349118c1b0a5e19ac1978c13021a086c39c89c902520fcc28a410780ea023407683b102ce024c4278179020e3fac3d08a550dc21c0c384841317d20724268856505d23fb40d181e70bea2f520f3c565256245341f98354834721ec0d141c98bb6297c0e881c90bca12b49c841c994b62432083c0ed06ca0ec4911852f0966033c08386e1082630fc2ad84ad1815023607683b102ce024c014836502c601d41c6884f02f230741bc81e71fd6295462086e1077a22e441d87190cbe12b4607866917220724046867883cf03b44278bed06ca051c1d8838d244631143c48347065e12cc45988b91306310444c883b01560bec17c8663118e0a6414b81aa80eb01d45d941d59102437435a858120cd01d6803807502f235140fd8c0080eb01d40bc8feb14aa1b845f98bff17f60e1c7484075a00e05e46a280ed109e0754600839b00e907560bc81d4820f041c70b41d589662fcc5ff8bfd03aa19ac5fa41d581da2ffc2108b9b0762059c049838706ca488c2978bfb139243d40ea83f312ba09a441e862d1b0a48320bcc22302f2079c2ed8259034a03b4427825d178904f614f80c1027909762de8bb7176216741bc85e3121a245c431883f02d24afc9a7891f014e0c941968baf16f61db45164259844605e40f3900701da213c6728bc517822ec42ce878d1929088e803817903ce088c1bc859d25ca0de41c68971077a04a445d82b311c630ac2f285550459088e076884f02f2079c259859d1436088c1a388b311763c6c47190770bca156c116c4ad1821088e5f785bd130d05e60bc90070446079a112cb95176e40a45d8422381da213c4628bc117620d1c45d88e30bca156c2568bb482f3401c0f3822301da0d940af884f118a08942d98a6723f2117c12285b309a20ec44628379043605e409488bb11c617942a385130ef24172112c37902f222ec47185e5204212b45ce8a03180505e61c6817907762e641978ba88447088c2d982be844703b4427838d118a0de410d81d9077e0eec45d88e30bca4084256844a84370e344b841e783ce2eca108cc01173608362cc81fd8b7a24642f141e783ce401c5f98c010b3207ee28f84b317f5079e5d9918d17e62fec0f381ed84da2e6a0f3c3b1118a174c803816701da0d94427809323ea2f740ec83bf06ae00349148b80801b023400641d982ce0ec4076809303a209a436789c8838b16f444041b1978618f45df4179871a37620b4d1b11729059e1d880c1017a042c30f41278eee201a083d19101a20d942978ed081e71ac438b40a587060a4c51b4075992a2f743c68bfc80e7166442a885711ba2444873405b877e46f202bcba920ee2e62020c42900b5000e80380410bb6000c3a480728007176c803804107420f1400180750476015c07940759a3e01ce52e819c8007010403a80410bb6000c8a9819c800701042ed91f100823e242e790070bb60e841e2823b00063f6c33d870d014a041c47c835d23fe4cfc82c8f811eba235c8a38e5f13c201cc5834107a00e010411d83a1078a173c33d8fdb0e1a02941ac821b1bfe46dc0018f890e0e1674083830702ce17cc03e4107803a401c02083a104761b542fe91e4814b0e841a78d1f13aa41647c085450fc614f203ac5db25460672039c0410006401c7ed86e100e6137c4bb4073883e01ca024c5cf1f0e029499840418bb6067402084ab0006401c02083a3078a01241a78075100a36343fc85db11f2041c2ce8e610bca24340bc8905024e07140b481b0838b29ec5ac4179960e05a45098c9516521e345904049808212ac80380411b1a000c03a859d100a176c0248cd302ca29145838e610b7a17844868f2502f20e6c0d8c4910c31012680380411b1a000c03a859d0bb601245838e6100fb2c0c89e8af280930e8c1e2856506a6012404d807d036228ac16287e126f906c61d183c506a606c433b87e5137a1c8c3f08fcf06e21a120d8c33d0aca0fc431c872483133c940fd417996522cac8858b1e82cf2d5c5a78b370c922cf203ac0030082176c03a81410be612ac0b34169872e06c20b3c5771da1050680385db069e4c8203ac09d00e9041e88381ec80eb000c0c44073961e44f4585406ba58a1462026c20d1d71010602085db00ea401c504839f009a01ac0398a670916041a039ca09073e0f145048341123601ca035d00700ea0104504839f00d6134403983c4820f07b40ce40739412173c32e902506161512035d00700ea0104504839f078a0134803807500822824001834102f1013603a80411412334c80340498b9e0cf40b4404180d6176c03a90070b9e012402685b3101247e401c8411264216cc40586cf1f6213441e18359008215140398a44809b401c2ed9321200e01d403580490786000c2f981c51da240fc03a80030be645e44918ed1088a35fc03681d9009a0622036d319059e201a024c5db200e4c8402484d100ea01ac00181670ac63fb44f0900707860c3c1ac890500da4b34108406d93c2158c20685cf104207f418983e90ef601b4226404980d6000c0e290070be6251402483c5074a0e8c1cf933715de2c042f0890b1d363c6c0f290cd167901260358075028240fc2ed806b028215dc25085db00d605042bb8445200e0f0c03a806b038a))) (q (q (ReplayFast.packedGroup 6 0x47c2f2890d1e4a002c2ed819300721fe41ff81b1073243bc4bc814701a2173c7cf801713f624a200bc65d0619002e00681930b32002c2a382cd023e17447288fad076e123c2f8400b801a002c1d285e5121a3c9401c83c5069a06c40c985d11ca21b842f2890d0202045c08a848f0586005c5ba8313039629ea00bc5e5121a3c944318599073243bc4bc805f01b6005c12381cb0c9e09a4317841d14b6273c2928c0e802f1794488883b121a3c94079400b87e2003401c85db03263b442bb84d107fe002c1a68599007217944868f25036243bc0a385bf002e1e2488c89da802f173c1cc897901a2176c1f4810d1f0e10da005c00d0072064c1ff859907e20b141cc897901a243bc0a385bf0bb63b442bb84d10bca242c08b85cf04520fa41a992cd25de10dc4c6865b250a005c0058fa10bfa0fec34385170462107409d81c7079d0ffe2f2890d1e4a16644f583f398da18f463543f18e9200321dbc3b70ab62d9c2ae8bde876f2dcc2ae8bea87671dec09c924c81e70c1407983b3172d0c4e2f2891110762434431831301e62d721d9cba91e9e2eaa1abc11504d10cee31e8baa860b2e9c86e8c4085f71ab43588baa858b17944868f25036101263b6918f25021d541a7836d10e500e619d800d007201242598963074633e404d80031ee2176c66993210eaa28242be81db263638e45c3813316f903263ae802280930cec02481c5058a35f41cd800d059a00e42d9880b0d720c1c4048763100a3ec42cc85db192a1e2425980c8838b2ed42ad8bc0809300e416284b30006032c02482fb1bc1012619d85db009215dc00680390b6620243b1880b0d861ae40118fb1038a12cc001859922321e24064c5cf0822451c0ce83a302be059480782a908be4142024c00d058a0cec01c81c50966000c06585990bb637cc0ce82fb074644641cd83150f121b84182884f1c8e385c06482730b1201247534305833a175c2488a35228d07162f2890d11ba00e419d85990bb612cc0018305019637cc2bb85b314ce2684405403986760b142cc80391ee2071417583570a3e27ca1abcc110aaa30aa175c5db2721071619d85db098a003401c833b058a064c2f28f71038a2f142e7890d10c6242c78f8b77185616fc1cc91b126a606145d68bdb028e4ac486c89c10b1210443d28544838b064c2f2890d10c6242c7b8859905d6147c6128b7123624d4c1a981c517aa104495889c085d7179448688631ee22ed45dc81690f3a0eca01cc33b058a166400685db0072131408fc193023e30442ad8a1a823f0b342a385bd0bc6242c34189ea80730cec49183b70b320bac006819300722dc42d985bd0bc2242c1a985290d0500e62cc81930a3e2d7c2cc851f0b7a17844858f1f0202146c169835725da45b4208805f14ce113c01c811f1f0500e62d984dd0b32178448688dd089e11747c180390e52203426786a110a2400423843b786760bac0068193058a0edc5df85990b7a178448888d3176a286c5af8bb907b619941ab83ff08550ede175833b0bb615dc16285990a3e16f42f0890d10c6309460591b126a60f6c0e28bd507ee3af2175c2c5178a310c162833b076e00340c9851b05d50fa61cc8a6887bb46c465a43cf879a32f2175c5e5121e20e4488883b121a218c2d985991822286c5bb8a0d0cca0e64896825701ba036c62786a1101a4ba439c8bdb0fa21f64349937f016e0bac0958008878730441ed8c2a876f0cec2ed8577058a179448688630b3230445e28c2b236207141ed879d1de90cee25582c5076e12b4001833b0b32287458343b7801a0b140c98003076e0cee2de85990bc62434431833b0a3e05a219dc5990bc62434431833b22622e9a1dbc599160e0bec5d68389a25244c4433858111c211c43588c4286a73c6c78f85cf22564bb41a991a886af16f42f1890b1e3e173c89582d325da0d4e2c887a8867746c458c431f8b3216f42f1890d10c60c4c28f83cd18990c4e8d88c50861f064c4f443058162459a17dc0b101722c7217cc39b16bd0b1600685db051e174420482c505bf15dc76882cda04230342ab8c04858b0b142ed84ad03390b1600685d1074a207c2048e51051e064c6c68003058a0b345dc855717810b361668557059f30fc1368ba8859b30941368ba0858b00340c9800301961b842f28911107628fc9c980f301622bb2131c5bb04c50b0e18990ec855b000c45042a78baa136a14cc38f13750a5e001881c851308ec83040c98b9e0322142c3870919098e2cb84f084bf0e3c42d425d870626da12cc623044a019c2c488070d86022419f9218844b019c4044223a3622eb20fdc6ad22a1079e28f8c1883932f6c28f8bd4838b2e9c28f8bac82f3046404f41678d5a1962006c00d1bf10436256848f228d0236984833e80eb2c5459281c516590036803807502f202340068bc306f62edc5e285bd040612cc5df400d81da213c11280ed178612cc1b283b1109e059c0498bb717622efc1c586ad06760c94196800d16f50236046807502f212cc2ce810d03460e349c586590d5a2e7a0d1cc1914062e9a086cbab14063072046c08d02f2167403a810d034612cc1e78c4283470e3428f86590d5a307a086cc490a3e041e2598c40811b03b41d881670126167403a838d109e02341bd810717c204347f587a114aa30643708e071eb225c445c88bb0e72) (ReplayFast.packedGroup 6 0x84c5b58b610b0a178a08fcb7716e6047c4858f1b20ee0c7c5b141178016011c5bb85bd16ea16642f18881121a3d7c5ae404792c6045c1f3804700160fcc88d85990b7e178c48b883f121a218c4858f1f079e0f345cd85e707a225245bc83471c66051c1928b9901a23f8a1f9c3f3022d0c163178796808f0a3c00585d10b7e16641f985e3060a24344888fad1ca21024989886310761b8438283cf06a6011c1ff834d024e1a8438a8667079a2de21ffc3cd17322e5c3248ba0860b16642f1890d1e4a0c121f9d0cf00150f9e08b830f00150f3e8d88ba886a746c45d34117822e37e2189cc4122a22fea08bc3f30b7e16642ed83130006178c08b890d1222310c5838bad11ba215c41d83ce822f0fcc18985bf0b32176c2f1811712150c4e2df8313235a243443182230b7e0c4c8d6890d10c6002c1a9821313b62f6c7b8935318550d4e005823b0b7e0c4c62191ad121a3c9443183a10b32176c31e8c49063e2fbc1ca855d12f2051c0688fdb06a6135c1f3873306e50f9e2e785450a7e125c5338ffe86a719ec7ed865704760e841ea88d7014e1a4c5ed91df26290c4e1f3890b1e36002c1d082bb06e23c7c125890d10c60ffc1898cf906a50ffe1d082bb04763c6c78f916d25da04042cc826b236246a43c48147135a015c2ff8b970d264dfc097812b013d0c16182833b879a0cea1f9c4b312c50fc61a6931487d31bec8f443cf81661ac423881050e2e113c06886e11aad045e08b84c486470e9c7e3418387420c1c1e786fb0f6e0c8c145814703050f3e7d8830703f207cc1ac411f8b32047a1dbc345206d0d5e35890aa86a73e041a94115822a2422074d24323be1b3c7a191ff00c603a450b431f81de0042189c34906390c3e2e89116861b0d0498a42f185764d1a175c3a104764472161c59911c622c4873408d811a0b0a162cf7f233902362e883a5103e1ec43d5808d11ae08fc1ae42c38ba20e9440f87b10f56102414788d7100e1e0c31a8356855f43642c38589069e4ac43b68f7113821d543d2836d0fda1f7c3288544846346c405c8c6284530e1435a91b101722184433928f114e223415741e790d244a20eacb971742251c5ce40f38eda4ac48c7834f0092022434087a50fd900e633f84f6801b0e6c81c400b80162edc2ce80390006002c00685cf15f22e7c0798c190a3e307c1478c1b039744a48e08863183a243420489af0bc903ce005803900062e7c57c800d1b1a307c03ac5bd226100e60058bb70b3a00340c9800b16d200e4006800b183e0a3c60d80750ab612b46014075801a00e40058c1f051e173c2ed90ef028e01d460e83c91ca2102425685890aee123c99840758b7e17844868f2510c6364c06e80db21de002c2598c1913ae04041ef852480731674259800b03cd005e1a087a2801700e400b8075001602cc5e1859903a9002e03a8017001600e42108b2a80eb005c00580031729005e01c800b002e01d4079910904da3102079c075000603cc5d541899752155c5d040f3a29e2e9a03ac07508422c1203ac00315d9005e00b800d01e6005c00580030072203c2de8075031222045e141898c12328a03ac0751655005e00580030072003400b828f0312072c5d691091891072e01c800b002e0034147818900061634486886321d640720c4cb07000616642de85e3121a218c09dd1b115d9005e0058003007216640068d8d0276005c0c481cb045212ac6be42298b320e6c2c68c951216243448887891e36218c42b82c32252015a0e5c5cf1cc217cc583840d09a20e6c4b9853a8313005c0068d8d001600e41144017827600346c6800b0b3206240e5897b0972134400b8b771fda0e6c4b941cb9cc217cc5748ff1160d06260068d8d0016000c01c8599031212e40e58b5c827700346c6800b0072151c09d82298bca243443180030b3208a4118912919b508c62f2891110ae2434431859922321e24161912904610b0e0b2884f0bfe03448e986990c1e32ba118c5990c1232cc89e8cd88453000c7c541cba2122dd20c4c00b000600e47c5413b8016258a08fc9d90bc5045e2068352801712b400540f39b1a2f12005c00d0072002c079811703262d7a08bc28f178a16642df85e3121a242c78f839d192a4bb43c48147022e151c4f98951050a2f0a08bc5bf0bc624341478bc31da21594500834f0eaa0db485140f3801a002c14780390b3203cc2598117061e04ea08bc5990b7e178c4868f25022e310c31e8c48822f16fc2f1890b0a8e147c34182ea81e7003400580390bca243425980f3022e3c94147819307e5045e005800d022e0d3c07984b30bca00e42cc851f121a064c6348189063d045e07984b3001a002c01c828f0326274a079c4b3023e0034005828f0072045c1a785e5121a03cc2cc851f0bca243479283050312310208bc5bf13b616641cc897921de147c88c811705e22fa209dc19316ed047e0058cd30019045e2f2890b0a3e0c5413888a7070e3102086cb7521ba2d72079cc491e4a43740c48bac802f2dcc2ad8b66801712cc2cc800d0326005c0058547059a047c1db84d10ba239440a3848f0a79002e079800d0ba2394400585db091e1a3c24481171da215dc80784ff083a2e0c60690ff181503ce00b800b0bb600340c980390b320ffc162839921de25e40a380d10b9e282421b92cd0219005e00685991f5a)) (q (ReplayFast.packedGroup 6 0x1ec0ca8c3680f701ec12f813103f63004583829924e507ee1ce81fb17fe0c4e9398b0483f707ec5f4914f15e507ee18981fb07a7453c57a431397f62c0405881588263097c098825f06260eae619838987123122189c5a506262fa45f78bdd0d5a0e744d84313862630d462191c710da18f21c4d2db17d90c4e96d8bf703f630ba12fcb7116ca2ddc5ba81d58d5a0e44520413183aa04c45f48bef17ba2fb4356839d148104c60808131188231245ff8a050b8a0de40ac8607014e02e405b8bc3175608ec7a58b91065a097c189935e82630e542d281311802192c62141318202171409886ad03f6271c31e838722fe254c44e80b71e3e4bb48b683138292027a098c5c50b4a2fec61b837b0842056492b87fd174e029c18986a108ce49ec452801b02621a6c45984e3184907560ea838909622f9a1c4c389096230ea1c4c4b1186e2fe40fdc5a506f6495c0fd42d1986e30ec4c88bf883ab30046218c4905320194525407b982e306460e8bf3183e2f845b485a903aa0e1c1c885c525b62e7c303925700f630545db9151250e306c350873905a22f347aa9187014e2e14196900885a34ddc193869b1825043e8c8810f0f7d089619287d480ab188c11285f900a9049e3b1877505a102263d6813f0112049a1b3cc6708f60d048c8869d0f6604fc03381270c62486a02ac6f700a9087614e821504390d662d98779265d08461cd9119115e1e443c98210809301240ce433b868a1e8a180c3a3054d0b5e1d28754821f033c378919b23220ec4395873310f20dcc12291e1060100969898623222e1a7c805858706b2009408783e88593445c2c3833a812f1db48c78345053a1b0c35c8873012e21f2024cf710eda0d3c02486810fea13042b8420d87520d1414e90c926560b5c92d92590592025c106415b90ea25ac0ad433b8c46208c361880a861f0ec411d924301d63cec1b285ad050d028e42480a3048a0c0663c836485cb15cc6f942dd842a0d0479f429b842a0d044a1424986be40720b5c16b07a60a741a08749265907ae3b6918f23c61afc0f540e590f2188c8c880cf0caa019a031c3af248608ec3fd90b501ca018c8b1893a848721e484e862300ce161c37b8e5083eb0a741d5834303e9038e14e877901c60b6a10ecf2510c64a4210ac1c70429038e09c813705ce038c1b2421598ce08f41d5829d24b6074c0e8813f05ce476c31b836483eb429c03387b303ea3832023c29d07520dcc11e925b008d084614d8830823b0d4408e420d904a140a0fec8392469070607e81c1234507a67ed831101ea07e446b417383de23a4698411d838e28b40b982dc808f0d143b692592656025c17390448017011c7c4800a808f011c00b8bf3183e0e4408e800315f2237c5cf411d808e307c2ce8047002e2fcc1bc800b008e005c5f9811d17c207a45b4808f25d62e7a0f4c047002e2fcc2de81e8823b002c023801717e6454c08e8b6883d325d42f141d5872207541bd925709de09248b541d5916637620e5c59b2715005e0238017051e075460f4017808e07f40018b9f15f207a460f85d11836005c60c859d039507f602381fd173e07a42ce800b03262da42df8c1f0ba2306c00b8c190742178c089890f183a20e47d6840926262f84609881f064a19242ab8789179a1f5c1a68667170907f602381e90016433c60f41e9808e07562de81d50006024a0eac0470016064c5b4839d020216f44eb826b0b3a465c2f18979173e242c48683831e3e218c0ba817725da00cc0bc40f79e9e254c78f92ed01ee45b20c1c1331c49005e00b800b04260c3c023859d183e2f342de837f0bc624344318f250d264d4c9bf80a718263dc460e916b1e5e334c35082b117c23d541cb8935173d005e00b800300160c3c02381830b7a024a0c1c047183d058e10a85e4802f002c18783a1008e064c60f85bd16d2306c1ce80170b3a25e42838c950bc60344370878d262a242c486828b051a2f8478f88630602090c3fc818302bf2f349a98c1281272e7c8988af8802f011c5b4839d0b7e30742ce800b0bc63254486878d1e4a2f848858bcd121a242c1a092f1002e3172047c3ad01d631540b1815f109e08ec03180931f1a4cfa023c20d008e002c2ed81d5061e023a0eac1e9041a07540fe80b30b320e240f4820d00ea07f20f4c1d5008e002c8a980fd041a000c2cc85db174e2e645d684df0b7a1634370890d1aae2374792844f0b16000c57685990676202c058908e83ab002c023820d03aa07f407e80030bb6032c0d281e925f629ac10e932083fb16640fe8b0683ab454c0018bad0b7a16344858f1b00ae068425580030bb6069410981d4841b011c00583ad01d631540b1815f028e064c4278599096608347c4859904220b9448c85e30b7a094c62142e597322eb41bc838b09be16f448a86e10bc60a344868917046620fc41782e5003508368678f93041a1b8460084df17b9083611d8f9300c6324414386e11e96078c96f8bdb13fe2fba0d4c38b09c9023e2e991a314460a0c38780fd1aae057c0b185390a5e14d4262845d08be007c19f808f147a447a047c3eb011e19f4226411f86ee29d41b38230808f011c6fc41178b7a06a42f140478016011c2e8870f1ca1011e0238b770b7a045c0018ae922622d7208bc04716ee002c08b811f008e08345ae411f96ee16f42cc811f1ee2) (ReplayFast.packedGroup 6 0x6fc04a91390e223b5c37484a9078502560cd85cd0b5e0c1c25481d50bda3b44213841b084a369c7658ed3012a105448941d595ee18845f841bf9d8616bc40586a11f6212a41e1839b0dd2258476b85c1092a213c216413197662f141c881308053066c1d485af10162024316823b06e603f41524001896216bc40588090c5a091c0ea805b05563ec40f182391d860fdc286931714c6414c24083fd08324a7c6d38e6d1bc200a41ad8205000206fa11cc3db04723ae43dc8e3909ce17b4768423989520bf20f1cbf515f6339493941d5833616bc40588090c5a08ec1d6801911b506a65af8bc1178a2ec45da85c50cca41f20bcc5a70e8504c65d9927315dd036600d85af057e211a03dcc4f095a3022010c7550175006e0108c171876006c2108ba4803700840ab8aff0036064c5b78c3b182e30dc06c8c3d04fa01ea06cc021187630dc60b863d12ba20f490681290d5a45fc053801b01b20e941e28f890176175487682d702624c643fc871d17161dbc10540d9986e1ab476a40218036008406c817918322e7c357819922fa2be20bcc01b01b217ec0bc8020834f10845d64105816204120bcc179030310845d341798d5a06640658df5229e041605c8aec81b300840cc810501b204ee0cb8b6881b32be460c80d9183e09f495c8bb681b32be42398f89176e036424a8e12820b0664082802116024bd4430886b1e3e257c09d819716e104ee580813b188609f48fe8bbe82772c042e589a71f122efc1cc80d92482060461781470f4230fc8408c250ac24a7485241058042066409d8105004206640bc4195978a154c583417982f2453c03d4179a29e18f45838aef12a6256423983a5134e3c7c447889910721b843c48195160605e41e2419582de0a3c57991c715f905e6192817915e21d1c2548fb70fa505e63fc834d15e62894575410580420664082813b832e453c5744105804209f40cc80211f12453c583407b8b8a1ab41c3863d22fe22744a9895d016e26cc78f883d25da45b40bc920c804306645828c1d00422eac0598c4105f617ec27e8df4804306645828021189230740828bc300f6047e2e284c2820b30746208199160a0084624819716ea169c058823b262a0e8415d886112661a4c5ec834f06ba0d3462286a121562e42010cc1d03322c141d28f891786008403dc19716e9008606c80b104f6041200dc01b004230746208bff187601ec0b78c4509622c1409d8bab05f6047a09dc13b0c422f0a09dcf3b17b249c419a920080f72ffc258807a8263071c7a5927b14620dc4221407b97da0e2c1898c1c8043006c03d8021182e0b444af883f1c0e3e245de40d5823204d2010c01b00f612c41bd80d518322be4010816f183606545db8e07071a22cc45a8f1f1e4a421460981a716d204ec0b78c1b043a04c20d3c0d92482060460a81470f6a0c820cac0d50042306457c813b02de306c79d81318eb22f32010c0d518322be409d8c1915f200845b48131010e2edc1bd8be107160ef445a8f2510c646443c485a902ea05dc8b58f2f0252029c05680a90d421aa43518739032a099c5e68a1902561d040d54195976e479c5c24131826204ee8e08b9e826300849098b6880430dec5f0838b077a22d479288b31e3e471c60a8f89176e03640c08147026215a43d089c5004104c660d9085034e304a06ac0d5160247345d3813117d205bc61f81951e762f549ac9270826304c45b8813b032b18845df413b871647345d380b1141645fc45283270d421b745ea413187160dec0988c3f1f122efc70380d913fa22cc2e18f1f185e06042b487a10042051c4e2413187160cbc50540d586f643d44ae895f107a20fc703813101aa49c4577413186f643d44ae883d026204ea06ac0d50262484c574413186f643d44ae883d24e103561c784e480f72fe45fd8bf3229e12c457a40218f42008200dc01b187a300460f8c43189218f48a7895f160e20fc0ca898916ed006e00d807b01aa30745ff8c3b07220de49398b0514ea2eac098819516e904c61c885c50c0e2f0c62c88b30779035609880d507a62fca06ac39106f6075460b89d715f216a48e08b9f18be48744d888b3116a1ce435486a31e36223c431817502ee04a405480d516d206a45db9153182a17044a088170c861c9c79d885d179a08e496541a987521ba49538813182a1e240b2884f1e520344609827926ee078c4aa8bcc81ab0dec2d48c5f116a218c0bb80a9015a05d44598f1b1e3e0e444d886a30d5248742e288c101aa3c8a098c13117f22fcc31e842112a62e6c0d4819516c906a678d8c5922062eca098c39103aa305c2d4938b173e04c40ca8b6882630dec2e28607176e3164459898880f730645fd8c37072212c49398b008037006c60b8c19183a2fcc60f8be10b520e441bd938b173e317c90e89b1116622d43508f1b10c641ec0ba8177182a029c0d38c1309d213ac13490530e75006e00d8c0117de310c0d48c488037006c03d813117fe22ac582413183aa0f4a03dcbfb160231045f483910c4247340588a0b177e2e9c8bf88a5064e08ec350918917a9006e03d801b032a30ea00dc131003601ea0fdc25f20f607ea12fc1951859006e00d81fb832a2f9a00dc25f0c7a257c41f81fb0d5a45fc05384210036381c0ca8ba524fa3dbc5de41fb83f6097e0ca8bf883f7247c0ca8bd28263)))) (q (q (q (ReplayFast.packedGroup 6 0x1e342e2800d12ca21bc44d881922da09cc17b403b86fa08d4013c749171606ec05c9301236100861bb934a801f003c5e9401b84e213ba007c0a109662bfa004c8fb0001001e2d28f6b12ba20f442240018036000460b80070012003c5de83a10041003e0ab8aff032630dc5b780bb04da2e9466982af05ae2f9c6168c3d238e1ba40ad40098002455400381930002006c0038c1716de30e461b8009174a003c61e8027074208ec07792b71f2600445f38f9b17a64c541a691df261200fc3724027987a0e742e28c39186e2ef488186e912ca25a44b5883b10ea45b406e80db004e2f4c76b87f9259a4b9c5f3402790c61ba42d389ef06fe4dfc3498871014e258435086ab0d4a099433082330bee0a54417400f879216cc05d87f9011a308c5f3860b18590026358838304da46c41188bbd10c208cc1d080ef051a1c3c15d8c3c800f00040d28001182e30dc00d8007001e00240cf401382460dca004cbf911ce30f41c880ed06f2169c1de88b3116a3c6c43192bf063202dc0558009177a023c00881fa801304a45fc837911ce30f41c883bd116a218c4598899111e3c6c0bd89ef0dd24a9c616801305662f9c61182ef26a604b41b48bd30eda18fc5c5927d03ca09e417a805f00120552007c0070002305c61b801b001e2fe41bc8c39004e30f41c88f1717f20e448578c2d011e004c4448bbc804f0ec45fc83790b4e30e48678bbd071a0ef445a88b910c620ec95f80a7004e0764616803b0d424ba493d8c23171648c42a686671ea249bc4a6403b80f630e2013c379219e2ef41c683bd116a218c45c883b116622640768e47028e17645e99353184616cc03d86a1101a1d8c3ba835523b61e2417688bf047e049c5f3400f8002067a003c001186e305c5d2825317f1000600d8001000e003c01e8c19177e009c621910f0d42065c0cc8b71160247f4058886f10c623744228bd51f623094933803a807b001c0078027033200f40708f71008a2edc60f8af9179a304c9a988611e3e47f409d4045807a3dc40708199000e003c8608739221e1a840138197008a12a402d804f02f22dda027d10f0d42430439c8007001e066401e80e11ee2065c022805b023e2d845b5804f16cd016e5da8baf1772013e05883db20da2112022caf1130a2bec2d384a926fe2bdc433886507b62384476846b0b0613ca01ec199000e003c013803d176e307c57c92b9027500f60cc8007001e443c3508027032e00f45838b770b4e02c40ca403d800e003c0cc8197221e1a8402284a9007a1a3c02d90ff16e61714027405b95de2ba42e2909e808b065c00790c10e72443c35080270e92016c1a6804480b71d2400790c10e72443c350802700b60116254804480b70f141b781c71e963ec42f7887e808b011402d82e116bd016e2e2804f25722ebc5d8832b0351013e2618bc0808b2c0c5748af115ee2bcc2e286650e6100f65758b7b25722d6a007d0c1221e18b42d78199074208ec98a837300320b1c46b81b7062207a40f982a9001e007452b40078332032c0038af9240e2e7a003c199019606640828de08003006c000800717f600f45d38c190b5e0c6c5df828114a100f60038bfb18860e445d38a75183100ee2548c0a800f001c01d8bf303da2eca01dc03b173e12c491d8af88077001c1298b950c4212c45764007800e2fcc5cd86b109622bd405991b110ce215c470883b021211bc2548bf108521c6a003c00700763e2460f403b800e2e7c01d84b115f203842d783911bb23c4c45985790b46066c25480fd1e36304c8d188170ed609342b6804f00561b841f0932719c1001e258803b04a62bb493983910716001c0b78b9880770c6c01d8379173e306c60f8391077a22cc45a8f1b10c642bc60a84b115f244a42bc84bf21a22da43c6915317c100ee25880070722266408288b510c6169c95f400784a62eb2000c007000230645df8bfb0c4212c45804001800e006c01d80e121821dac0008c1317e62edc5e6838d06ea4daa01dc007003600045db8bf3071a306c1bc83bd116622e478d883b0076307c3749103254e43944098b69182a2f843c481650ace4b84601403b97e60e341bc83bd11663c7c2d785cb007a2f8415f880910162da431686bf238e305419f881b0366016a003c01b0962001c5808bfb0636310c1c892731831001e003801b063616bc01d80e1101600043508bf3183e2e145e68391077222e441d84a92392300a01dc0070962006c18d800117e6307c5c28c1b07220f4419c88b31e3622648578c15007612fc5b4403b84760eb48a991a306e62f840a382912131001e258801b0b5e00ec60c8bfb1602011461f80e121821dac5ea83370e7230940f98673143e2fa41a58007051208ac07d40458636310c1c8823b14160cd41978bd506462fa201dc01b063600045f98c1f07220de41de88b3116a3c6c431803b18360384860876b02bd00ee8578c1500762da47ca91530dc24ad45f0403b9a5a46a43c68be080532ff43108b02800f08ec1d393648003000400d85af066e12c4404880b1ee218b4038801b01c217b4254809d0f8a001c04d86731c723b0c768803b1da5001e04e80448003006c06c85af10161afc404862d0962066c2e68001005204c404a800700e312a41fa40078952001c27d850507f207547688071090e06f46d340958262066c2d788091d86) (ReplayFast.packedGroup 6 0x16ec07a8bc5076246345df83cd04062e540f58bc281eb2eec2dd83790b3a0e4407a8bbf079a080c64a8b951786011c01240f59776167407a8089233e1384486802510c605a4940833b178503d63b980f51f622f0a07ac5bb084211b45ca8f1b041a023683d8bb081132ee42a48bba80f30ed403c811d01120e341bc84a702be051414e808d01ea08544b883bd025222dc79f82db1072089207ac00b06f20e341de80f5116a16ec43180e3982a46c45d1408d842e002c3e28219011a085411e80e2828b002c0b781450b762f949c3834682df002c2ce87c5071a151c2a88219182a2f941a389711b3a22d4094868c82bf16740af80cf0dc205bc0bc85bb028905e60058c15082630ba0b7c00b0f8a0e342a88dfd02ce30520a2c38d01e904768c680898f8a02242598fb1094e002c10c81550b3a16f41bc91190c0e1e2c617408d80161f142a88cf514063052044c089094e1674005838d011a307c62481671885022625e859d0111045e85785bd0aa244ea044c38d011102363e28117186600242a8911881130de400583bd1176238c9c088d880f30ed40468145071a01e408884a70016167408e8c3080f305140448079094e0b3c60d407981120ec43b688c5255e3dc440380cf1122021c80c86970db202ac318862f18f228ec1228faf12761c2c8f58079095a10746bf8b8281131a2c0444145a31a129c2ce815f00160e340a28e0702ce22ec60a88e312d90516005838d028a30ba0afc00b18660de40b740fb82ba253a046c3b501f6057c8bc808d02ab0e340aa41718b3204762dd8d9c811b12cc0af85bd06f2181c61f85bd06f2181c2ce88cd008e1db40058be9185e41ec0468965171a218c08e416f8b7616e20afc15f094e307c5018bac82bf12cc2de83790c0e129c0d1415b9752280c60d40fb81f60e340858155801630d40a2c5bb020f0de42ce8f7881f716f407d83b506f2181c083810b0966002c2de8c19187e30bc2368f1b20f62fa4106833b0ee624345a88c248217129c1da41078b7a0de4303810681f70ed425984a70b3a0de41c683bd116a218c95f939301f6042a09fc129014e04f60c5928c8277129400541318f2a41ec47b8f44811b0cb40464127846a097208fd07b1e3611b2088c3b103d5043e0e382d5214e04a439c8262821731240e58bac81f716f42a1860706ee2eaa07ac59d14710386922831c81bb105c91e817681b3259478d8536819b3d2c1a8863f027a429a064c1f3017703bc0db828a816f0ec42ec919102221afc11f82ed02160992044c055019e022437b810e81673a6c8868eda815703b472340a587064412050c6bd0d9a04fa04ac809101618b40b8408f894e0002044c17f04b1015631180550f0e1ecc044408d8722241a042c3af11ca161c889881f0e0a044203dc23b075e00440858f5513c6384446b81b503f21472038c86d238d016e8f19181054e15ec1b6805b028a0324403405b8b121afc46b880302221cda027c4510dc61a9411b8694808b06b40d788a680870e7417c403f8e8e0e043f9403d8f2a2faa01dc6e90845009e04d8cdc804b2ec43ca8bba803b2ea43c58ba2801b2f043c58bba801331143c58c32800f0e1c4ce4001800e12bc00040078002003400392a3000200240068007001e30ec60b85a505d62bfc0508bd304760e845b78f89187a0bc461c8cd31a3e4c545f3832500860a4c1818c2d17162f4c61d823b182e1c040d084ab240a308c60480cd0c0a17e43a883db010a1e146da400f84760e843648909022a21e498a80f506ba00749018a291095001e0048c17177a003c61d80250746064c57f80a117a6001c61c8cd30a624c845f38b8b064a4bd41c9829303ca218444c82f5028e391c8838e9a800f064c57f80a1000e2f4a012cc17001e30ec5de800900022dbc0128aff1b1a30f48fe869910dd00962598000802b420409a400f801200040068c17213a201436488790b2a308c39c800f0746064c1e28aff064a02840588bd3013a1a4c1bf81330dce2194149889717ce0b046698749037244e45c58269002a4bdc0ff8d790412389a007c4b303390036000800f000200240068ba5182e0df40128c3b0d6a009c7cb82330461009e5d28c3b0d6a0df41d08b6f09662bfc05980271872334c67c8be7171606ec128888711163c7c44b91c7185a068461183290ea20af2013c3a10e8e437c4a98d8d187a0aec1198a58804b2e941be80010012003460b9315064a00948cd8193187a041406591b110c2009c3a48be705260e5c8d7402785562e945c581db092500960068009262a0aac1d08ba5004a33e45c581db03763dc4611857d030500965b7800d001200045d28c17033a30e41be82ab074202e48d8886110ce219441e8f1f1e36223444b802717ce009469b8293187a17148b6878d06d603447d38818804f4c541be82c90e9230f45c5916d03760344514823304aa1a84403880b0e7216cc49b90f8801b00240068b6f004e2f4c050819315fd009e5d28bbd046a00345b7800903262bfc0138be705260e4c60b837d0b4e079a013c00906fa009c60b400d974a2ef411a8009182e003401d8bd3069e1d541b680b923620e0c433888d0d6e30ec35a823080770e6411a803b045230ea01dc399046a3dc401d8c23014a2f9a006cba51872002460b8001001e2ef41cc803b17ce0cac1498d8d187a)) (q (ReplayFast.packedGroup 6 0x2c042ce82970b76000c2ec85db010e2bcc01785011606178448688631e4a014c58284090ae623e475381e515d5014e2ec9081230618f48b58afb014e2be435080510316498a017c5d907620d3c0378d610e5a2bac01881d3040d00b600b8297200e000c01483b1005a0d9c957829d0682085c16e829b02521ce401781390a160634308402f8b7608642ce85e1121a23ac8518c451e8e30a2016c2970b76000c8c685d9010e00bc040805300d6154403f840918822fb42ce8c1d0bc60e4c3c780b112162434488912f10b22264478804f10c620ec06880d3203a4bfc331836506c200b40a3852705fe133426581aa80ff463400182970bb600bc040806b0aa22342035c0030bb2176c5f58c45081215cc10c88f900d62e3a029c5bb0bb20ec422b843b0b3a31145f6855127021e3c48588f1021e01440c584c70a4e051c1b2861101a203140e8813910be01fc029410f91e21e3c2ec843b18523d140a3836501a204b40878b908103463401782970b761fdc2cd80810bc6243448788631e4a20e497a9183241a3cbc8b58c1918362f8405381290e721a842a8878f04ce299419890be81030a5c2dd85d9010201440c581898b3618042f186a1121a1bf49314081a31a176c01787f70b360a5c2dd80030ae608642f0890d10c63c948c1920d1e5e45ac08580a702521ce43508267010201ae0f28e92805f17641d8834f00de04446b0802f0e5a1dc401881d300d6083c532410f869a043a017c5d907620d3c13f806f1ac2063c3cf872d013600bc3609259249e3a5414f818b1f8905c60e78e728147460c8b580a709a9005e014900702f2033c8c8870303120d04051801722ee12840b840b383ca02ca0c4c029200e0ec41e240f5831203d45d5418982fe19ac0c1cba1238230920bfcc3f23822ea20bcc3b10ea905be0b78af882e3176c16f40a38caa0ec4051416f84da2bb20b4c3531831054e2a88bfc825b22644478331144a09bc13a411b8b7a171a087c1c7021e0dc48c591bf09060982085cbeb21022f8a040c9a9171d00a6014807900d2064c25985bd17f617a44b588e3094e46b45f94075a0f62f72034c193180100a603c806900161674040807500522bf457a8fb115f6152488c87950f162bcc6698b02805316f40058029052e03968988ba2805316f489880e50736002c2ce80290aa21524085858d192a24343ca88631f62046c94082188217306c7b88c12805303942de859d223217843ca878b121a218c085811b250200a43fc8bea82370f3c04b8b988217306c5f98cd317c101d607285bd00160d8c03a8af515f20e8c2368f1b25b21d54581407580ea15440b486091836057c5f940758e260e6c005859d062a446437586ed0f2201d45ff815f001101d62de859d0bc22434431913525ea01d2072c39b0b7a002c2ce851f160230bc0729131192a2e9c3ca878b17d2011c61f40e5983229345804081801616742ed8b07183e300461a83a30b76178c486886325ea31247d8875511a901d62de859d0bc224347928315070e118c3fe8433115901a603c84a50216118403a80e502de01a4040829715fa33345bf80d7846a1a8412e4081821603948cf890d10c6020489b8b068103042c0728b070b6a115c2eb8c01175a0e8c21a8f53014e142492e912e80d30d8c583859d233e24344318f250236310c4858f1b122e16ec6008a0d189230ac5d68387230648343fe87ff099216840538033015204a409687390e9a1cfc35086a3078e099c442845517de269442688350356020406b8153080601a20b7cfb1021603942ce8363233e242c48689111e36218c79288d30236310c5838c49175a0e1c8c1920d0ffa1ffc05381290e721a84250928d04ce30441ec80df1349046e624913707be2d52072c5db01ca051400285b5023503967d883630a9e128460840758b3a0e6c03a80e502de16d408d831522321ba40b8878b174e233461f4171852e332a0b7c39b0b7a16741b1816f062a44642f086e90f161e544868c41187e0cec5f440e580ea3ec426e839b0b7a16741b180e5062a44642f086eb0dda1ba43c587910f2a24347928171070e118c3fe84330ead05c666b8d731a721dcc10640e586c616742a7851f0942302a03ac39b0b7a167403a80e50b6a05e408dd0d9043103962ce836301ca046c0b7c549148d01d67d8839b0b7a16741b18075062a046c89a86e916a501d603a84a11d89042e8bb800302de05c45d685b502162c1c48181270d424e220b8c5b5000616741cd817102fe0c543748ba682ff43640c44171873616f42ce81790b6a01d486c85f282df000c0b78bad02de312462191c1160d05be001859d0b7a05bc0b8817f011617a45d3417f8a3e331a0b8c39b0b7a16740b88179a26a0c543748b0082e301d42508ebe82df167428f8c4082d315445ff8c4502bf0e8c3aa41458a9230aa08dc39b046a0e0c2ce919f062a4464231890b121a245c37587950d66229c43184330422046c0ba40e586c616ec90780e482172c1c07ac407226d039689a8b0480f301e45d780790216002c1c68bcd02e22f4203cc3b500f203d4253800b023a2eec5db919f1216243448789171e36218c41c883f03be05a47888347178a04a45d883b1053a087410a925b17863cfc16d81f501ca0c9439c8b7b21fa2efa08ec551177503d603c810b1782002c1bc8bb71776) (ReplayFast.packedGroup 6 0x2aa0bcc06d16d505ae1cc85bb0bc2095c48581511e362fa49538bee82bf00346c680a100be0054002814d094e16740ac839902161374096813e82b316ec5b88b75021e2da209fc9bf17d62fb42a8859b0049042e28d8219027e167412b890d02a23c940858bec829b146c7d888f2829331140bf8b02828716ec84985e30b36311209fcb510b76146c10c85e10b3630a2096c1510ab9015602a9281012e1a2c03fcbdd25b6300202acbfd00aa01fa08dc599022d01562cb860b022e2f7402a8c0081ab30a461281cb174102065f092db183d01b65f192db1855017e0408005002a003403680d51b1a31840968b6d02360d3c669875500be305461a8be508da4b4c75c411b8732046c60a8c31186a11b478f8f1b030a46a486281470f1217fc5f2412d8bb63ec400b82430ff204762ce8c310f3230d489e8be481ab0014006808100da035408d80f3982a03cc5d1411b897a0d8a079c421186503562ed86c71f62005c4778c310f321fe45f2913d0e9501b600a8005001a020406a8b6d0b7e01b40798c2f1866043e356860080db03cc61788cf186a0e9498982d721da0d041a6806d26123ef485b820b171103ce14b84a71829035600a808101aa1bfc61740d5800a0054006808116da30540798ba3021e03541a78c2f0b3a30cc1c1823507323cf44a9895b12ba229c446883d0522093c9718174821f043c61740d581aa0d8a087c59d0b7e17844868f2507be30ca079cc2f0236258c2da859d079230d40c880d5896e248205cc4610402218c79291b122d62c6a050c00512c5023625082cc81030014040408996ba2dd45b5810f16ed0206035896280f308d445183de804b0e1c2df912d04ae17847bf802480bf0dbc84d829680771abc1c2803a809316741cc85bf04ae44b42f0805f01b624347928f3d0a95011e19d83ca805f0dec2cd85490f0100b605c8158804b017c06a8174802b00545d7401781e6012200ac00d002a001400b8b5f1b1a2f140128bbb25b600b2012cd8d178a002c0798bc3097a16fc4d9871300061f345ca401796be005c0058bb7177616fc1a791ad12163c7c8e38bb1073e0a7418e82d71789005e08d8b5f069e0b5c5e284a71786166c2df801700060b4c2f1802512160e7c0a14015800a2f044b18015178a010c2ce811700d62eea00ac005001a2d7c2df801500162edc5dd91ad12163c7c8e3802d8ff22ec200ac0150942071200ac59d000a2d7c2df8bc1001a1784486801517620a741a090a3178645e47d68fb116fe05ac01640158b3a00145af85bf0bc22434792886312163c7c4d98395238e095c8968bbb029205342e8843b002a2f0a016c0a10bfd005e5df8b9502262f0a006cdf9000b01e400b800503262eca002c017175e00bc0028017001a00b408e800b15de2f145df8bb7008e453c5e14047977616ec577918f1ee21a8404480b1058602044b5804701190476006811b17862bbc5e28bbf0b3616f48e085e3172a242c48682ad1e360cec046411b8b6a4362016c017000a00bc0bc800d801a00b40058bb717762bbc5e28bc10b3216ec2a885dd1216243478d8863049242ba016c00d15de2f145e085bd0b3a44c42f18b951216243400182971e36218c08b907706be2ec40bb85d7053a0d0405390a3086a2f0a006c3a30bb22f04006800b176e2eec08e85990b761774485890d11e23c940d8840906ce11ec5dc8bb1005a49aa006cbbf17822bbc2ec843b178619ac8e08bb9172a000c14b811d0b76424c300938f121a1a8439c88630d7604fc9064005a31a00140c9802e800b005c0178baf074600140058bb715de2f143048bc3178a16f42ed9131172a4b443aa80890ae600343fc87bd1e1500163638bc30bb61b1c08d80050b76057c2cd8bc1178a047404086cb233e44f44868bb106823c6208dc6c702be2f0c5e08bc5070e16f48bb85c71771043e1c2811a81032bbc89a8b94805f005c03c8bb2802f00bc0c9801700f22f22029c59d078100be00b8af100a6005c03c802f052e16ec00185d90bb62f242ce8d8d17aa178c48688631e4a02045eb810f179a453c5ec840911a9043e8bc8bd9210248348c1916b1e5e2f3c09480a701a71a8439c813c8103005c03c802f0bb22f246b08d6300de2df488691e7178d014e00b8af1002e00bc2ec807917922e5c89b88671b1a22345ea80a5179a10ec029402f802e00bc087829701022f6c1cd80d30223167428f40d38222348a040c29701a60202088c59d022d043e00b8bdb15e216f48988b9681a72f5c5ed86c707361674005811717a102ae2cd811681032f5c5ed8bd90aa21e2c199402f802e00bc2ce81c880a72bc45ea8b9723822f62017c079002e2f241d18053078a00bc8f188790eba1f9447a4053802e00bc7b886c7001616745e88af1172e2f3c2dd91290a920b12017c017094a2f345ec8af10c122f6a016c147043d00a64868b50802f00a403c80170762064c2ce802d17fa46340558bfb028e00bc5cd806b17ee4e04485890d122223c4792883b094e2fcc31e8bff00a63d1403fcfb117e9014e3c4878f23b62f74370870303ea014a017c193231a00bc5fd40539ea22e02016c193231a2fec029811117fe0e1c0358bf70b76080c016406b894e002a029c193231a2fec5cd802f84da00b62538bf2802f005c0149007005a00bc1b382dd053610c4582402fa31a))) (q (q (ReplayFast.packedGroup 6 0x17c00f82411f2d017e1d980bb050e0a3418b808280470aac00691a30556003401a809907d2003c340801700c23ec402385bb0b3a002c8cd83ad006e017c143828d00ee1b8437a816d026e1c2c01193610f12019a04cc061006a005c0078fb100b3011c2dd859d05560034109919b00b1020e150809880c3129401a405f8ee6042c16c9361010604841174035855600347c480ab001e05040c980c90b7600d41a283510b3a016201ac2ab001a468c00b81410156003c0c980eb0ee6017c030803524d2300c5ce8c0b04a62fc2030c773075a1fd43f7814b125a0a1a02fc0170a8e02ac0a08193019216ec7d8859d0bf6178448688631e4a05a402f8060819b4cf448640c9801630546178bf70137094c5d14017828212cc00b406b8b3a002c2f08b51241e304c2108ba080cf178c4858f1b09f2054c5d640598bc6242c4868f1b10c6048c0a680fc808f002c0794017855600340a0800f075a005c11d8f3b01fe47fc99f81b70ee2033200bc2ab001a050407580ab0016003c1d685db008e016414386572346175c383807700d60d4400b8a3b02da019c09285b713e901ae8d183ad050e4cfc82c829d056a04ea030cb9f1e7a3072023c2ab001a050407580ab0016003c1d683712346011c1a880170fbe28ec7d7870b253e0b6403587610191011e0a082ab001a468c1b880eb0156002c00785db0136011c09d8345147604e47d78135251240cc4b787ea808f0aac006814101d6468c04d81930156002c00783ad0e721db40238061064a1f9c06a8ed082a7307c4408c48829b16ec2f18917107e242c78d807523324bac5f741498426401a0a0c141001d011e3b6804724ea0ad2035c76100d502ae2ed800f02920d3c05540d58bb60f5c90780d510ee070a06ac5db07ae05142a4839101a9052e1b8814a8293129c0a4414ba556485a0a4c2ab001a0eb42ed83c5034904ee995932c827328ec7d781dd05b5048e5cc907b175901d603a8c00820715242a78c0481770dc4995406b85962042026c51b0f7a00f4035400f809a12cc007406b8bb615cc10c8f0a807b3f5401e8c46802f01ac05d400f85560034026919b002e16ec28d85db034a1fe4081800f2546032c28d87bd0b76024c0a18105121a37dc4318fd5079d003e2ed8fb1001e15cc10c80cb024604146f9412395f244d45cf411d879e306a033c3ad006e3ebc033410b86e205c43e44103894a013207ecb8523622de2063c3830b3a05d205dc3431fc5017e17d8ed4809b017c7d882ab001a005c02685db07e2069405d80c71da216ec2a8815306f202e2063c0170a36176c256857480d707bc830816106860574120806b003d02ee2ed82ab001a01341f880ab894e0692026c0ab055600342ed898f0556003402691a28173311461f82031835013605580c70b3a013414e805f055600341d688010172230c185828b050e0904173813901fa3f3c16d81d7017503f63bd8767036d02e61d6829d200a0dcc12082e726560ecc309405f802e146c479404d802e146c155800d075a0d6c01b80b9009a08ec6ef404d802e146c51d85bb19ee4384094808302da01dc2f1804d121a218c02f40b9875a00dc79c80b8818f02ac80340b986b60182055c2ab001a03f4155800d1f120aac00681930ff2005c05580c7028624349a0851b0196468c96192fb01722be2063c2ab001a0eb41e280c70476477c36891ff142d031e155800d03261fe400b91a30b76146c9618c791476031c97d85010b3a17844858f1b160e03d683d8af28157053400b409b850624b488f406b839a4ca494f4067875a401403382d880c328ec996803786e2048a00bc2ab001a176c00b8037233601843fc819306c63ec408e4061827600de00b81930bb60a5c01b800b15fa0d8c06588411f621e641724037802e0aac006806b06c616d4404880b07e21ddc3b280fd06c61af4011863b0bb63ec42b9879915fa385c230847908fe3bd46f980370206370404d8449087210647818efd085e0184465406b80d645dc14b808d0bca243479280f5160a05248408afa80d70aac00685d3075a01ac62a85b508ae24946e885930e1a1c1c26b83090d9a008a035c2ab01fa003202fc17507062de200bc2ab001a401c00b805f001630548cd8bf7186a16641c892df0dc203fc53a8ba280bf129400b404787c61b5a00bc2ab001a401c0758017008e30542ce8bf7185e094c5d1801101fe0c3c5f286e109be30d2023c4a7200d005e0359006801b003402f85bb000a176c055834f05ae011c00b87f90eaa16741b6810b16a217840bc85470a9e1dcc3fa867f02fa2d9a085c90d0216428c1c441358bfa17e43e14047800a005402f800d01560b5c1a785bb12c604040af816b073e0a742ce804709ba052c1cc808b826a25b2023c59d0a36022c0bf818d008e310a0c6c047141a0514024417f988231249078190811716ec5b88b7516ee2dac04592a682d716ec2ce814b071205ac2a7838702fa12dc040846d04063c7c8e38be882fb304496d8bde82bf3dc42ce8cd302f22d442a4890b02d63c6c5b892a716ed052e5b88b7502fa2dda09ac90b121a3c7c18e8863030a47445068c49029e052c09a413fa70246b460d40ab801a1fe4055410ba1462dd2055c05f002a00140af814d01560e641c4859b0216137409f92db02a212ec62340ab96e62d8c5ba8b770726) (ReplayFast.packedGroup 6 0xeb4075801117922f545e68253172e03fc370801325be0d945ed401181d60eb4005807b17e602f42dd91ad079a242c5cd801125423c6c01b836500e901ee005807b012230bc04d80b481233e2404840c7a55e2fa2048c07b01d616740638091183d031e2dd800b235a242c48689171e36218c41f91b1175a0334091839102e60ee45bc40b798861f3c624407b875a03ac0058013234501de259807b016e01dc5f98b9b176609b45fd4077816e002c03b8bbb185e1bfc05a407781c60ec41ba80b70b3a16ec063838d00ee056c1de88b510c603b47238147255e46443c482e30059031e5db83cd172902de2ce8009018e0ec40778bf3017a2ecc5fd85bb0bc61f3c485890d17fe226443180b726a62ff45fa80ed1c8e02540a383bf17ba0e4c79940ef87621674004800b06ea03b4723814701de2eec61780b5071a059c1de8971186622e445d8133016e20ec4718c211862179404a87cb05c62f92077c5bb01de16ec00480b700ce243448b8863107e4d4c48f8981176202545dc40ef930203a65db80e7977e1f3c5e140c7818e038c5f98bb3119e2fea071c0c701ab167404840c7818e2f12066cba3175a1d4c5d440c997762f0c2998bc0809b2eec6178c21009a2e8a063c1551801004e11d8011002501ee006800516c1006603d83af0476202c404897f00321b3c3978a070a39030e1bf890d117a245a03bc38d00ed03069a68f35221502562d98094817b002c5fb40b580163052055c59d00010036155800c814b0e4c269409f887a0fea04cc5e3121a022e4318f250115025e84680f68117028c003406187be022c030408986fe165c0998088811701544a940898b7e03342f0405d8b7e166402e4083873a44b4290909080ef16ec2a8893880e3153c48888d3121623c463f9121085501ae2328b5080c7313c33284690856148c200873d0fa101862df859d0bc20644022c90b1e3e4bb448688630b3a0e0c0639355016a0464007cf1f073a0114007405f90c2015678f8f1b0b564bb2026c59f247a0292023c0e70a4d00be30685e2804b4d4c431890d0aae15fc3a2402382a204c2007d2ed013e45b2004c2ab001a003c2ed8009061a067a010c00b18c22da45b68b77023e2d8a004c06100120aac00680170476003c10983a1262a008c010909b2372018c00580250f7a0134150835d23ba26d450b40218012005c155800d219e002400b82ab001a008c2ce8213001e176c010800b004a05640338a15075500960058b6d186609f461a4023a62a0e8411d80e8804308ec1d09315033a030c2024009855600347c48008803b002c9b64009801202ac7d8801d183e069c624401d8156002400e8fb10042011c0078023068a0a74155800d074e16740058c6109ba0e74045402396d22dd42108b5c8043002400e8fb10556003410980ab0016003c01285470042153c01783ab00fe01dc0be8023175a2fbc03890dc8047089c011402f81062ddc97c8b628043002c5b68c15186a30cc0108bf6804b02ac00e859d0016003c63080bd0bc22ddc61a889517dd0076055800b001e318400e8cf5004a00bc2a88c1b11023112017c0ab008e00967d88008803b02ac005800f18c2002426e82ab005e01542ce85e11216243478d88631e4a020c00e811d008e4e0c012402f8156003c02f4009855600347c48008805b2f848d88b98801302ac011859d0016003c155800d0012084c0168b77180230d405d8c2b071e00bc12b8c4902a2025c5f74021974600845f2402d801e008c055800b0b3a002405e80890556003410985db07ae318401683a7053a0d1404b831d008e242c035402d8016022403f8099174600b45f240bd8156002c0078c610bc22434431890b1e360aac0068059006a0e7412b91a9028e1e241db807f2362048a004c0ab00160864155800d04d6003c011871300120156055800b001e3184011859d00be1784486886300b200d43fc8055071e047408b8223183d02ee0a28c34813315240bc408996d615245b640258b3a31246008a0d071e009200ec59d06820a74155800d0b7e1784485890d25e2428c62440098b3a022463085e1013224341ce8f25062a46543218009003a0e1423187fd08661a9c30d86ee815712940114099988e31245d68853185502260448b7280ab003c5b28bf700aa0e74600408196d20f345ae407f8016020460a4023855600340078023042637e203bc07f17ed01860078df88047003c2ed819f00c2008c2ce800f00ee019c4868f250106242c78f91c701320aac186800c81332f845cc90dd17d9020e0868b6880ef002c5b68c15185e2e8c3ed8c3280cf16ec09f4061801e37e4155800d0742008c005800f00c20a741a0931318c2005c2ce80670bc2086407792e906b20f8c0b886d880cf002c630890b121a218c01a92f1183e0f345d64061801e008c00582ab001a3ec410c8f8900bf16740058c610bc2242c4868f1f1e36218c01a8059007a02048e391a907b9016600580e2806b2da48d88b5c8047129c00bc5db033a003e00780230556003400b83ad047647fc79d814901d603fc1ea80c1017a00d411d83ad050e1dcc02c90a703e2252a02ccf3b268100d61a8933e8047003c0118351068a005c01a8fb100c20162011c00f05560034109802301d6401a011c2ab001a468c011829d0556003486b800f006a005c07d8773075a)) (q (ReplayFast.packedGroup 6 0x106155809d06fe16742ed851b043215cc0338e3f121a04cc4c28863203a304a01dc01d12c600de24d8010803b01140c9804900060d8c2dd8045000a17646c683a50b3a00ec01b8041255e358403780cf0f121b8400e83870e5a185c2f187cf00d63df448686a10d46218c02780e9177205dc22b83ed0b623d8a027c3870b76178c035890b121a226479287fd0e821ce44318a4926fe05dc094812f02560ac405380a9014a2f8409e8be2808316741b185bb000a0dfc2f1890d10c63c949bf817726a604a405380410c5218043fe80b901a6309a020c5bb0b3a0dfc2f1890d10c605dc0538845122220ec6228043183a16c422b818b0942121460786a1189d00de02280050556176402483a515de2c141c38041255e358403780cf15e62bac3c486e1006d0106001804106c500ee024800306c6011400285d91b1a0e9462083870a6630fc9578d6100de033c370803a809301146c68049009e2efc5ca91c103262bba027c045032601140028049009e17640298aed26ee453c5d08b9f031645dc02883630b760622029c045000a012402783870d5e0f7c11a807912a604148be85d915f24ddc22b8f6915f632345798363255e0102027c3871b1a2e9c02781931601013e11a8d8d1e3a44dc3a38861187e3da40634049808a00145d58bc30092064c5824049846a0df40299131226e03442dd886106ca30cc7b4816517d9011600c8962808731140128c2880832c142998b02802f005c578403f8b76232201ad12926a63322015c5b123f20cf42688565125e0ba4015401d8f120aac5f68bc317220e4c0f2801d113e224c01a827680771e241558bbf171a2fa401bc1e5003a227c4218893006b08cc13c80d105d900b6155809d0f8a16ec0168b951772152489a402d824e2e845cf81330a9202c40398dc9021237340208dc680472bbc0b78b00803b0ca4205401b85260ca43734019894e004600580110b7e003400d80b5186600640878c2e8037006c009801d1f122eda00ec013003a006c0048bcd001a30742998c1b00d6304c00c8c1913ae004408080490a8e1754925847700de2f84192901e80370064004800d002216fc00d8bd9021e2f5200dc0131f120064009800d002216fc00d80230f9e492c5f491c71e3e11b2011c5bf235a492c485888317d9006e00885bf00320034073801b0f9e14cc61f401b80220e642df8019001a02ac033890b1e3e061c06d8185029e243c41c89111076234c4868863140a3114620869326fe1544027887100c612b460740198026363400e4013801a0074008800b002630d400c8bbb186609f40794019803a0044009800d001630d42df800b00122f446198381073a279c05a809708da30c478f8f1b19a6061c880801b17c9004e00480ab003a00442df80190742004c5e68bdb025a0e7408b91ad178e2f5c485834926b9004e259800d002216fc00980190966007400680110202008c60e8c1900c209f45cf40238b7e1cd401187cf0301008e1e68baa803312cc0048019179a2f6c5ea88cf00290066259800d002216fc00984b30022003400c85bf01d2004496d800d01560074080837f0046275c60e8c190dd2440c01d8fef12ca053c2ac808280470e642df88cf17d211b41cf83491e3e3c6c070818704e2440200cc00901560064033804312163c6c02e8bdb004331242998c46803302ac5e68c1f183a00fc60d400d802216fc005800900323dc400680b517a230842c291ac801b003400c8f710012004401080350b7e016c8d6890b121a3c7c43191c70059008600c924b00190066004801d001a002c00c8c3117a200943bf8c2080330064004801d001a1674008806712163c7c8e38bc717d600943bf8be280330034005809511e5003600e80110b7e002c080800d04d600647b88cd3015601fc0108c35235a01143dd4021801201b4096854901122f1a00cc01d001a12cc00885bf0016006405a8c35185e30c42cc839d235a242c4889197192a3c7c78d883b17461e34125835717ca07bc5c44019802200648c2807f0b3204b401040198022006418f800d8966004401b800d1ee202ac02f806d004604b42a48bef03222fa202fc01d096600dc669800c806f002c413400d801a00442ce8036801b12cc00885bf0b32010c033839912162434488890f1e3e3c6c43188d3107620e40c2818700ba310c623804f0aa212cc621800d17b6283400880db029e16649bf869310e2018c116405da5b2233c61f4023978a2ec40118bb8808716645e28641178100d65e68be1159e304a00cc59d006e00d46238ba900320f3a01bcc1f0c82306a01ac5512702242c78d938300ba2eb2010cbef022e2faa00ec01102f637e200cc05f00b900460058009006e2da45b68b610b76010c0088b71235a1f3c4868b7510c600745bb808126a602145b585b30031007601b8b6900162db42dd91ad121a218c4858f1b008641ec5b1831f006900460088d8d006e2ddc0048b6100162db4008801d16ea00842998cd316e5007601b80110086002c5b68115006a21844318f1b121a41ec8cf8b6319a60072021c03716be002c5b685bb16d200245b0801100862dc446791ad0f9e2ddc4868b7510c64d4c3bf8b6a808700446c6803716d216640058b6d00222ddc021811716e6334c010403783260042009c0b7183d00462ed819f0b3a002400584b300ee) (q (ReplayFast.packedGroup 6 0x183c89a8c1d1756007c11d80110da218143d381f901f2285a01bc01d001e401c00a859d002600d40148363001613442b285b122ae001c7dd8040806b001414b8a15233d00561bf859d000a005401685bd08c61784350890d10c63c943498f6b014e2c0c7aa8033a26a2ea2016c04f052e00345838c4726922eb200ac59d000a0e9c00985bd0bc2242c4868f1b10c61a4c5828c45014e02bc0588bab183a0a5c00888fd03f21d7a009c00d1891003e00e802d0b7a003c7b8859d0bc2242c4868f1b10c61a4c053807d226a183c02b8005052e3d5483d86d317c1003e01685bd003a401c2ce837f0bc22434431869326fe029c019812b001e183c2de91350b3a17844858f71002a2e7c00991771745004e5d485bd0f1600d40094015800a0e9c2ed80030476009c7aa82610576096c0e08052801f3dc458185bd0bc2242c002826b001e2ba401f810515f200542de8036807f00140018020806f1e2c01ac0052346175c0a38051098e011a016c01d005a3dc401a800d052e467c01e802f17de311c4878f53065607f2016d007005a00d62ce800d160e058c5d6402d800a176c013802e805300342dd8b07226a2eb2013c6d3003f007c0ce401d803a167400280270b7a1784486886306fe1a4c9bf9353014e00fc4c28463238a1a847aa8ba0803f0e9c11d8f5506e6031405f82a301e207dc00f4027803a0094013886b12be003449e8c48803b00b42de801d052e16742f0890d10c64dfc9a98985226a2e8200ec02d0b7a00740148afb226a45e45d0402d880e0094013c2970b3a003401a8b06804b00340148c2a803b167401785bd0bc2245c41f801d07220dd41de401d8b3a00bc2de85e1121a218c00e8023852e016200ec59d005e16f42f0890b1e3641ec00e8af30c1e2f8200ec02f003a334c2ce802f0b7a178448688630046047404984530049008e0058963000a00860e092a0803b16742de85e1121a218c00e4015a2a62bf2009cb5d13a22ea2002c005004e008425280130029001601085bd008a175c0098005005a064c0118043052e000c01b801513662efc230859d06fe178c485890d1e36218c792907b0d264dfc5d880ad015204ac15c84a1178603245da86010ffa0d24028854f0d521a8c39c8741098e028c7c183d908ea22a44148071080620b2021d131172900de0098045000a00a45dc4023808a064c011402d8042004c022800501aa2eca013c0190047004c5774021806e004e0168101008a004c1d18021000a008c0218027009a3dc41b1860f094a33e46698b8517c21e5405940278086008c0168101004216f402280050c1e009c14b80b50d8e00e49bb9131174100e68988baa804f183c2ce839b0b7a00a460986c71852009c5d0913501b23c742a3810300722052013cc130d8e30a44ef87130b7a091c25a802713da3012021c023005a040401085bd008a0014021804d1ee216741b1851f13ee310430785e3121a482c013404382021674307851f183230949bb802918820a5c2da880b01ae2e9a011c02d020200841cd8045000a008c021804d0c1e01241b186c7016901262ce8117094a306a021c1010c1e012414b80b50d8e010c47f93771e3a2e82024c59d022e00a46134023805a00841cd8045000a008c2ce860f0a3e306461f9177022e30ba011c111004500fe9a98c288047008c61f402d8026008402281930b3a00fc28f802c807f0e6c2de800b15f22bf4024846d1e36334c07a40138bb64a4c009402787020e6c485890d1e363c9440b88150ffa1ffc37686eb0f221d3c11040138042009c1cd85bd001a004c0838af4804f009c25380210b7a011400283750c0e00b62528b00804f129c57a4021808a0014006802d00b64ddc615805d001a00fc02f8b070b7600848988bac80430034016805b007e017c5838021008a30041d18063096a1b2c6698cf918222fbc5c9804b004d018e2dd800d005a016c01f805f160e00843e28c01008a00149bb8c2b0702166c6218f7d0bc61a84486891110c63c9452488d3230648343fe80a702521ce42b7928d18220f641f683ef0a9e037c7c28eb100c3175c04f405f801a01a40224021801a0114002937718561fdc010805da2ee30d201fc05b001a0114002802d26ee30ac2d8859b071a03040618c4700ba00fc2f1405d808a00141c082ab001a13441428565116a455c03283ba805b003402d8c490b3a00b4600838d22f22eb47898019160d00b602f800d00b601140168bad00ba00348989177007d00b6022819300b60034624805f1ee2311c2ce8045000a0a5c0019381121a175c016405f801a016c6248045000a30ac099805f0436300202fc5b5001a45e44058bad0d42049c02ec193160d016e022802f000900a60149352805f167400680130016307c583803f005d014e5b4860f16c1013e0068020809b45dc00540499606046c57c4015802a183c5db4041801a2dda01dc00d160d00de0068bc4806324341f2808a8053218c014402d90c61a4c0538434804b00945d04023804a309200ec01d108a2fca00ec997167d003600c90071f120032008c23b13ba3d52006c01d006e028400e8d8d074a00341478f71002213b495791910326021c18080cb0e5a008c01883050ed2201c350802d009a02d2008c01d001a258c1798010801b007401d84ed001a17642048d8d0082002c05a82970099) (ReplayFast.packedGroup 5 0x580010e26002400180048003000425280068017128c00040038006023a004c00302ad001e0018c36800b000c57f40018002000e00480190b3a002c2de8007000a005c898897d172e2f24001919700422d82005c00d17b6001e00c800b094a004400780070026002c00e801b002a0d8c14b859d0b7a007c2d882852565007e9bb8182802b12942a785bd0a8e008c00f8015173a470460540158b62167400a40238b3a16f401180048037003c00880070026002c00e93770b7a006c14b8363004a00140d08afa804b2bb40898b00803716742a3851b1d8a006c57d401d8b7a2c1400e8297007100762ce85bd12fa2ffc2f1890b1e3641ec6698bec8017004c008800b0c1e007405585bd000a024c011ca150bc5002e0088013001e002c1b1801d0b7a001457c842108da1f3c576805516024a8c574401d983a183c58240138022003c01780130076007414b84a5001a2eb48e08c42803b16742a3800d0b76153c0a28c11003716c400ac3e50131001e008800f0a8e167400a85bd003600740118363011a16c42688c45000e4aca011c59d0a8e146c10c8921188a16c40188142803b005400d85bd0aa2156c14b801d09421d1c7308f1d1739007601c8b048037002c1b185010aa2183c60d40118032004400e80051a3e003c7b88023052e076c6698025001616d45bf88090d421ce401385bd005244c45cc8b7900362e82014c09d15da2bac4c28c4a804f0dfc2ce800d175a2c1c5c980af01b900960118297001a02ec57e85bd01c9008e2dd8549004a2bec3078c1322f2007e2a48ba122622bea00ec00f003a167400a85bd003e0a5c013808d0b7a0a5c0268028803f00342a8803d1d522faa00ec00f0a8e00742de801f052e009c2da8029011a28bc011402995fa44c467a40278016039457e402389a2258c0b285d30b26400c22c87b7106d007e00e85bd0022003c00285db0a361544280860f2262306c0138ba8803b003c00ac00d1afa128401740118032401a007c019003a003c00880150b7a16742f0890b121a3c6c4318f25003e00d47b5802906c6008c2d8828500662c0a014c00d20f6048c89b8af2803f16f42ce85e112163c6c5828bed226a41ec14b8baa802b0074007859d002600b401a802906c6002c26885650b62001c48685e10b7e00ac0204011801e00742ed90070b3a0dfc00a8349006e16f42f0890d10c63c94349937f014e04a4008803508c629245078f2f020a1a8439c801f226a2e7c94681e107da0fbc73880610339007e7928f2f0e72218c2ce8693020a4dfc09480a715f24a340f082b6802316742de85e1121a218c34980a7069200141d385db160a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok31281 : (runProg 6 (evenMask 217) (s31281,get4 s31281 0) p31281).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1.H2 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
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
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z113 := (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))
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
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z303 := (m.upC 6 0 [7, 4, 22] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z306 := (m.upC 6 0 [7, 2, 22] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z535 := (m.lowC 10 0 [11, 8, 14, 26, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z537 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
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
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z741 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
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
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z895 := (m.upC 17 0 [19, 21, 1] (by decide))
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
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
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
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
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
  have Z1171 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1261 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1266 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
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
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1363 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1364 := (m.upC 26 0 [27, 24, 58] (by decide))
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
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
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
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1422 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1428 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1436 := (m.lowC 27 0 [26, 25, 31, 11, 59] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1439 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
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
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1465 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1469 := (m.upC 28 0 [29, 24] (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
  have Z1477 := (m.upC 28 0 [24, 20] (by decide))
  have Z1483 := (m.lowC 28 0 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1489 := (m.upC 28 1 [30, 24] (by decide))
  have Z1490 := (m.upC 28 1 [30, 20] (by decide))
  have Z1493 := (m.upC 28 1 [24, 20] (by decide))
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
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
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
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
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
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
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
  have Z1924 := (m.sepC 37 (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1964 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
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
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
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
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2181 := (m.upC 41 1 [45, 57, 9] (by decide))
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
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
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
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2265 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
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
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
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
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2494 := (m.upC 48 0 [49, 16] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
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
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2527 := (m.upC 49 0 [48, 53, 57] (by decide))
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
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2586 := (m.upC 50 0 [48, 54, 58] (by decide))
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
  have Z2628 := (m.sepC 51 (by decide))
  have Z2633 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2639 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2705 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2737 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2745 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2746 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2752 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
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
  have Z2791 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2792 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2794 := (m.upC 54 0 [55, 50, 22] (by decide))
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
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2907 := (m.upC 56 0 [58, 48, 40] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2957 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2961 := (m.upC 57 0 [59, 49, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2963 := (m.upC 57 0 [61, 49, 41] (by decide))
  have Z2964 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2969 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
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
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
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
  have Z3055 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3056 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3060 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3062 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3068 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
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
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3349 := (m.bitC 2 5 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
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
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3587 := (m.bitC 27 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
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
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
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
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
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
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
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
  have Z3898 := (m.poolC true [11] [16, 32] 0 1 (by decide))
  have Z3899 := (m.poolC true [11] [16, 32] 1 0 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3975 := (m.poolC true [7, 11] [32] 0 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3983 := (m.poolC true [7, 14] [32] 0 0 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3991 := (m.poolC true [7, 21] [32] 0 0 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4007 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4015 := (m.poolC true [7, 37] [32] 0 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4027 := (m.poolC true [7, 42] [32] 0 0 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4035 := (m.poolC true [7, 55] [32] 0 0 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4043 := (m.poolC true [7, 61] [32] 0 0 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4047 := (m.poolC true [7, 62] [32] 0 0 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
  have Z4055 := (m.poolC true [11, 14] [32] 0 0 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4058 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4061 := (m.poolC true [11, 21] [16] 0 0 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4065 := (m.poolC true [11, 22] [16] 0 0 (by decide))
  have Z4066 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4071 := (m.poolC true [11, 25] [32] 0 0 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4073 := (m.poolC true [11, 26] [16] 0 0 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4075 := (m.poolC true [11, 26] [32] 0 0 (by decide))
  have Z4076 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4077 := (m.poolC true [11, 31] [16] 0 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4079 := (m.poolC true [11, 31] [32] 0 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4081 := (m.poolC true [11, 35] [16] 0 0 (by decide))
  have Z4082 := (m.poolC true [11, 35] [16] 1 0 (by decide))
  have Z4083 := (m.poolC true [11, 35] [32] 0 0 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4085 := (m.poolC true [11, 37] [16] 0 0 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4087 := (m.poolC true [11, 37] [32] 0 0 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4093 := (m.poolC true [11, 41] [16] 0 0 (by decide))
  have Z4094 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4095 := (m.poolC true [11, 41] [32] 0 0 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4097 := (m.poolC true [11, 42] [16] 0 0 (by decide))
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
  have Z4110 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4111 := (m.poolC true [11, 59] [32] 0 0 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4113 := (m.poolC true [11, 61] [16] 0 0 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4115 := (m.poolC true [11, 61] [32] 0 0 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4117 := (m.poolC true [11, 62] [16] 0 0 (by decide))
  have Z4118 := (m.poolC true [11, 62] [16] 1 0 (by decide))
  have Z4119 := (m.poolC true [11, 62] [32] 0 0 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4215 := (m.poolC true [14, 35] [32] 0 0 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4219 := (m.poolC true [14, 37] [32] 0 0 (by decide))
  have Z4220 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4232 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4239 := (m.poolC true [14, 55] [32] 0 0 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4251 := (m.poolC true [14, 62] [32] 0 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4335 := (m.poolC true [21, 37] [32] 0 0 (by decide))
  have Z4344 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4367 := (m.poolC true [21, 62] [32] 0 0 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4387 := (m.poolC true [22, 37] [32] 0 0 (by decide))
  have Z4388 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4435 := (m.poolC true [25, 37] [32] 0 0 (by decide))
  have Z4436 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4446 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4467 := (m.poolC true [25, 62] [32] 0 0 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4472 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4493 := (m.poolC true [26, 47] [16] 0 0 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4495 := (m.poolC true [26, 47] [32] 0 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4508 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4540 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4565 := (m.poolC true [35, 42] [16] 0 0 (by decide))
  have Z4567 := (m.poolC true [35, 42] [32] 0 0 (by decide))
  have Z4583 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4587 := (m.poolC true [35, 62] [32] 0 0 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4599 := (m.poolC true [37, 42] [32] 0 0 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4602 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4615 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4619 := (m.poolC true [37, 62] [32] 0 0 (by decide))
  have Z4620 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4662 := (m.poolC true [41, 59] [16] 1 0 (by decide))
  have Z4666 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4672 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4682 := (m.poolC true [42, 59] [16] 1 0 (by decide))
  have Z4686 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4691 := (m.poolC true [42, 62] [32] 0 0 (by decide))
  have Z4692 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4715 := (m.poolC true [55, 61] [32] 0 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4719 := (m.poolC true [55, 62] [32] 0 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4723 := (m.poolC true [59, 61] [32] 0 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [59, 62] [16] 1 0 (by decide))
  have Z4727 := (m.poolC true [59, 62] [32] 0 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [32] 0 0 (by decide))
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
  have Z4748 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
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
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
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
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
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
  have Z4976 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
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
  have Z4988 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z6489 := (m.poolC false [23, 63] [12] 0 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [12] 1 0 (by decide))
  have Z6491 := (m.poolC false [23, 63] [60] 0 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 58] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 58, 63] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 18, 23] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 57] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 58] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 10, 57] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 10, 58] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 18, 58] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 18, 63] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 27, 58] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [10, 17, 57] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 63] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 23, 58] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 63] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 58] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 57, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 58] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 34, 57] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 43, 57] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 58, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 54, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 63] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 63] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [43, 53, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [43, 57, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [43, 58, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  intro h12 h14 h24 h64 h76 h78 h80 h88 h94 h103 h104 h128
  have u12 := negOk (f:=f) (i:=12) (fun eq => h12 ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mp eq))
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u16 := (R u80 Z777 80)
  have u29 := Z1466
  have u93 := Z1467
  have u39 := (R u103 Z1977 103)
  have u40 := (R u104 Z2030 104)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u13 := (R (R (R (R Z6489 u24 24) u64 64) u88 88) u128 128)
  have u77 := (R (R (R (R Z6490 u24 24) u64 64) u88 88) u128 128)
  have u61 := (R (R (R (R Z6491 u24 24) u64 64) u88 88) u128 128)
  have u125 := (R (R (R (R Z6492 u24 24) u64 64) u88 88) u128 128)
  have good : Claims4 f s31281 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R Z3183 u61 61),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z986,(R (R Z4111 u12 12) u76 76),Z986,Z986⟩,⟨Z1773,(R (R Z5011 u12 12) u76 76),Z1773,Z1773⟩,⟨(R u113 Z2510 113),(R (R Z7094 u64 64) u128 128),(R u113 Z2510 113),(R u113 Z2510 113)⟩⟩,⟨⟨Z147,Z3498,Z147,Z147⟩,⟨Z1190,Z4510,Z1190,Z1190⟩,⟨Z1969,Z5373,Z1969,Z1969⟩,⟨Z2672,(R (R Z7538 u64 64) u128 128),Z2672,Z2672⟩⟩,⟨⟨Z353,Z3737,Z353,Z353⟩,⟨Z1388,(R (R Z4747 u12 12) u76 76),Z1388,Z1388⟩,⟨Z2174,Z5596,Z2174,Z2174⟩,⟨(R u103 Z2823 103),(R (R Z7795 u64 64) u128 128),(R u103 Z2823 103),(R u103 Z2823 103)⟩⟩,⟨⟨(R (R Z745 u13 13) u16 16),Z3996,(R (R Z745 u13 13) u16 16),(R (R Z745 u13 13) u16 16)⟩,⟨(R u29 Z1507 29),(R (R Z4941 u12 12) u76 76),(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u45 Z2303 45),Z6795,(R u45 Z2303 45),(R u45 Z2303 45)⟩,Z2995⟩⟩,⟨⟨⟨(R u65 Z30 65),(R (R Z3261 u125 125) u128 128),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1025,Z4219,Z1025,Z1025⟩,⟨Z1827,(R (R Z5036 u12 12) u76 76),Z1827,Z1827⟩,⟨(R u49 Z2531 49),Z7186,(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨(R u65 Z221 65),Z3581,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u93 Z1287 93),Z4595,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R u104 (R u103 Z2057 103) 104),Z5426,(R u104 (R u103 Z2057 103) 104),(R u104 (R u103 Z2057 103) 104)⟩,⟨Z2734,(R (R Z7587 u64 64) u128 128),Z2734,Z2734⟩⟩,⟨⟨(R u65 Z434 65),Z3773,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1411,Z4814,Z1411,Z1411⟩,⟨Z2199,Z5645,Z2199,Z2199⟩,(R u104 Z2872 104)⟩,⟨⟨(R u80 (R Z827 u78 78) 80),Z4048,(R u80 (R Z827 u78 78) 80),(R u80 (R Z827 u78 78) 80)⟩,⟨(R u93 Z1581 93),(R (R Z4959 u12 12) u76 76),(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u45 Z2335 45),(R (R Z6823 u24 24) u88 88),(R u45 Z2335 45),(R u45 Z2335 45)⟩,Z3031⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3341,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u93 Z1082 93),Z4322,(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨(R u104 Z1857 104),(R (R Z5052 u12 12) u76 76),(R u104 Z1857 104),(R u104 Z1857 104)⟩,⟨(R u49 Z2579 49),(R (R Z7291 u64 64) u128 128),(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨Z285,Z3632,Z285,Z285⟩,⟨Z1333,Z4682,Z1333,Z1333⟩,⟨(R u104 Z2075 104),Z5476,(R u104 Z2075 104),(R u104 Z2075 104)⟩,⟨Z2770,(R (R Z7647 u24 24) u88 88),Z2770,Z2770⟩⟩,⟨⟨(R Z509 u76 76),Z3849,(R Z509 u76 76),(R Z509 u76 76)⟩,⟨Z1440,Z4864,Z1440,Z1440⟩,⟨Z2239,Z5720,Z2239,Z2239⟩,Z2953⟩,⟨⟨Z906,(R (R Z4074 u12 12) u76 76),Z906,Z906⟩,⟨(R (R (R Z1632 u16 16) u24 24) u64 64),(R (R Z4976 u12 12) u76 76),(R (R (R Z1632 u16 16) u24 24) u64 64),(R (R (R Z1632 u16 16) u24 24) u64 64)⟩,⟨(R u45 Z2394 45),(R (R Z6868 u64 64) u128 128),(R u45 Z2394 45),(R u45 Z2394 45)⟩,Z3050⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3451,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R (R Z1142 u88 88) u94 94),Z4442,(R (R Z1142 u88 88) u94 94),(R (R Z1142 u88 88) u94 94)⟩,⟨Z1924,Z5302,Z1924,Z1924⟩,⟨Z2633,Z7495,Z2633,Z2633⟩⟩,⟨⟨(R Z326 u39 39),Z3675,(R Z326 u39 39),(R Z326 u39 39)⟩,⟨Z1362,Z4727,Z1362,Z1362⟩,⟨Z2145,Z5527,Z2145,Z2145⟩,⟨Z2787,(R (R Z7696 u64 64) u128 128),Z2787,Z2787⟩⟩,⟨⟨Z555,Z3880,Z555,Z555⟩,⟨(R u29 Z1469 29),(R (R Z4924 u12 12) u76 76),(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨Z2269,Z5845,Z2269,Z2269⟩,Z2976⟩,⟨⟨Z934,(R (R Z4094 u12 12) u76 76),Z934,Z934⟩,⟨Z1736,(R (R Z4993 u12 12) u76 76),Z1736,Z1736⟩,⟨(R (R Z2458 u16 16) u64 64),(R (R (R (R Z6981 u24 24) u64 64) u88 88) u128 128),(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩,Z3087⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (R (R Z3207 u94 94) u125 125) u128 128),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z992,(R (R Z4115 u12 12) u76 76),Z992,Z992⟩,⟨Z1789,(R (R Z5016 u12 12) u76 76),Z1789,Z1789⟩,⟨(R u113 Z2514 113),(R (R Z7109 u24 24) u88 88),(R u113 Z2514 113),(R u113 Z2514 113)⟩⟩,⟨⟨(R Z166 u12 12),Z3528,(R Z166 u12 12),(R Z166 u12 12)⟩,⟨(R Z1196 u88 88),Z4531,(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨(R u104 (R u103 Z2006 103) 104),Z5380,(R u104 (R u103 Z2006 103) 104),(R u104 (R u103 Z2006 103) 104)⟩,⟨Z2676,(R (R Z7563 u64 64) u128 128),Z2676,Z2676⟩⟩,⟨⟨(R (R (R Z379 u16 16) u24 24) u40 40),Z3756,(R (R (R Z379 u16 16) u24 24) u40 40),(R (R (R Z379 u16 16) u24 24) u40 40)⟩,⟨Z1393,Z4770,Z1393,Z1393⟩,⟨Z2180,Z5608,Z2180,Z2180⟩,⟨(R u103 Z2830 103),(R (R Z7831 u64 64) u128 128),(R u103 Z2830 103),(R u103 Z2830 103)⟩⟩,⟨⟨(R u80 Z755 80),Z4016,(R u80 Z755 80),(R u80 Z755 80)⟩,⟨Z1553,(R (R Z4946 u12 12) u76 76),Z1553,Z1553⟩,⟨(R u109 Z2314 109),(R (R Z6805 u64 64) u128 128),(R u109 Z2314 109),(R u109 Z2314 109)⟩,Z2999⟩⟩,⟨⟨⟨Z35,Z3319,Z35,Z35⟩,⟨(R Z1036 u88 88),Z4232,(R Z1036 u88 88),(R Z1036 u88 88)⟩,⟨Z1834,(R (R Z5040 u12 12) u76 76),Z1834,Z1834⟩,⟨(R u113 Z2551 113),Z7216,(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨(R u14 Z249 14),Z3591,(R u14 Z249 14),(R u14 Z249 14)⟩,⟨Z1304,Z4602,Z1304,Z1304⟩,⟨(R u104 (R u103 Z2061 103) 104),Z5434,(R u104 (R u103 Z2061 103) 104),(R u104 (R u103 Z2061 103) 104)⟩,⟨Z2745,(R (R Z7626 u64 64) u128 128),Z2745,Z2745⟩⟩,⟨⟨Z459,Z3801,Z459,Z459⟩,⟨Z1415,Z4823,Z1415,Z1415⟩,⟨Z2217,Z5668,Z2217,Z2217⟩,(R u49 Z2907 49)⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R (R Z4058 u12 12) u76 76),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u93 Z1591 93),(R (R Z4963 u12 12) u76 76),(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u45 (R u14 Z2339 14) 45),Z6829,(R u45 (R u14 Z2339 14) 45),(R u45 (R u14 Z2339 14) 45)⟩,Z3035⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3372,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1105,Z4352,Z1105,Z1105⟩,⟨(R u104 Z1863 104),(R (R Z5056 u12 12) u76 76),(R u104 Z1863 104),(R u104 Z1863 104)⟩,⟨(R u49 Z2590 49),(R (R Z7319 u64 64) u128 128),(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨(R Z295 u78 78),Z3642,(R Z295 u78 78),(R Z295 u78 78)⟩,⟨Z1341,Z4694,Z1341,Z1341⟩,⟨(R u45 Z2084 45),Z5493,(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨Z2775,(R (R Z7657 u24 24) u88 88),Z2775,Z2775⟩⟩,⟨⟨Z524,Z3860,Z524,Z524⟩,⟨Z1446,Z4874,Z1446,Z1446⟩,⟨Z2243,Z5743,Z2243,Z2243⟩,Z2961⟩,⟨⟨Z921,(R (R Z4078 u12 12) u76 76),Z921,Z921⟩,⟨(R u49 (R u1 Z1669 1) 49),(R (R Z4980 u12 12) u76 76),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u109 (R u103 Z2410 103) 109),Z6907,(R u109 (R u103 Z2410 103) 109),(R u109 (R u103 Z2410 103) 109)⟩,Z3056⟩⟩,⟨⟨⟨Z113,Z3456,Z113,Z113⟩,⟨(R (R Z1147 u88 88) u94 94),Z4458,(R (R Z1147 u88 88) u94 94),(R (R Z1147 u88 88) u94 94)⟩,⟨Z1943,Z5308,Z1943,Z1943⟩,⟨Z2647,(R (R Z7506 u24 24) u88 88),Z2647,Z2647⟩⟩,⟨⟨Z332,Z3707,Z332,Z332⟩,⟨Z1369,(R (R Z4734 u12 12) u76 76),Z1369,Z1369⟩,⟨Z2152,Z5554,Z2152,Z2152⟩,⟨Z2796,(R (R Z7726 u64 64) u128 128),Z2796,Z2796⟩⟩,⟨⟨(R Z560 u76 76),Z3884,(R Z560 u76 76),(R Z560 u76 76)⟩,⟨(R u29 Z1477 29),(R (R Z4928 u12 12) u76 76),(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨Z2274,Z5855,Z2274,Z2274⟩,Z2983⟩,⟨⟨Z954,(R (R Z4098 u12 12) u76 76),Z954,Z954⟩,⟨Z1752,(R (R Z4998 u12 12) u76 76),Z1752,Z1752⟩,⟨(R u104 (R u80 Z2470 80) 104),Z6996,(R u104 (R u80 Z2470 80) 104),(R u104 (R u80 Z2470 80) 104)⟩,Z3098⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z3232 u61 61) u64 64),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z999,(R (R Z4119 u12 12) u76 76),Z999,Z999⟩,⟨(R u103 Z1808 103),(R (R Z5020 u12 12) u76 76),(R u103 Z1808 103),(R u103 Z1808 103)⟩,⟨(R u113 Z2518 113),(R (R Z7116 u24 24) u88 88),(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨Z186,Z3538,Z186,Z186⟩,⟨Z1254,Z4552,Z1254,Z1254⟩,⟨(R u104 (R u103 Z2010 103) 104),Z5398,(R u104 (R u103 Z2010 103) 104),(R u104 (R u103 Z2010 103) 104)⟩,⟨Z2680,(R (R Z7569 u24 24) u88 88),Z2680,Z2680⟩⟩,⟨⟨(R u80 Z390 80),Z3761,(R u80 Z390 80),(R u80 Z390 80)⟩,⟨Z1400,Z4783,Z1400,Z1400⟩,⟨Z2184,Z5616,Z2184,Z2184⟩,Z2835⟩,⟨⟨(R Z776 u77 77),Z4032,(R Z776 u77 77),(R Z776 u77 77)⟩,⟨(R u29 Z1557 29),(R (R Z4950 u12 12) u76 76),(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R u109 Z2322 109),Z6809,(R u109 Z2322 109),(R u109 Z2322 109)⟩,Z3011⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3325,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R Z1041 u88 88),Z4247,(R Z1041 u88 88),(R Z1041 u88 88)⟩,⟨Z1847,(R (R Z5044 u12 12) u76 76),Z1847,Z1847⟩,⟨(R u113 Z2555 113),(R (R Z7227 u24 24) u88 88),(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨(R u14 Z262 14),Z3613,(R u14 Z262 14),(R u14 Z262 14)⟩,⟨Z1317,Z4616,Z1317,Z1317⟩,⟨(R u104 (R u103 Z2065 103) 104),Z5449,(R u104 (R u103 Z2065 103) 104),(R u104 (R u103 Z2065 103) 104)⟩,⟨Z2750,(R (R Z7636 u24 24) u88 88),Z2750,Z2750⟩⟩,⟨⟨(R u14 Z477 14),Z3823,(R u14 Z477 14),(R u14 Z477 14)⟩,⟨Z1422,Z4831,Z1422,Z1422⟩,⟨Z2229,Z5698,Z2229,Z2229⟩,(R u113 Z2933 113)⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R (R Z4064 u12 12) u76 76),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u93 Z1595 93),(R (R Z4967 u12 12) u76 76),(R u93 Z1595 93),(R u93 Z1595 93)⟩,⟨(R u109 Z2360 109),(R (R Z6838 u64 64) u128 128),(R u109 Z2360 109),(R u109 Z2360 109)⟩,Z3042⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3390,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R Z1118 u24 24),Z4374,(R Z1118 u24 24),(R Z1118 u24 24)⟩,⟨(R u45 Z1879 45),Z5218,(R u45 Z1879 45),(R u45 Z1879 45)⟩,⟨(R u113 Z2604 113),(R (R Z7334 u24 24) u88 88),(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨Z300,Z3654,Z300,Z300⟩,⟨Z1349,Z4715,Z1349,Z1349⟩,⟨(R u109 Z2110 109),Z5500,(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨Z2779,(R (R (R (R Z7672 u24 24) u64 64) u88 88) u128 128),Z2779,Z2779⟩⟩,⟨⟨Z531,Z3868,Z531,Z531⟩,⟨Z1454,Z4894,Z1454,Z1454⟩,⟨Z2248,Z5796,Z2248,Z2248⟩,Z2965⟩,⟨⟨Z926,(R (R Z4082 u12 12) u76 76),Z926,Z926⟩,⟨(R u113 (R u65 Z1695 65) 113),(R (R Z4985 u12 12) u76 76),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u109 Z2420 109),(R (R Z6920 u24 24) u88 88),(R u109 Z2420 109),(R u109 Z2420 109)⟩,(R Z3073 u64 64)⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3463,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1164,Z4468,Z1164,Z1164⟩,⟨(R Z1948 u40 40),Z5320,(R Z1948 u40 40),(R Z1948 u40 40)⟩,⟨Z2662,Z7515,Z2662,Z2662⟩⟩,⟨⟨Z340,Z3716,Z340,Z340⟩,⟨Z1376,(R (R Z4738 u12 12) u76 76),Z1376,Z1376⟩,⟨Z2159,Z5576,Z2159,Z2159⟩,⟨Z2815,Z7749,Z2815,Z2815⟩⟩,⟨⟨(R (R u14 (R Z692 u13 13) 14) u16 16),(R (R Z3899 u12 12) u76 76),(R (R u14 (R Z692 u13 13) 14) u16 16),(R (R u14 (R Z692 u13 13) 14) u16 16)⟩,⟨(R u93 Z1493 93),(R (R Z4933 u12 12) u76 76),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R Z2290 u76 76),Z5867,(R Z2290 u76 76),(R Z2290 u76 76)⟩,Z2987⟩,⟨⟨Z968,(R (R Z4102 u12 12) u76 76),Z968,Z968⟩,⟨Z1757,(R (R Z5002 u12 12) u76 76),Z1757,Z1757⟩,⟨(R u49 Z2492 49),Z7019,(R u49 Z2492 49),(R u49 Z2492 49)⟩,Z3102⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z3237 u61 61),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1009,Z4206,Z1009,Z1009⟩,⟨Z1818,(R (R Z5025 u12 12) u76 76),Z1818,Z1818⟩,⟨(R u49 Z2525 49),Z7174,(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨(R Z191 u76 76),Z3572,(R Z191 u76 76),(R Z191 u76 76)⟩,⟨(R u29 Z1267 29),Z4583,(R u29 Z1267 29),(R u29 Z1267 29)⟩,⟨(R u103 Z2016 103),Z5410,(R u103 Z2016 103),(R u103 Z2016 103)⟩,⟨(R u113 Z2713 113),(R (R Z7576 u24 24) u88 88),(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨(R u1 Z408 1),Z3765,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1407,Z4809,Z1407,Z1407⟩,⟨Z2188,Z5640,Z2188,Z2188⟩,(R (R (R Z2865 u24 24) u40 40) u64 64)⟩,⟨⟨(R u80 Z823 80),Z4040,(R u80 Z823 80),(R u80 Z823 80)⟩,⟨(R u29 Z1567 29),(R (R Z4954 u12 12) u76 76),(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u45 Z2331 45),(R (R Z6818 u24 24) u88 88),(R u45 Z2331 45),(R u45 Z2331 45)⟩,Z3026⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3333,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1065,Z4254,Z1065,Z1065⟩,⟨(R u104 Z1851 104),(R (R Z5048 u12 12) u76 76),(R u104 Z1851 104),(R u104 Z1851 104)⟩,⟨Z2574,(R (R (R (R Z7237 u24 24) u64 64) u88 88) u128 128),Z2574,Z2574⟩⟩,⟨⟨(R u14 Z267 14),Z3617,(R u14 Z267 14),(R u14 Z267 14)⟩,⟨Z1327,Z4662,Z1327,Z1327⟩,⟨(R u104 Z2070 104),Z5457,(R u104 Z2070 104),(R u104 Z2070 104)⟩,⟨Z2762,(R (R (R (R Z7642 u24 24) u64 64) u88 88) u128 128),Z2762,Z2762⟩⟩,⟨⟨Z505,Z3830,Z505,Z505⟩,⟨Z1431,Z4842,Z1431,Z1431⟩,⟨Z2235,Z5703,Z2235,Z2235⟩,Z2946⟩,⟨⟨Z883,(R (R Z4070 u12 12) u76 76),Z883,Z883⟩,⟨(R (R Z1628 u24 24) u64 64),(R (R Z4972 u12 12) u76 76),(R (R Z1628 u24 24) u64 64),(R (R Z1628 u24 24) u64 64)⟩,⟨Z2382,Z6850,Z2382,Z2382⟩,Z3046⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3399,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z1127,Z4404,Z1127,Z1127⟩,⟨(R u109 Z1905 109),Z5253,(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨(R u113 Z2615 113),(R (R Z7361 u64 64) u128 128),(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨Z308,Z3668,Z308,Z308⟩,⟨(R Z1356 u94 94),Z4722,(R Z1356 u94 94),(R Z1356 u94 94)⟩,⟨(R u109 Z2122 109),Z5506,(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨Z2783,(R (R (R (R Z7686 u24 24) u64 64) u88 88) u128 128),Z2783,Z2783⟩⟩,⟨⟨(R Z536 u12 12),Z3876,(R Z536 u12 12),(R Z536 u12 12)⟩,⟨(R Z1463 u76 76),Z4903,(R Z1463 u76 76),(R Z1463 u76 76)⟩,⟨Z2256,Z5808,Z2256,Z2256⟩,Z2971⟩,⟨⟨Z930,(R (R Z4086 u12 12) u76 76),Z930,Z930⟩,⟨Z1712,(R (R Z4989 u12 12) u76 76),Z1712,Z1712⟩,⟨(R u109 Z2424 109),(R (R Z6971 u24 24) u88 88),(R u109 Z2424 109),(R u109 Z2424 109)⟩,(R Z3078 u64 64)⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3488,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R Z1171 u24 24),Z4495,(R Z1171 u24 24),(R Z1171 u24 24)⟩,⟨(R u104 Z1962 104),Z5335,(R u104 Z1962 104),(R u104 Z1962 104)⟩,⟨Z2668,Z7522,Z2668,Z2668⟩⟩,⟨⟨(R u103 Z344 103),Z3726,(R u103 Z344 103),(R u103 Z344 103)⟩,⟨Z1383,(R (R Z4742 u12 12) u76 76),Z1383,Z1383⟩,⟨Z2166,Z5580,Z2166,Z2166⟩,⟨(R u103 Z2819 103),(R (R Z7762 u64 64) u128 128),(R u103 Z2819 103),(R u103 Z2819 103)⟩⟩,⟨⟨(R u14 (R Z696 u13 13) 14),Z3983,(R u14 (R Z696 u13 13) 14),(R u14 (R Z696 u13 13) 14)⟩,⟨(R u29 (R u14 Z1503 14) 29),(R (R Z4937 u12 12) u76 76),(R u29 (R u14 Z1503 14) 29),(R u29 (R u14 Z1503 14) 29)⟩,⟨(R u45 Z2297 45),(R (R Z6752 u24 24) u88 88),(R u45 Z2297 45),(R u45 Z2297 45)⟩,Z2991⟩,⟨⟨Z980,(R (R Z4106 u12 12) u76 76),Z980,Z980⟩,⟨Z1761,(R (R Z5007 u12 12) u76 76),Z1761,Z1761⟩,⟨(R u113 Z2506 113),(R (R Z7041 u24 24) u88 88),(R u113 Z2506 113),(R u113 Z2506 113)⟩,Z3175⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3201,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z988,(R (R Z4112 u12 12) u76 76),Z988,Z988⟩,⟨Z1785,(R (R Z5012 u12 12) u76 76),Z1785,Z1785⟩,⟨(R u113 Z2511 113),(R (R Z7095 u24 24) u88 88),(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨Z148,Z3517,Z148,Z148⟩,⟨Z1191,Z4512,Z1191,Z1191⟩,⟨Z1970,Z5375,Z1970,Z1970⟩,⟨Z2673,Z7547,Z2673,Z2673⟩⟩,⟨⟨Z354,Z3738,Z354,Z354⟩,⟨Z1389,(R (R Z4748 u12 12) u76 76),Z1389,Z1389⟩,⟨Z2175,Z5599,Z2175,Z2175⟩,⟨(R u103 Z2827 103),(R (R Z7822 u64 64) u128 128),(R u103 Z2827 103),(R u103 Z2827 103)⟩⟩,⟨⟨(R (R Z746 u13 13) u16 16),Z4002,(R (R Z746 u13 13) u16 16),(R (R Z746 u13 13) u16 16)⟩,⟨(R u29 (R u14 Z1508 14) 29),(R (R Z4942 u12 12) u76 76),(R u29 (R u14 Z1508 14) 29),(R u29 (R u14 Z1508 14) 29)⟩,⟨(R u45 Z2306 45),Z6796,(R u45 Z2306 45),(R u45 Z2306 45)⟩,Z2996⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z3263 u125 125),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1029,Z4220,Z1029,Z1029⟩,⟨Z1828,(R (R Z5037 u12 12) u76 76),Z1828,Z1828⟩,⟨(R u49 Z2532 49),Z7202,(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨(R u65 Z232 65),Z3582,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R u93 Z1292 93),Z4596,(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨(R u104 (R u103 Z2058 103) 104),Z5429,(R u104 (R u103 Z2058 103) 104),(R u104 (R u103 Z2058 103) 104)⟩,⟨Z2736,(R (R Z7596 u64 64) u128 128),Z2736,Z2736⟩⟩,⟨⟨(R u65 Z446 65),Z3774,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1412,Z4816,Z1412,Z1412⟩,⟨Z2209,Z5647,Z2209,Z2209⟩,(R u104 Z2878 104)⟩,⟨⟨(R u80 (R Z828 u76 76) 80),(R (R Z4054 u12 12) u76 76),(R u80 (R Z828 u76 76) 80),(R u80 (R Z828 u76 76) 80)⟩,⟨(R u93 Z1582 93),(R (R Z4960 u12 12) u76 76),(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u45 (R u14 Z2336 14) 45),(R (R Z6824 u24 24) u88 88),(R u45 (R u14 Z2336 14) 45),(R u45 (R u14 Z2336 14) 45)⟩,Z3032⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3349,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u93 Z1083 93),Z4335,(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z1860,(R (R Z5053 u12 12) u76 76),Z1860,Z1860⟩,⟨(R u49 Z2586 49),Z7307,(R u49 Z2586 49),(R u49 Z2586 49)⟩⟩,⟨⟨Z289,Z3633,Z289,Z289⟩,⟨Z1335,Z4686,Z1335,Z1335⟩,⟨(R u104 Z2076 104),Z5477,(R u104 Z2076 104),(R u104 Z2076 104)⟩,⟨Z2771,(R (R (R (R Z7651 u24 24) u64 64) u88 88) u128 128),Z2771,Z2771⟩⟩,⟨⟨(R Z510 u78 78),Z3854,(R Z510 u78 78),(R Z510 u78 78)⟩,⟨Z1441,Z4867,Z1441,Z1441⟩,⟨Z2240,Z5721,Z2240,Z2240⟩,Z2957⟩,⟨⟨Z907,(R (R Z4075 u12 12) u76 76),Z907,Z907⟩,⟨(R u80 Z1638 80),(R (R Z4977 u12 12) u76 76),(R u80 Z1638 80),(R u80 Z1638 80)⟩,⟨(R u45 Z2395 45),(R (R Z6877 u64 64) u128 128),(R u45 Z2395 45),(R u45 Z2395 45)⟩,Z3051⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3452,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨(R (R Z1143 u88 88) u94 94),Z4446,(R (R Z1143 u88 88) u94 94),(R (R Z1143 u88 88) u94 94)⟩,⟨Z1930,Z5303,Z1930,Z1930⟩,⟨Z2639,(R (R Z7500 u64 64) u128 128),Z2639,Z2639⟩⟩,⟨⟨Z328,Z3677,Z328,Z328⟩,⟨Z1363,Z4730,Z1363,Z1363⟩,⟨Z2146,Z5529,Z2146,Z2146⟩,⟨Z2791,(R (R Z7704 u64 64) u128 128),Z2791,Z2791⟩⟩,⟨⟨Z556,Z3881,Z556,Z556⟩,⟨(R u29 Z1470 29),(R (R Z4925 u12 12) u76 76),(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨Z2270,Z5846,Z2270,Z2270⟩,Z2978⟩,⟨⟨Z936,(R (R Z4095 u12 12) u76 76),Z936,Z936⟩,⟨Z1737,(R (R Z4995 u12 12) u76 76),Z1737,Z1737⟩,⟨(R (R (R Z2459 u16 16) u40 40) u64 64),Z6987,(R (R (R Z2459 u16 16) u40 40) u64 64),(R (R (R Z2459 u16 16) u40 40) u64 64)⟩,Z3088⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R (R Z3208 u94 94) u125 125) u128 128),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z993,(R (R Z4116 u12 12) u76 76),Z993,Z993⟩,⟨(R Z1791 u39 39),(R (R Z5017 u12 12) u76 76),(R Z1791 u39 39),(R Z1791 u39 39)⟩,⟨(R u113 Z2515 113),(R (R Z7111 u24 24) u88 88),(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨(R Z167 u12 12),Z3530,(R Z167 u12 12),(R Z167 u12 12)⟩,⟨(R Z1197 u88 88),Z4540,(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨(R u104 (R u103 Z2007 103) 104),Z5381,(R u104 (R u103 Z2007 103) 104),(R u104 (R u103 Z2007 103) 104)⟩,⟨Z2677,(R (R Z7565 u64 64) u128 128),Z2677,Z2677⟩⟩,⟨⟨(R u80 Z381 80),Z3758,(R u80 Z381 80),(R u80 Z381 80)⟩,⟨Z1394,Z4772,Z1394,Z1394⟩,⟨Z2181,Z5610,Z2181,Z2181⟩,⟨Z2831,(R (R Z7832 u64 64) u128 128),Z2831,Z2831⟩⟩,⟨⟨(R u80 Z756 80),Z4024,(R u80 Z756 80),(R u80 Z756 80)⟩,⟨(R u29 Z1554 29),(R (R Z4947 u12 12) u76 76),(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u109 Z2315 109),(R (R Z6806 u24 24) u88 88),(R u109 Z2315 109),(R u109 Z2315 109)⟩,Z3005⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3320,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R Z1037 u88 88),Z4239,(R Z1037 u88 88),(R Z1037 u88 88)⟩,⟨(R Z1839 u40 40),(R (R Z5041 u12 12) u76 76),(R Z1839 u40 40),(R Z1839 u40 40)⟩,⟨(R u113 Z2552 113),Z7224,(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨(R u14 Z256 14),Z3594,(R u14 Z256 14),(R u14 Z256 14)⟩,⟨Z1307,Z4604,Z1307,Z1307⟩,⟨(R u104 (R u103 Z2062 103) 104),Z5436,(R u104 (R u103 Z2062 103) 104),(R u104 (R u103 Z2062 103) 104)⟩,⟨Z2746,(R (R Z7631 u64 64) u128 128),Z2746,Z2746⟩⟩,⟨⟨(R u14 Z465 14),Z3813,(R u14 Z465 14),(R u14 Z465 14)⟩,⟨Z1417,Z4824,Z1417,Z1417⟩,⟨Z2220,Z5674,Z2220,Z2220⟩,(R u113 Z2921 113)⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R (R Z4060 u12 12) u76 76),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u93 Z1592 93),(R (R Z4964 u12 12) u76 76),(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R u109 Z2356 109),Z6830,(R u109 Z2356 109),(R u109 Z2356 109)⟩,Z3037⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3375,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1114,Z4366,Z1114,Z1114⟩,⟨Z1864,Z5203,Z1864,Z1864⟩,⟨(R u49 Z2591 49),(R (R Z7320 u24 24) u88 88),(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨(R Z297 u78 78),Z3644,(R Z297 u78 78),(R Z297 u78 78)⟩,⟨Z1342,Z4696,Z1342,Z1342⟩,⟨(R u45 Z2095 45),Z5495,(R u45 Z2095 45),(R u45 Z2095 45)⟩,⟨Z2776,(R (R (R (R Z7659 u24 24) u64 64) u88 88) u128 128),Z2776,Z2776⟩⟩,⟨⟨Z525,Z3861,Z525,Z525⟩,⟨Z1448,Z4885,Z1448,Z1448⟩,⟨Z2244,Z5759,Z2244,Z2244⟩,Z2962⟩,⟨⟨Z922,(R (R Z4079 u12 12) u76 76),Z922,Z922⟩,⟨(R u49 (R u1 Z1675 1) 49),(R (R Z4981 u12 12) u76 76),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u109 Z2411 109),Z6910,(R u109 Z2411 109),(R u109 Z2411 109)⟩,Z3060⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3458,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1148,Z4462,Z1148,Z1148⟩,⟨(R Z1945 u40 40),Z5309,(R Z1945 u40 40),(R Z1945 u40 40)⟩,⟨Z2652,(R (R Z7507 u24 24) u88 88),Z2652,Z2652⟩⟩,⟨⟨Z334,Z3708,Z334,Z334⟩,⟨Z1370,(R (R Z4735 u12 12) u76 76),Z1370,Z1370⟩,⟨Z2156,Z5567,Z2156,Z2156⟩,⟨Z2802,(R (R Z7729 u64 64) u128 128),Z2802,Z2802⟩⟩,⟨⟨(R Z561 u76 76),Z3885,(R Z561 u76 76),(R Z561 u76 76)⟩,⟨(R (R u29 (R Z1483 u13 13) 29) u61 61),(R (R Z4930 u12 12) u76 76),(R (R u29 (R Z1483 u13 13) 29) u61 61),(R (R u29 (R Z1483 u13 13) 29) u61 61)⟩,⟨Z2276,Z5863,Z2276,Z2276⟩,Z2984⟩,⟨⟨Z960,(R (R Z4099 u12 12) u76 76),Z960,Z960⟩,⟨Z1754,(R (R Z4999 u12 12) u76 76),Z1754,Z1754⟩,⟨(R u104 (R u80 Z2476 80) 104),(R (R Z7000 u64 64) u128 128),(R u104 (R u80 Z2476 80) 104),(R u104 (R u80 Z2476 80) 104)⟩,(R Z3099 u128 128)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R Z3233 u61 61) u64 64),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1003,(R (R Z4120 u12 12) u76 76),Z1003,Z1003⟩,⟨(R u103 Z1809 103),(R (R Z5022 u12 12) u76 76),(R u103 Z1809 103),(R u103 Z1809 103)⟩,⟨(R u113 Z2519 113),(R (R (R (R Z7117 u24 24) u64 64) u88 88) u128 128),(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨(R Z188 u76 76),Z3540,(R Z188 u76 76),(R Z188 u76 76)⟩,⟨(R u29 Z1255 29),Z4564,(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨(R u104 (R u103 Z2011 103) 104),Z5399,(R u104 (R u103 Z2011 103) 104),(R u104 (R u103 Z2011 103) 104)⟩,⟨(R u49 Z2682 49),(R (R Z7571 u24 24) u88 88),(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨(R u104 Z392 104),Z3762,(R u104 Z392 104),(R u104 Z392 104)⟩,⟨Z1402,Z4794,Z1402,Z1402⟩,⟨Z2185,Z5618,Z2185,Z2185⟩,Z2840⟩,⟨⟨(R u80 Z811 80),Z4034,(R u80 Z811 80),(R u80 Z811 80)⟩,⟨(R u29 Z1564 29),(R (R Z4951 u12 12) u76 76),(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R (R u109 (R Z2328 u77 77) 109) u125 125),Z6812,(R (R u109 (R Z2328 u77 77) 109) u125 125),(R (R u109 (R Z2328 u77 77) 109) u125 125)⟩,Z3016⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3326,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1042,Z4248,Z1042,Z1042⟩,⟨Z1848,(R (R Z5045 u12 12) u76 76),Z1848,Z1848⟩,⟨(R u113 Z2556 113),(R (R Z7232 u24 24) u88 88),(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨Z263,Z3614,Z263,Z263⟩,⟨Z1321,Z4619,Z1321,Z1321⟩,⟨(R u104 (R u103 Z2066 103) 104),Z5452,(R u104 (R u103 Z2066 103) 104),(R u104 (R u103 Z2066 103) 104)⟩,⟨Z2752,(R (R Z7637 u24 24) u88 88),Z2752,Z2752⟩⟩,⟨⟨(R u14 Z478 14),Z3826,(R u14 Z478 14),(R u14 Z478 14)⟩,⟨Z1424,Z4834,Z1424,Z1424⟩,⟨Z2230,Z5699,Z2230,Z2230⟩,(R u113 Z2934 113)⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R (R Z4065 u12 12) u76 76),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1604,(R (R Z4968 u12 12) u76 76),Z1604,Z1604⟩,⟨(R u109 Z2361 109),Z6839,(R u109 Z2361 109),(R u109 Z2361 109)⟩,Z3043⟩⟩,⟨⟨⟨Z87,Z3392,Z87,Z87⟩,⟨(R Z1119 u24 24),Z4387,(R Z1119 u24 24),(R Z1119 u24 24)⟩,⟨(R u45 Z1880 45),Z5229,(R u45 Z1880 45),(R u45 Z1880 45)⟩,⟨(R u113 Z2605 113),(R (R Z7341 u24 24) u88 88),(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨Z303,Z3656,Z303,Z303⟩,⟨Z1353,Z4716,Z1353,Z1353⟩,⟨(R u109 Z2115 109),Z5501,(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨Z2780,(R (R (R (R Z7677 u24 24) u64 64) u88 88) u128 128),Z2780,Z2780⟩⟩,⟨⟨Z532,Z3873,Z532,Z532⟩,⟨Z1457,Z4899,Z1457,Z1457⟩,⟨Z2250,Z5797,Z2250,Z2250⟩,Z2968⟩,⟨⟨Z927,(R (R Z4083 u12 12) u76 76),Z927,Z927⟩,⟨(R u113 (R u65 Z1701 65) 113),(R (R Z4986 u12 12) u76 76),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u109 Z2421 109),(R (R Z6947 u24 24) u88 88),(R u109 Z2421 109),(R u109 Z2421 109)⟩,(R Z3074 u64 64)⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3464,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1167,Z4472,Z1167,Z1167⟩,⟨(R Z1950 u40 40),Z5321,(R Z1950 u40 40),(R Z1950 u40 40)⟩,⟨Z2663,Z7516,Z2663,Z2663⟩⟩,⟨⟨(R u103 Z341 103),Z3718,(R u103 Z341 103),(R u103 Z341 103)⟩,⟨Z1380,(R (R Z4739 u12 12) u76 76),Z1380,Z1380⟩,⟨Z2161,Z5577,Z2161,Z2161⟩,⟨(R u103 Z2816 103),Z7751,(R u103 Z2816 103),(R u103 Z2816 103)⟩⟩,⟨⟨(R (R u14 (R Z693 u13 13) 14) u16 16),(R (R Z3974 u12 12) u76 76),(R (R u14 (R Z693 u13 13) 14) u16 16),(R (R u14 (R Z693 u13 13) 14) u16 16)⟩,⟨(R (R (R u93 (R Z1499 u77 77) 93) u94 94) u125 125),(R (R Z4934 u12 12) u76 76),(R (R (R u93 (R Z1499 u77 77) 93) u94 94) u125 125),(R (R (R u93 (R Z1499 u77 77) 93) u94 94) u125 125)⟩,⟨(R Z2291 u76 76),Z5869,(R Z2291 u76 76),(R Z2291 u76 76)⟩,Z2988⟩,⟨⟨Z969,(R (R Z4103 u12 12) u76 76),Z969,Z969⟩,⟨Z1758,(R (R Z5003 u12 12) u76 76),Z1758,Z1758⟩,⟨(R u49 Z2494 49),(R (R Z7021 u64 64) u128 128),(R u49 Z2494 49),(R u49 Z2494 49)⟩,(R Z3103 u128 128)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R (R Z3258 u125 125) u128 128),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1017,Z4212,Z1017,Z1017⟩,⟨Z1820,(R (R Z5026 u12 12) u76 76),Z1820,Z1820⟩,⟨(R u49 Z2527 49),Z7175,(R u49 Z2527 49),(R u49 Z2527 49)⟩⟩,⟨⟨(R Z192 u76 76),Z3574,(R Z192 u76 76),(R Z192 u76 76)⟩,⟨Z1278,Z4584,Z1278,Z1278⟩,⟨(R u103 Z2021 103),Z5411,(R u103 Z2021 103),(R u103 Z2021 103)⟩,⟨(R u113 Z2714 113),(R (R (R (R Z7577 u24 24) u64 64) u88 88) u128 128),(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨(R u1 Z414 1),Z3767,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1408,Z4811,Z1408,Z1408⟩,⟨Z2189,Z5641,Z2189,Z2189⟩,(R (R (R Z2866 u24 24) u40 40) u64 64)⟩,⟨⟨(R u80 (R (R Z824 u76 76) u78 78) 80),Z4043,(R u80 (R (R Z824 u76 76) u78 78) 80),(R u80 (R (R Z824 u76 76) u78 78) 80)⟩,⟨(R u29 Z1568 29),(R (R Z4955 u12 12) u76 76),(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R u45 Z2332 45),(R (R Z6819 u24 24) u88 88),(R u45 Z2332 45),(R u45 Z2332 45)⟩,Z3028⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3335,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u93 Z1070 93),Z4266,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1854,(R (R Z5049 u12 12) u76 76),Z1854,Z1854⟩,⟨Z2575,Z7246,Z2575,Z2575⟩⟩,⟨⟨Z270,Z3618,Z270,Z270⟩,⟨Z1328,Z4666,Z1328,Z1328⟩,⟨(R u104 Z2071 104),Z5459,(R u104 Z2071 104),(R u104 Z2071 104)⟩,⟨Z2764,(R (R Z7643 u24 24) u88 88),Z2764,Z2764⟩⟩,⟨⟨(R (R Z506 u76 76) u78 78),Z3843,(R (R Z506 u76 76) u78 78),(R (R Z506 u76 76) u78 78)⟩,⟨(R Z1436 u12 12),Z4846,(R Z1436 u12 12),(R Z1436 u12 12)⟩,⟨Z2236,Z5713,Z2236,Z2236⟩,Z2947⟩,⟨⟨Z894,(R (R Z4071 u12 12) u76 76),Z894,Z894⟩,⟨(R (R Z1629 u16 16) u64 64),(R (R Z4973 u12 12) u76 76),(R (R Z1629 u16 16) u64 64),(R (R Z1629 u16 16) u64 64)⟩,⟨(R u45 Z2383 45),Z6851,(R u45 Z2383 45),(R u45 Z2383 45)⟩,Z3047⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3417,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1128,Z4416,Z1128,Z1128⟩,⟨(R u109 Z1906 109),Z5257,(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨(R u113 Z2616 113),(R (R Z7382 u64 64) u128 128),(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨Z314,Z3670,Z314,Z314⟩,⟨(R Z1358 u94 94),Z4723,(R Z1358 u94 94),(R Z1358 u94 94)⟩,⟨Z2133,Z5508,Z2133,Z2133⟩,⟨Z2784,(R (R (R (R Z7687 u24 24) u64 64) u88 88) u128 128),Z2784,Z2784⟩⟩,⟨⟨(R Z537 u12 12),Z3877,(R Z537 u12 12),(R Z537 u12 12)⟩,⟨(R Z1464 u76 76),(R (R Z4921 u12 12) u76 76),(R Z1464 u76 76),(R Z1464 u76 76)⟩,⟨Z2259,Z5809,Z2259,Z2259⟩,Z2972⟩,⟨⟨Z931,(R (R Z4087 u12 12) u76 76),Z931,Z931⟩,⟨Z1723,(R (R Z4990 u12 12) u76 76),Z1723,Z1723⟩,⟨Z2435,(R (R Z6972 u24 24) u88 88),Z2435,Z2435⟩,Z3080⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3489,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R Z1172 u24 24),Z4496,(R Z1172 u24 24),(R Z1172 u24 24)⟩,⟨(R u104 Z1963 104),Z5342,(R u104 Z1963 104),(R u104 Z1963 104)⟩,⟨Z2669,Z7524,Z2669,Z2669⟩⟩,⟨⟨(R u103 Z345 103),Z3729,(R u103 Z345 103),(R u103 Z345 103)⟩,⟨Z1384,(R (R Z4744 u12 12) u76 76),Z1384,Z1384⟩,⟨Z2170,Z5588,Z2170,Z2170⟩,⟨Z2820,(R (R Z7767 u64 64) u128 128),Z2820,Z2820⟩⟩,⟨⟨Z724,Z3984,Z724,Z724⟩,⟨(R u29 Z1504 29),(R (R Z4938 u12 12) u76 76),(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R u45 Z2298 45),Z6769,(R u45 Z2298 45),(R u45 Z2298 45)⟩,Z2992⟩,⟨⟨Z983,(R (R Z4107 u12 12) u76 76),Z983,Z983⟩,⟨Z1762,(R (R Z5008 u12 12) u76 76),Z1762,Z1762⟩,⟨(R u113 Z2507 113),Z7055,(R u113 Z2507 113),(R u113 Z2507 113)⟩,Z3176⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),(R (R Z3205 u125 125) u128 128),(R u1 Z10 1),(R u1 Z10 1)⟩,⟨Z989,(R (R Z4113 u12 12) u76 76),Z989,Z989⟩,⟨(R Z1787 u39 39),(R (R Z5014 u12 12) u76 76),(R Z1787 u39 39),(R Z1787 u39 39)⟩,⟨(R u113 Z2512 113),(R (R Z7106 u64 64) u128 128),(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨Z160,Z3521,Z160,Z160⟩,⟨Z1193,Z4516,Z1193,Z1193⟩,⟨Z1975,Z5376,Z1975,Z1975⟩,⟨Z2674,(R (R Z7551 u64 64) u128 128),Z2674,Z2674⟩⟩,⟨⟨(R (R (R Z377 u16 16) u24 24) u40 40),Z3739,(R (R (R Z377 u16 16) u24 24) u40 40),(R (R (R Z377 u16 16) u24 24) u40 40)⟩,⟨Z1390,(R (R Z4749 u12 12) u76 76),Z1390,Z1390⟩,⟨Z2176,Z5601,Z2176,Z2176⟩,⟨Z2828,Z7824,Z2828,Z2828⟩⟩,⟨⟨(R (R Z747 u13 13) u16 16),Z4007,(R (R Z747 u13 13) u16 16),(R (R Z747 u13 13) u16 16)⟩,⟨(R u29 Z1509 29),(R (R Z4943 u12 12) u76 76),(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R (R u45 (R Z2312 u13 13) 45) u61 61),Z6797,(R (R u45 (R Z2312 u13 13) 45) u61 61),(R (R u45 (R Z2312 u13 13) 45) u61 61)⟩,Z2997⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3317,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1030,Z4228,Z1030,Z1030⟩,⟨Z1832,(R (R Z5038 u12 12) u76 76),Z1832,Z1832⟩,⟨(R u113 Z2549 113),(R (R Z7203 u24 24) u88 88),(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨(R Z244 u77 77),Z3587,(R Z244 u77 77),(R Z244 u77 77)⟩,⟨(R u93 Z1293 93),Z4599,(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨(R u104 (R u103 Z2059 103) 104),Z5432,(R u104 (R u103 Z2059 103) 104),(R u104 (R u103 Z2059 103) 104)⟩,⟨Z2737,(R (R Z7604 u64 64) u128 128),Z2737,Z2737⟩⟩,⟨⟨(R u65 Z447 65),Z3794,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1413,Z4817,Z1413,Z1413⟩,⟨Z2210,Z5651,Z2210,Z2210⟩,(R (R Z2888 u88 88) u128 128)⟩,⟨⟨(R u80 (R (R Z829 u76 76) u78 78) 80),(R (R Z4055 u12 12) u76 76),(R u80 (R (R Z829 u76 76) u78 78) 80),(R u80 (R (R Z829 u76 76) u78 78) 80)⟩,⟨(R u93 Z1583 93),(R (R Z4961 u12 12) u76 76),(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨(R u45 Z2337 45),(R (R Z6826 u24 24) u88 88),(R u45 Z2337 45),(R u45 Z2337 45)⟩,Z3033⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3357,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1091,Z4344,Z1091,Z1091⟩,⟨(R u104 Z1861 104),(R (R Z5054 u12 12) u76 76),(R u104 Z1861 104),(R u104 Z1861 104)⟩,⟨(R u49 Z2588 49),Z7317,(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨Z292,Z3637,Z292,Z292⟩,⟨Z1336,Z4691,Z1336,Z1336⟩,⟨(R u104 Z2082 104),Z5489,(R u104 Z2082 104),(R u104 Z2082 104)⟩,⟨Z2773,(R (R Z7654 u24 24) u88 88),Z2773,Z2773⟩⟩,⟨⟨(R (R Z511 u76 76) u78 78),Z3856,(R (R Z511 u76 76) u78 78),(R (R Z511 u76 76) u78 78)⟩,⟨Z1443,Z4869,Z1443,Z1443⟩,⟨Z2241,Z5723,Z2241,Z2241⟩,Z2958⟩,⟨⟨Z908,(R (R Z4076 u12 12) u76 76),Z908,Z908⟩,⟨(R (R (R Z1654 u88 88) u94 94) u128 128),(R (R Z4978 u12 12) u76 76),(R (R (R Z1654 u88 88) u94 94) u128 128),(R (R (R Z1654 u88 88) u94 94) u128 128)⟩,⟨(R u45 Z2398 45),(R (R Z6882 u64 64) u128 128),(R u45 Z2398 45),(R u45 Z2398 45)⟩,Z3052⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3454,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨(R (R Z1145 u88 88) u94 94),Z4450,(R (R Z1145 u88 88) u94 94),(R (R Z1145 u88 88) u94 94)⟩,⟨Z1931,Z5304,Z1931,Z1931⟩,⟨Z2645,(R (R Z7501 u24 24) u88 88),Z2645,Z2645⟩⟩,⟨⟨Z329,Z3679,Z329,Z329⟩,⟨Z1364,Z4731,Z1364,Z1364⟩,⟨Z2150,Z5531,Z2150,Z2150⟩,⟨Z2792,(R (R Z7717 u64 64) u128 128),Z2792,Z2792⟩⟩,⟨⟨Z557,Z3882,Z557,Z557⟩,⟨(R u29 Z1473 29),(R (R Z4926 u12 12) u76 76),(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨Z2271,Z5851,Z2271,Z2271⟩,Z2979⟩,⟨⟨Z941,(R (R Z4096 u12 12) u76 76),Z941,Z941⟩,⟨Z1749,(R (R Z4996 u12 12) u76 76),Z1749,Z1749⟩,⟨(R (R (R Z2460 u16 16) u40 40) u64 64),(R (R Z6991 u64 64) u128 128),(R (R (R Z2460 u16 16) u40 40) u64 64),(R (R (R Z2460 u16 16) u40 40) u64 64)⟩,Z3093⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R Z3209 u94 94) u125 125),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z997,(R (R Z4117 u12 12) u76 76),Z997,Z997⟩,⟨(R u103 Z1796 103),(R (R Z5018 u12 12) u76 76),(R u103 Z1796 103),(R u103 Z1796 103)⟩,⟨(R u113 Z2516 113),(R (R Z7112 u24 24) u88 88),(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨Z179,Z3531,Z179,Z179⟩,⟨(R Z1198 u88 88),Z4546,(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨(R u104 (R u103 Z2008 103) 104),Z5385,(R u104 (R u103 Z2008 103) 104),(R u104 (R u103 Z2008 103) 104)⟩,⟨Z2678,(R (R Z7567 u24 24) u88 88),Z2678,Z2678⟩⟩,⟨⟨(R u80 Z384 80),Z3759,(R u80 Z384 80),(R u80 Z384 80)⟩,⟨Z1395,Z4780,Z1395,Z1395⟩,⟨Z2182,Z5611,Z2182,Z2182⟩,⟨(R u103 Z2832 103),(R (R Z7841 u64 64) u128 128),(R u103 Z2832 103),(R u103 Z2832 103)⟩⟩,⟨⟨(R u80 Z757 80),Z4027,(R u80 Z757 80),(R u80 Z757 80)⟩,⟨(R u29 Z1555 29),(R (R Z4948 u12 12) u76 76),(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u109 Z2318 109),Z6807,(R u109 Z2318 109),(R u109 Z2318 109)⟩,Z3006⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3321,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R Z1038 u88 88),Z4240,(R Z1038 u88 88),(R Z1038 u88 88)⟩,⟨(R Z1844 u40 40),(R (R Z5042 u12 12) u76 76),(R Z1844 u40 40),(R Z1844 u40 40)⟩,⟨(R u113 Z2553 113),Z7225,(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨(R u14 Z258 14),Z3595,(R u14 Z258 14),(R u14 Z258 14)⟩,⟨Z1315,Z4612,Z1315,Z1315⟩,⟨(R u104 (R u103 Z2063 103) 104),Z5438,(R u104 (R u103 Z2063 103) 104),(R u104 (R u103 Z2063 103) 104)⟩,⟨Z2748,(R (R Z7633 u24 24) u88 88),Z2748,Z2748⟩⟩,⟨⟨(R u14 Z466 14),Z3820,(R u14 Z466 14),(R u14 Z466 14)⟩,⟨Z1418,Z4825,Z1418,Z1418⟩,⟨Z2224,Z5688,Z2224,Z2224⟩,(R u113 Z2927 113)⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R (R Z4061 u12 12) u76 76),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R u93 Z1593 93),(R (R Z4965 u12 12) u76 76),(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u109 Z2357 109),Z6833,(R u109 Z2357 109),(R u109 Z2357 109)⟩,Z3038⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3382,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R Z1116 u24 24),Z4367,(R Z1116 u24 24),(R Z1116 u24 24)⟩,⟨Z1868,Z5208,Z1868,Z1868⟩,⟨(R u113 Z2602 113),(R (R Z7331 u64 64) u128 128),(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨(R Z298 u78 78),Z3647,(R Z298 u78 78),(R Z298 u78 78)⟩,⟨Z1347,Z4702,Z1347,Z1347⟩,⟨(R u45 Z2096 45),Z5498,(R u45 Z2096 45),(R u45 Z2096 45)⟩,⟨Z2777,(R (R Z7668 u24 24) u88 88),Z2777,Z2777⟩⟩,⟨⟨Z529,Z3864,Z529,Z529⟩,⟨Z1450,Z4887,Z1450,Z1450⟩,⟨Z2245,Z5770,Z2245,Z2245⟩,Z2963⟩,⟨⟨Z923,(R (R Z4080 u12 12) u76 76),Z923,Z923⟩,⟨(R u49 (R u1 Z1678 1) 49),(R (R Z4982 u12 12) u76 76),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u109 Z2412 109),Z6911,(R u109 Z2412 109),(R u109 Z2412 109)⟩,Z3062⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3460,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1160,Z4466,Z1160,Z1160⟩,⟨(R Z1946 u40 40),Z5312,(R Z1946 u40 40),(R Z1946 u40 40)⟩,⟨Z2659,(R (R (R (R Z7511 u24 24) u64 64) u88 88) u128 128),Z2659,Z2659⟩⟩,⟨⟨(R u103 Z335 103),Z3710,(R u103 Z335 103),(R u103 Z335 103)⟩,⟨Z1374,(R (R Z4736 u12 12) u76 76),Z1374,Z1374⟩,⟨Z2157,Z5568,Z2157,Z2157⟩,⟨Z2805,(R (R Z7731 u64 64) u128 128),Z2805,Z2805⟩⟩,⟨⟨(R Z562 u76 76),Z3886,(R Z562 u76 76),(R Z562 u76 76)⟩,⟨(R u93 Z1489 93),(R (R Z4931 u12 12) u76 76),(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨Z2280,Z5864,Z2280,Z2280⟩,Z2985⟩,⟨⟨Z962,(R (R Z4100 u12 12) u76 76),Z962,Z962⟩,⟨Z1755,(R (R Z5000 u12 12) u76 76),Z1755,Z1755⟩,⟨(R u104 (R u80 Z2479 80) 104),(R (R Z7008 u64 64) u128 128),(R u104 (R u80 Z2479 80) 104),(R u104 (R u80 Z2479 80) 104)⟩,(R Z3100 u128 128)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R Z3234 u61 61) u64 64),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1004,Z4196,Z1004,Z1004⟩,⟨(R u103 Z1810 103),(R (R Z5023 u12 12) u76 76),(R u103 Z1810 103),(R u103 Z1810 103)⟩,⟨(R u113 Z2521 113),(R (R Z7127 u64 64) u128 128),(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨(R Z189 u76 76),Z3559,(R Z189 u76 76),(R Z189 u76 76)⟩,⟨(R u29 Z1261 29),Z4565,(R u29 Z1261 29),(R u29 Z1261 29)⟩,⟨(R u104 (R u103 Z2013 103) 104),Z5404,(R u104 (R u103 Z2013 103) 104),(R u104 (R u103 Z2013 103) 104)⟩,⟨(R Z2705 u61 61),(R (R Z7572 u24 24) u88 88),(R Z2705 u61 61),(R Z2705 u61 61)⟩⟩,⟨⟨(R u104 (R u80 Z394 80) 104),Z3763,(R u104 (R u80 Z394 80) 104),(R u104 (R u80 Z394 80) 104)⟩,⟨Z1403,Z4799,Z1403,Z1403⟩,⟨Z2186,Z5620,Z2186,Z2186⟩,(R (R Z2861 u40 40) u64 64)⟩,⟨⟨(R u80 Z812 80),Z4035,(R u80 Z812 80),(R u80 Z812 80)⟩,⟨(R u29 Z1565 29),(R (R Z4952 u12 12) u76 76),(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨Z2329,Z6815,Z2329,Z2329⟩,Z3018⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3327,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u29 Z1044 29),Z4251,(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨(R u104 Z1849 104),(R (R Z5046 u12 12) u76 76),(R u104 Z1849 104),(R u104 Z1849 104)⟩,⟨(R u113 Z2557 113),(R (R Z7234 u24 24) u88 88),(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨(R u14 Z264 14),Z3615,(R u14 Z264 14),(R u14 Z264 14)⟩,⟨Z1322,Z4620,Z1322,Z1322⟩,⟨(R u104 Z2068 104),Z5453,(R u104 Z2068 104),(R u104 Z2068 104)⟩,⟨Z2754,(R (R Z7638 u24 24) u88 88),Z2754,Z2754⟩⟩,⟨⟨(R Z483 u12 12),Z3827,(R Z483 u12 12),(R Z483 u12 12)⟩,⟨Z1426,Z4836,Z1426,Z1426⟩,⟨Z2231,Z5700,Z2231,Z2231⟩,(R u113 Z2939 113)⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R (R Z4066 u12 12) u76 76),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1606,(R (R Z4969 u12 12) u76 76),Z1606,Z1606⟩,⟨(R u109 Z2363 109),Z6845,(R u109 Z2363 109),(R u109 Z2363 109)⟩,Z3044⟩⟩,⟨⟨⟨Z88,Z3393,Z88,Z88⟩,⟨Z1120,Z4388,Z1120,Z1120⟩,⟨(R Z1894 u39 39),Z5230,(R Z1894 u39 39),(R Z1894 u39 39)⟩,⟨(R u113 Z2612 113),(R (R (R (R Z7342 u24 24) u64 64) u88 88) u128 128),(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨Z305,Z3661,Z305,Z305⟩,⟨(R Z1354 u94 94),Z4719,(R Z1354 u94 94),(R Z1354 u94 94)⟩,⟨(R u109 Z2116 109),Z5502,(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨Z2781,(R (R (R (R Z7681 u24 24) u64 64) u88 88) u128 128),Z2781,Z2781⟩⟩,⟨⟨(R Z534 u12 12),Z3874,(R Z534 u12 12),(R Z534 u12 12)⟩,⟨(R Z1460 u76 76),Z4900,(R Z1460 u76 76),(R Z1460 u76 76)⟩,⟨Z2253,Z5804,Z2253,Z2253⟩,Z2969⟩,⟨⟨Z928,(R (R Z4084 u12 12) u76 76),Z928,Z928⟩,⟨(R u113 (R u65 Z1704 65) 113),(R (R Z4987 u12 12) u76 76),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u109 (R u103 Z2422 103) 109),(R (R Z6958 u64 64) u128 128),(R u109 (R u103 Z2422 103) 109),(R u109 (R u103 Z2422 103) 109)⟩,(R Z3075 u64 64)⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3465,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R Z1169 u24 24),Z4493,(R Z1169 u24 24),(R Z1169 u24 24)⟩,⟨(R u104 Z1951 104),Z5322,(R u104 Z1951 104),(R u104 Z1951 104)⟩,⟨Z2664,Z7519,Z2664,Z2664⟩⟩,⟨⟨(R u103 Z342 103),Z3719,(R u103 Z342 103),(R u103 Z342 103)⟩,⟨Z1381,(R (R Z4740 u12 12) u76 76),Z1381,Z1381⟩,⟨Z2164,Z5578,Z2164,Z2164⟩,⟨Z2817,(R (R Z7753 u64 64) u128 128),Z2817,Z2817⟩⟩,⟨⟨(R (R u14 (R Z694 u13 13) 14) u16 16),(R (R Z3975 u12 12) u76 76),(R (R u14 (R Z694 u13 13) 14) u16 16),(R (R u14 (R Z694 u13 13) 14) u16 16)⟩,⟨(R u29 Z1501 29),(R (R Z4935 u12 12) u76 76),(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R Z2293 u76 76),(R (R Z6719 u24 24) u88 88),(R Z2293 u76 76),(R Z2293 u76 76)⟩,Z2989⟩,⟨⟨Z971,(R (R Z4104 u12 12) u76 76),Z971,Z971⟩,⟨Z1759,(R (R Z5005 u12 12) u76 76),Z1759,Z1759⟩,⟨(R u49 Z2496 49),(R (R Z7030 u64 64) u128 128),(R u49 Z2496 49),(R u49 Z2496 49)⟩,(R Z3104 u128 128)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R (R Z3259 u125 125) u128 128),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1023,Z4215,Z1023,Z1023⟩,⟨Z1821,(R (R Z5027 u12 12) u76 76),Z1821,Z1821⟩,⟨(R u49 Z2529 49),Z7177,(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨(R Z193 u76 76),Z3575,(R Z193 u76 76),(R Z193 u76 76)⟩,⟨(R u93 Z1281 93),Z4587,(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨(R u103 Z2022 103),Z5413,(R u103 Z2022 103),(R u103 Z2022 103)⟩,⟨(R u113 Z2720 113),Z7578,(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨(R u1 Z420 1),Z3769,(R u1 Z420 1),(R u1 Z420 1)⟩,⟨Z1409,Z4812,Z1409,Z1409⟩,⟨Z2197,Z5642,Z2197,Z2197⟩,Z2867⟩,⟨⟨(R u80 (R (R Z825 u76 76) u78 78) 80),Z4044,(R u80 (R (R Z825 u76 76) u78 78) 80),(R u80 (R (R Z825 u76 76) u78 78) 80)⟩,⟨(R u29 Z1569 29),(R (R Z4956 u12 12) u76 76),(R u29 Z1569 29),(R u29 Z1569 29)⟩,⟨(R u45 (R u14 Z2333 14) 45),(R (R Z6820 u24 24) u88 88),(R u45 (R u14 Z2333 14) 45),(R u45 (R u14 Z2333 14) 45)⟩,Z3029⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3337,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u93 Z1076 93),Z4318,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨(R u104 Z1855 104),(R (R Z5050 u12 12) u76 76),(R u104 Z1855 104),(R u104 Z1855 104)⟩,⟨(R u49 Z2577 49),(R (R Z7247 u64 64) u128 128),(R u49 Z2577 49),(R u49 Z2577 49)⟩⟩,⟨⟨Z276,Z3619,Z276,Z276⟩,⟨Z1329,Z4672,Z1329,Z1329⟩,⟨(R u104 Z2072 104),Z5472,(R u104 Z2072 104),(R u104 Z2072 104)⟩,⟨Z2768,(R (R Z7645 u24 24) u88 88),Z2768,Z2768⟩⟩,⟨⟨(R (R Z507 u76 76) u78 78),Z3847,(R (R Z507 u76 76) u78 78),(R (R Z507 u76 76) u78 78)⟩,⟨(R Z1437 u12 12),Z4848,(R Z1437 u12 12),(R Z1437 u12 12)⟩,⟨Z2237,Z5715,Z2237,Z2237⟩,Z2950⟩,⟨⟨Z895,(R (R Z4072 u12 12) u76 76),Z895,Z895⟩,⟨(R (R (R Z1630 u16 16) u24 24) u64 64),(R (R Z4974 u12 12) u76 76),(R (R (R Z1630 u16 16) u24 24) u64 64),(R (R (R Z1630 u16 16) u24 24) u64 64)⟩,⟨(R u45 Z2385 45),Z6853,(R u45 Z2385 45),(R u45 Z2385 45)⟩,Z3048⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3424,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1131,Z4435,Z1131,Z1131⟩,⟨(R u109 (R u103 Z1911 103) 109),Z5283,(R u109 (R u103 Z1911 103) 109),(R u109 (R u103 Z1911 103) 109)⟩,⟨(R u113 Z2617 113),(R (R Z7489 u24 24) u88 88),(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨Z317,Z3672,Z317,Z317⟩,⟨(R Z1359 u94 94),Z4724,(R Z1359 u94 94),(R Z1359 u94 94)⟩,⟨Z2136,Z5516,Z2136,Z2136⟩,⟨Z2785,Z7688,Z2785,Z2785⟩⟩,⟨⟨Z550,Z3878,Z550,Z550⟩,⟨(R Z1465 u76 76),(R (R Z4922 u12 12) u76 76),(R Z1465 u76 76),(R Z1465 u76 76)⟩,⟨(R Z2265 u12 12),Z5838,(R Z2265 u12 12),(R Z2265 u12 12)⟩,Z2973⟩,⟨⟨Z932,(R (R Z4088 u12 12) u76 76),Z932,Z932⟩,⟨Z1727,(R (R Z4991 u12 12) u76 76),Z1727,Z1727⟩,⟨(R (R Z2456 u40 40) u64 64),(R (R Z6979 u24 24) u88 88),(R (R Z2456 u40 40) u64 64),(R (R Z2456 u40 40) u64 64)⟩,Z3082⟩⟩,⟨⟨⟨Z139,Z3493,Z139,Z139⟩,⟨(R Z1173 u24 24),Z4502,(R Z1173 u24 24),(R Z1173 u24 24)⟩,⟨(R u104 Z1964 104),Z5353,(R u104 Z1964 104),(R u104 Z1964 104)⟩,⟨Z2670,Z7526,Z2670,Z2670⟩⟩,⟨⟨(R u103 Z346 103),Z3733,(R u103 Z346 103),(R u103 Z346 103)⟩,⟨Z1385,(R (R Z4745 u12 12) u76 76),Z1385,Z1385⟩,⟨Z2171,Z5592,Z2171,Z2171⟩,⟨(R u103 Z2821 103),(R (R Z7781 u64 64) u128 128),(R u103 Z2821 103),(R u103 Z2821 103)⟩⟩,⟨⟨Z741,Z3990,Z741,Z741⟩,⟨(R u29 Z1505 29),(R (R Z4939 u12 12) u76 76),(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u45 Z2299 45),Z6793,(R u45 Z2299 45),(R u45 Z2299 45)⟩,Z2993⟩,⟨⟨Z984,(R (R Z4108 u12 12) u76 76),Z984,Z984⟩,⟨Z1763,(R (R Z5009 u12 12) u76 76),Z1763,Z1763⟩,⟨(R u113 Z2508 113),(R (R Z7056 u24 24) u88 88),(R u113 Z2508 113),(R u113 Z2508 113)⟩,(R (R Z3181 u61 61) u64 64)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),(R (R (R Z3206 u94 94) u125 125) u128 128),(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z991,(R (R Z4114 u12 12) u76 76),Z991,Z991⟩,⟨(R Z1788 u39 39),(R (R Z5015 u12 12) u76 76),(R Z1788 u39 39),(R Z1788 u39 39)⟩,⟨(R u113 Z2513 113),(R (R Z7108 u24 24) u88 88),(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨(R Z165 u12 12),Z3527,(R Z165 u12 12),(R Z165 u12 12)⟩,⟨(R Z1195 u88 88),Z4520,(R Z1195 u88 88),(R Z1195 u88 88)⟩,⟨(R u104 (R u103 Z2004 103) 104),Z5378,(R u104 (R u103 Z2004 103) 104),(R u104 (R u103 Z2004 103) 104)⟩,⟨Z2675,(R (R Z7560 u64 64) u128 128),Z2675,Z2675⟩⟩,⟨⟨(R (R (R Z378 u16 16) u24 24) u40 40),Z3741,(R (R (R Z378 u16 16) u24 24) u40 40),(R (R (R Z378 u16 16) u24 24) u40 40)⟩,⟨Z1392,(R (R Z4750 u12 12) u76 76),Z1392,Z1392⟩,⟨Z2179,Z5603,Z2179,Z2179⟩,⟨(R u103 Z2829 103),(R (R Z7826 u64 64) u128 128),(R u103 Z2829 103),(R u103 Z2829 103)⟩⟩,⟨⟨(R (R Z748 u13 13) u16 16),Z4015,(R (R Z748 u13 13) u16 16),(R (R Z748 u13 13) u16 16)⟩,⟨(R u29 (R u14 Z1510 14) 29),(R (R Z4945 u12 12) u76 76),(R u29 (R u14 Z1510 14) 29),(R u29 (R u14 Z1510 14) 29)⟩,⟨(R u109 Z2313 109),Z6800,(R u109 Z2313 109),(R u109 Z2313 109)⟩,Z2998⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3318,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1031,Z4231,Z1031,Z1031⟩,⟨Z1833,(R (R Z5039 u12 12) u76 76),Z1833,Z1833⟩,⟨(R u113 Z2550 113),(R (R Z7215 u24 24) u88 88),(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨Z247,Z3589,Z247,Z247⟩,⟨(R u93 Z1299 93),Z4600,(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨(R u104 (R u103 Z2060 103) 104),Z5433,(R u104 (R u103 Z2060 103) 104),(R u104 (R u103 Z2060 103) 104)⟩,⟨Z2743,(R (R Z7617 u64 64) u128 128),Z2743,Z2743⟩⟩,⟨⟨(R Z455 u77 77),Z3800,(R Z455 u77 77),(R Z455 u77 77)⟩,⟨Z1414,Z4819,Z1414,Z1414⟩,⟨Z2212,Z5652,Z2212,Z2212⟩,(R u49 Z2895 49)⟩,⟨⟨Z830,(R (R Z4056 u12 12) u76 76),Z830,Z830⟩,⟨(R u93 Z1590 93),(R (R Z4962 u12 12) u76 76),(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u45 (R u14 Z2338 14) 45),(R (R (R (R Z6828 u24 24) u64 64) u88 88) u128 128),(R u45 (R u14 Z2338 14) 45),(R u45 (R u14 Z2338 14) 45)⟩,Z3034⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3359,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1095,Z4350,Z1095,Z1095⟩,⟨(R u104 Z1862 104),(R (R Z5055 u12 12) u76 76),(R u104 Z1862 104),(R u104 Z1862 104)⟩,⟨(R u49 Z2589 49),Z7318,(R u49 Z2589 49),(R u49 Z2589 49)⟩⟩,⟨⟨(R Z294 u78 78),Z3639,(R Z294 u78 78),(R Z294 u78 78)⟩,⟨Z1337,Z4692,Z1337,Z1337⟩,⟨Z2083,Z5490,Z2083,Z2083⟩,⟨Z2774,(R (R Z7655 u24 24) u88 88),Z2774,Z2774⟩⟩,⟨⟨Z512,Z3859,Z512,Z512⟩,⟨Z1444,Z4872,Z1444,Z1444⟩,⟨Z2242,Z5734,Z2242,Z2242⟩,Z2959⟩,⟨⟨Z920,(R (R Z4077 u12 12) u76 76),Z920,Z920⟩,⟨Z1659,(R (R Z4979 u12 12) u76 76),Z1659,Z1659⟩,⟨(R u109 Z2409 109),Z6904,(R u109 Z2409 109),(R u109 Z2409 109)⟩,Z3055⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3455,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R Z1146 u94 94),Z4452,(R Z1146 u94 94),(R Z1146 u94 94)⟩,⟨Z1934,Z5306,Z1934,Z1934⟩,⟨Z2646,(R (R Z7505 u24 24) u88 88),Z2646,Z2646⟩⟩,⟨⟨Z331,Z3706,Z331,Z331⟩,⟨Z1368,Z4732,Z1368,Z1368⟩,⟨Z2151,Z5552,Z2151,Z2151⟩,⟨Z2794,(R (R Z7722 u64 64) u128 128),Z2794,Z2794⟩⟩,⟨⟨(R Z559 u76 76),Z3883,(R Z559 u76 76),(R Z559 u76 76)⟩,⟨(R u29 Z1474 29),(R (R Z4927 u12 12) u76 76),(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨Z2273,Z5854,Z2273,Z2273⟩,Z2982⟩,⟨⟨Z953,(R (R Z4097 u12 12) u76 76),Z953,Z953⟩,⟨Z1750,(R (R Z4997 u12 12) u76 76),Z1750,Z1750⟩,⟨(R (R (R Z2461 u16 16) u40 40) u64 64),Z6994,(R (R (R Z2461 u16 16) u40 40) u64 64),(R (R (R Z2461 u16 16) u40 40) u64 64)⟩,Z3094⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3211,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z998,(R (R Z4118 u12 12) u76 76),Z998,Z998⟩,⟨Z1799,(R (R Z5019 u12 12) u76 76),Z1799,Z1799⟩,⟨(R u113 Z2517 113),(R (R Z7115 u24 24) u88 88),(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨Z183,Z3536,Z183,Z183⟩,⟨(R Z1199 u88 88),Z4548,(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨(R u104 (R u103 Z2009 103) 104),Z5386,(R u104 (R u103 Z2009 103) 104),(R u104 (R u103 Z2009 103) 104)⟩,⟨Z2679,(R (R Z7568 u24 24) u88 88),Z2679,Z2679⟩⟩,⟨⟨(R u104 (R u80 Z388 80) 104),Z3760,(R u104 (R u80 Z388 80) 104),(R u104 (R u80 Z388 80) 104)⟩,⟨Z1396,Z4781,Z1396,Z1396⟩,⟨Z2183,Z5615,Z2183,Z2183⟩,⟨(R u103 Z2833 103),(R (R Z7847 u64 64) u128 128),(R u103 Z2833 103),(R u103 Z2833 103)⟩⟩,⟨⟨(R u80 Z758 80),Z4028,(R u80 Z758 80),(R u80 Z758 80)⟩,⟨(R u29 Z1556 29),(R (R Z4949 u12 12) u76 76),(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u109 Z2319 109),Z6808,(R u109 Z2319 109),(R u109 Z2319 109)⟩,Z3009⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3323,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R Z1040 u88 88),Z4244,(R Z1040 u88 88),(R Z1040 u88 88)⟩,⟨(R u104 Z1845 104),(R (R Z5043 u12 12) u76 76),(R u104 Z1845 104),(R u104 Z1845 104)⟩,⟨(R u113 Z2554 113),(R (R Z7226 u64 64) u128 128),(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨(R u14 Z261 14),Z3596,(R u14 Z261 14),(R u14 Z261 14)⟩,⟨Z1316,Z4615,Z1316,Z1316⟩,⟨(R u104 (R u103 Z2064 103) 104),Z5441,(R u104 (R u103 Z2064 103) 104),(R u104 (R u103 Z2064 103) 104)⟩,⟨Z2749,(R (R Z7634 u24 24) u88 88),Z2749,Z2749⟩⟩,⟨⟨(R u14 Z476 14),Z3821,(R u14 Z476 14),(R u14 Z476 14)⟩,⟨Z1420,Z4827,Z1420,Z1420⟩,⟨Z2225,Z5697,Z2225,Z2225⟩,(R u113 Z2928 113)⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R (R Z4062 u12 12) u76 76),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u93 Z1594 93),(R (R Z4966 u12 12) u76 76),(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R u109 Z2358 109),Z6836,(R u109 Z2358 109),(R u109 Z2358 109)⟩,Z3041⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3385,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R Z1117 u24 24),Z4368,(R Z1117 u24 24),(R Z1117 u24 24)⟩,⟨Z1871,Z5217,Z1871,Z1871⟩,⟨(R u113 Z2603 113),(R (R Z7332 u24 24) u88 88),(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨(R Z299 u78 78),Z3649,(R Z299 u78 78),(R Z299 u78 78)⟩,⟨Z1348,Z4704,Z1348,Z1348⟩,⟨Z2107,Z5499,Z2107,Z2107⟩,⟨Z2778,(R (R Z7670 u24 24) u88 88),Z2778,Z2778⟩⟩,⟨⟨Z530,Z3866,Z530,Z530⟩,⟨Z1452,Z4888,Z1452,Z1452⟩,⟨Z2247,Z5775,Z2247,Z2247⟩,Z2964⟩,⟨⟨Z924,(R (R Z4081 u12 12) u76 76),Z924,Z924⟩,⟨(R u49 (R u1 Z1679 1) 49),(R (R Z4984 u12 12) u76 76),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u109 (R u103 Z2419 103) 109),Z6912,(R u109 (R u103 Z2419 103) 109),(R u109 (R u103 Z2419 103) 109)⟩,Z3068⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3462,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1161,Z4467,Z1161,Z1161⟩,⟨(R Z1947 u40 40),Z5317,(R Z1947 u40 40),(R Z1947 u40 40)⟩,⟨Z2661,Z7512,Z2661,Z2661⟩⟩,⟨⟨(R u103 Z336 103),Z3715,(R u103 Z336 103),(R u103 Z336 103)⟩,⟨Z1375,(R (R Z4737 u12 12) u76 76),Z1375,Z1375⟩,⟨Z2158,Z5570,Z2158,Z2158⟩,⟨(R Z2810 u39 39),(R (R Z7740 u64 64) u128 128),(R Z2810 u39 39),(R Z2810 u39 39)⟩⟩,⟨⟨(R Z563 u76 76),(R (R Z3898 u12 12) u76 76),(R Z563 u76 76),(R Z563 u76 76)⟩,⟨(R u93 Z1490 93),(R (R Z4932 u12 12) u76 76),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨Z2282,Z5866,Z2282,Z2282⟩,Z2986⟩,⟨⟨Z967,(R (R Z4101 u12 12) u76 76),Z967,Z967⟩,⟨Z1756,(R (R Z5001 u12 12) u76 76),Z1756,Z1756⟩,⟨(R u49 Z2490 49),Z7017,(R u49 Z2490 49),(R u49 Z2490 49)⟩,(R Z3101 u128 128)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z3235 u61 61) u64 64),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1005,Z4200,Z1005,Z1005⟩,⟨Z1815,(R (R Z5024 u12 12) u76 76),Z1815,Z1815⟩,⟨Z2522,(R (R Z7157 u64 64) u128 128),Z2522,Z2522⟩⟩,⟨⟨Z190,Z3566,Z190,Z190⟩,⟨(R u29 Z1266 29),Z4567,(R u29 Z1266 29),(R u29 Z1266 29)⟩,⟨(R u103 Z2015 103),Z5408,(R u103 Z2015 103),(R u103 Z2015 103)⟩,⟨(R u113 Z2708 113),(R (R Z7573 u24 24) u88 88),(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨(R u104 (R u80 Z397 80) 104),Z3764,(R u104 (R u80 Z397 80) 104),(R u104 (R u80 Z397 80) 104)⟩,⟨Z1406,Z4804,Z1406,Z1406⟩,⟨Z2187,Z5638,Z2187,Z2187⟩,(R (R (R Z2864 u24 24) u40 40) u64 64)⟩,⟨⟨(R u80 Z813 80),Z4036,(R u80 Z813 80),(R u80 Z813 80)⟩,⟨(R u29 Z1566 29),(R (R Z4953 u12 12) u76 76),(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R u45 Z2330 45),(R (R Z6817 u64 64) u128 128),(R u45 Z2330 45),(R u45 Z2330 45)⟩,Z3023⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3331,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u29 Z1057 29),Z4252,(R u29 Z1057 29),(R u29 Z1057 29)⟩,⟨(R u104 Z1850 104),(R (R Z5047 u12 12) u76 76),(R u104 Z1850 104),(R u104 Z1850 104)⟩,⟨(R u113 Z2558 113),(R (R Z7235 u24 24) u88 88),(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨(R u14 Z265 14),Z3616,(R u14 Z265 14),(R u14 Z265 14)⟩,⟨Z1323,Z4656,Z1323,Z1323⟩,⟨(R u104 Z2069 104),Z5455,(R u104 Z2069 104),(R u104 Z2069 104)⟩,⟨Z2757,(R (R Z7641 u24 24) u88 88),Z2757,Z2757⟩⟩,⟨⟨Z495,Z3829,Z495,Z495⟩,⟨Z1428,Z4837,Z1428,Z1428⟩,⟨Z2232,Z5701,Z2232,Z2232⟩,(R Z2942 u125 125)⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R (R Z4068 u12 12) u76 76),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R (R Z1627 u16 16) u24 24),(R (R Z4970 u12 12) u76 76),(R (R Z1627 u16 16) u24 24),(R (R Z1627 u16 16) u24 24)⟩,⟨(R Z2381 u78 78),(R (R Z6847 u64 64) u128 128),(R Z2381 u78 78),(R Z2381 u78 78)⟩,Z3045⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3395,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R Z1121 u24 24),Z4402,(R Z1121 u24 24),(R Z1121 u24 24)⟩,⟨(R u109 (R u103 Z1899 103) 109),Z5244,(R u109 (R u103 Z1899 103) 109),(R u109 (R u103 Z1899 103) 109)⟩,⟨(R u113 Z2614 113),(R (R Z7352 u64 64) u128 128),(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨Z306,Z3665,Z306,Z306⟩,⟨(R Z1355 u94 94),Z4720,(R Z1355 u94 94),(R Z1355 u94 94)⟩,⟨(R u109 Z2121 109),Z5504,(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨Z2782,(R (R (R (R Z7684 u24 24) u64 64) u88 88) u128 128),Z2782,Z2782⟩⟩,⟨⟨(R Z535 u12 12),Z3875,(R Z535 u12 12),(R Z535 u12 12)⟩,⟨(R Z1462 u76 76),Z4902,(R Z1462 u76 76),(R Z1462 u76 76)⟩,⟨Z2254,Z5807,Z2254,Z2254⟩,Z2970⟩,⟨⟨Z929,(R (R Z4085 u12 12) u76 76),Z929,Z929⟩,⟨(R u113 (R u65 Z1705 65) 113),(R (R Z4988 u12 12) u76 76),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u109 (R u103 Z2423 103) 109),(R (R Z6959 u24 24) u88 88),(R u109 (R u103 Z2423 103) 109),(R u109 (R u103 Z2423 103) 109)⟩,(R Z3077 u64 64)⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3467,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R Z1170 u24 24),Z4494,(R Z1170 u24 24),(R Z1170 u24 24)⟩,⟨(R u104 Z1961 104),Z5328,(R u104 Z1961 104),(R u104 Z1961 104)⟩,⟨Z2665,(R (R Z7521 u64 64) u128 128),Z2665,Z2665⟩⟩,⟨⟨Z343,Z3722,Z343,Z343⟩,⟨Z1382,(R (R Z4741 u12 12) u76 76),Z1382,Z1382⟩,⟨Z2165,Z5579,Z2165,Z2165⟩,⟨Z2818,(R (R Z7758 u64 64) u128 128),Z2818,Z2818⟩⟩,⟨⟨(R (R u14 (R Z695 u13 13) 14) u16 16),(R (R Z3976 u12 12) u76 76),(R (R u14 (R Z695 u13 13) 14) u16 16),(R (R u14 (R Z695 u13 13) 14) u16 16)⟩,⟨(R u29 Z1502 29),(R (R Z4936 u12 12) u76 76),(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R Z2294 u76 76),Z6722,(R Z2294 u76 76),(R Z2294 u76 76)⟩,Z2990⟩,⟨⟨Z979,(R (R Z4105 u12 12) u76 76),Z979,Z979⟩,⟨Z1760,(R (R Z5006 u12 12) u76 76),Z1760,Z1760⟩,⟨(R u49 Z2505 49),(R (R Z7036 u64 64) u128 128),(R u49 Z2505 49),(R u49 Z2505 49)⟩,Z3158⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R (R Z3260 u125 125) u128 128),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1024,Z4216,Z1024,Z1024⟩,⟨Z1822,(R (R Z5028 u12 12) u76 76),Z1822,Z1822⟩,⟨(R u49 Z2530 49),Z7185,(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨(R u1 Z195 1),Z3577,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R u93 Z1286 93),Z4588,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R u103 Z2029 103),Z5414,(R u103 Z2029 103),(R u103 Z2029 103)⟩,⟨(R Z2731 u125 125),Z7582,(R Z2731 u125 125),(R Z2731 u125 125)⟩⟩,⟨⟨(R u1 Z421 1),Z3771,(R u1 Z421 1),(R u1 Z421 1)⟩,⟨Z1410,Z4813,Z1410,Z1410⟩,⟨Z2198,Z5643,Z2198,Z2198⟩,(R u104 Z2869 104)⟩,⟨⟨(R u80 (R (R Z826 u76 76) u78 78) 80),Z4047,(R u80 (R (R Z826 u76 76) u78 78) 80),(R u80 (R (R Z826 u76 76) u78 78) 80)⟩,⟨(R u93 Z1580 93),(R (R Z4957 u12 12) u76 76),(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u45 Z2334 45),(R (R Z6822 u24 24) u88 88),(R u45 Z2334 45),(R u45 Z2334 45)⟩,Z3030⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3339,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u93 Z1077 93),Z4320,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨(R u104 Z1856 104),(R (R Z5051 u12 12) u76 76),(R u104 Z1856 104),(R u104 Z1856 104)⟩,⟨(R u49 Z2578 49),(R (R Z7277 u64 64) u128 128),(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨Z283,Z3620,Z283,Z283⟩,⟨Z1330,Z4676,Z1330,Z1330⟩,⟨(R u104 Z2074 104),Z5475,(R u104 Z2074 104),(R u104 Z2074 104)⟩,⟨Z2769,(R (R Z7646 u24 24) u88 88),Z2769,Z2769⟩⟩,⟨⟨(R (R Z508 u76 76) u78 78),Z3848,(R (R Z508 u76 76) u78 78),(R (R Z508 u76 76) u78 78)⟩,⟨(R Z1439 u12 12),Z4852,(R Z1439 u12 12),(R Z1439 u12 12)⟩,⟨Z2238,Z5718,Z2238,Z2238⟩,Z2952⟩,⟨⟨Z904,(R (R Z4073 u12 12) u76 76),Z904,Z904⟩,⟨(R (R (R Z1631 u16 16) u24 24) u64 64),(R (R Z4975 u12 12) u76 76),(R (R (R Z1631 u16 16) u24 24) u64 64),(R (R (R Z1631 u16 16) u24 24) u64 64)⟩,⟨(R u45 Z2386 45),(R (R Z6855 u64 64) u128 128),(R u45 Z2386 45),(R u45 Z2386 45)⟩,Z3049⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3427,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨Z1140,Z4436,Z1140,Z1140⟩,⟨(R u109 (R u103 Z1912 103) 109),Z5293,(R u109 (R u103 Z1912 103) 109),(R u109 (R u103 Z1912 103) 109)⟩,⟨Z2628,Z7490,Z2628,Z2628⟩⟩,⟨⟨(R Z323 u39 39),Z3674,(R Z323 u39 39),(R Z323 u39 39)⟩,⟨Z1360,Z4726,Z1360,Z1360⟩,⟨Z2144,Z5518,Z2144,Z2144⟩,⟨Z2786,Z7690,Z2786,Z2786⟩⟩,⟨⟨Z551,Z3879,Z551,Z551⟩,⟨(R u29 Z1468 29),(R (R Z4923 u12 12) u76 76),(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R Z2268 u12 12),Z5843,(R Z2268 u12 12),(R Z2268 u12 12)⟩,Z2975⟩,⟨⟨Z933,(R (R Z4093 u12 12) u76 76),Z933,Z933⟩,⟨Z1735,(R (R Z4992 u12 12) u76 76),Z1735,Z1735⟩,⟨(R (R Z2457 u16 16) u40 40),(R (R Z6980 u24 24) u88 88),(R (R Z2457 u16 16) u40 40),(R (R Z2457 u16 16) u40 40)⟩,Z3086⟩⟩,⟨⟨⟨Z141,Z3495,Z141,Z141⟩,⟨Z1186,Z4508,Z1186,Z1186⟩,⟨(R u104 Z1966 104),Z5358,(R u104 Z1966 104),(R u104 Z1966 104)⟩,⟨Z2671,(R (R Z7530 u64 64) u128 128),Z2671,Z2671⟩⟩,⟨⟨Z347,Z3735,Z347,Z347⟩,⟨Z1386,(R (R Z4746 u12 12) u76 76),Z1386,Z1386⟩,⟨Z2173,Z5593,Z2173,Z2173⟩,⟨Z2822,(R (R Z7790 u64 64) u128 128),Z2822,Z2822⟩⟩,⟨⟨Z742,Z3991,Z742,Z742⟩,⟨(R u29 (R u14 Z1506 14) 29),(R (R Z4940 u12 12) u76 76),(R u29 (R u14 Z1506 14) 29),(R u29 (R u14 Z1506 14) 29)⟩,⟨(R u45 Z2302 45),(R (R Z6794 u24 24) u88 88),(R u45 Z2302 45),(R u45 Z2302 45)⟩,Z2994⟩,⟨⟨Z985,(R (R Z4110 u12 12) u76 76),Z985,Z985⟩,⟨Z1765,(R (R Z5010 u12 12) u76 76),Z1765,Z1765⟩,⟨(R u113 Z2509 113),(R (R Z7083 u24 24) u88 88),(R u113 Z2509 113),(R u113 Z2509 113)⟩,(R (R Z3182 u61 61) u64 64)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p31281 ok31281)
