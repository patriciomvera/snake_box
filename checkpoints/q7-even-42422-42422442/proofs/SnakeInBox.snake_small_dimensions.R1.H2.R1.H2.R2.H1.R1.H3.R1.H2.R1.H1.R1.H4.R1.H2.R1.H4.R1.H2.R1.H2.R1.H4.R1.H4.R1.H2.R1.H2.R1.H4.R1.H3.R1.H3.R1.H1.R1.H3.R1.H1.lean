import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H4_R1_H3_R1_H3_R1_H1_R1_H3_R1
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
private def s32976 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3326211) (lf 972868784883367974) (lf 57349)) (node (lf 88255274378863047984037892) (lf 13690830915) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 97926681115943860034904130) (lf 1008901981559586862) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (node (lf 6510338135) (lf 1130534361642156102) (lf 6510338135) (lf 6510338135))) (node (node (lf 13355901063) (lf 3424567) (lf 9076861061328427384936) (lf 13355901063)) (node (lf 103915460010125) (lf 11543085072) (lf 103915460010125) (lf 103915460010125)) (node (lf 1044953874296258696) (lf 123158724870216) (lf 1044953874296258696) (lf 1044953874296258696)) (node (lf 15906676901) (lf 8559964864919107715080) (lf 15906676901) (lf 15906676901))) (node (node (lf 10671480967) (lf 3342697) (lf 10671480967) (lf 10671480967)) (node (lf 9002857884217955877012) (lf 8265060165114212745244) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 16309215443) (lf 1044920334828765192) (lf 16309215443) (lf 16309215443)) (node (lf 139104127590605) (lf 7969669056758351577100) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 5972877333) (lf 963857187447791646) (lf 5972877333) (lf 5972877333)) (node (lf 1466523) (lf 109958679560232) (lf 1466523) (lf 1466523)) (node (lf 48934106603593) (lf 1098963531296833558) (lf 48934106603593) (lf 48934106603593)) (node (lf 13798732086116386390102) (lf 9076536757075279380502) (lf 13798732086116386390102) (lf 13798732086116386390102)))) (node (node (node (lf 1597575) (lf 3440913) (lf 1062950674377605176) (lf 1597575)) (node (lf 88859811120682653817520134) (lf 15033172035) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 1630279) (lf 9298113875234985246772) (lf 1630279) (lf 1630279)) (node (lf 1843297) (lf 1130533263338471512) (lf 1843297) (lf 1843297))) (node (node (lf 109960357789828) (lf 3227975) (lf 109960357789828) (lf 109960357789828)) (node (lf 11745419407) (lf 13690830864) (lf 11745419407) (lf 11745419407)) (node (lf 59929625468997) (lf 139651667968076) (lf 59929625468997) (lf 59929625468997)) (node (lf 15638257863) (lf 8707610875103090622472) (lf 15638257863) (lf 15638257863))) (node (node (lf 12013707411) (lf 3277175) (lf 12013707411) (lf 12013707411)) (node (lf 101717107859607) (lf 139648446742556) (lf 101717107859607) (lf 101717107859607)) (node (lf 134704738771155) (lf 891789696731144204) (lf 134704738771155) (lf 134704738771155)) (node (lf 140203773485231) (lf 1062926485121794060) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 221203) (lf 139651063988264) (lf 221203) (lf 221203)) (node (lf 12953559213) (lf 1135030259721961512) (lf 12953559213) (lf 12953559213)) (node (lf 123159866671304) (lf 1107975678689460260) (lf 123159866671304) (lf 123159866671304)) (node (lf 1112522164304265398) (lf 891795194960723990) (lf 1112522164304265398) (lf 1112522164304265398)))) (node (node (node (lf 4630683653) (lf 3408159) (lf 1107993268392165444) (lf 4630683653)) (node (lf 31338833158153) (lf 17046986878) (lf 31338833158153) (lf 31338833158153)) (node (lf 40136939708425) (lf 117659958689846) (lf 40136939708425) (lf 40136939708425)) (node (lf 942115) (lf 1108015258960576620) (lf 942115) (lf 942115))) (node (node (lf 24740957921293) (lf 3211601) (lf 24740957921293) (lf 24740957921293)) (node (lf 12148170899) (lf 810733698323644444) (lf 12148170899) (lf 12148170899)) (node (lf 8707854107422429315212) (lf 1135030259722092640) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 13282128667113555558440) (lf 8707745983091911983112) (lf 13282128667113555558440) (lf 13282128667113555558440))) (node (node (lf 117108525670533) (lf 109955995164688) (lf 117108525670533) (lf 117108525670533)) (node (lf 31339772813353) (lf 963857189192777758) (lf 31339772813353) (lf 31339772813353)) (node (lf 1761367) (lf 1130531059349127182) (lf 1761367) (lf 1761367)) (node (lf 7584161873) (lf 1062927584633421838) (lf 7584161873) (lf 7584161873))) (node (node (lf 1302559) (lf 1008913531129298998) (lf 1302559) (lf 1302559)) (node (lf 8523341879) (lf 7896071249239915102252) (lf 8523341879) (lf 8523341879)) (node (lf 1827019) (lf 1130537658029604902) (lf 1827019) (lf 1827019)) (node (lf 139104664527037) (lf 6789149506826970382372) (lf 139104664527037) (lf 139104664527037)))) (node (node (node (lf 2617319431) (lf 3457321) (lf 9003056051943247773766) (lf 2617319431)) (node (lf 8633859947400709554314) (lf 10603446288) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 57730333745161) (lf 1008911877164236864) (lf 57730333745161) (lf 57730333745161)) (node (lf 1876069) (lf 8559928836122088685576) (lf 1876069) (lf 1876069))) (node (node (lf 918828891447050372) (lf 3490139) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 101716973740181) (lf 9371720694350722990108) (lf 101716973740181) (lf 101716973740181)) (node (lf 44535388905489) (lf 698140414741495816) (lf 44535388905489) (lf 44535388905489)) (node (lf 1941613) (lf 8707836055084459556872) (lf 1941613) (lf 1941613))) (node (node (lf 84023517546408279781031942) (lf 819740898585133084) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 1007677) (lf 1008901980485435432) (lf 1007677) (lf 1007677)) (node (lf 135804250415303) (lf 1130533258775068692) (lf 135804250415303) (lf 135804250415303)) (node (lf 139104664576213) (lf 8560117993903508357140) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 123158188507292) (lf 1144019869408149568) (lf 123158188507292) (lf 123158188507292)) (node (lf 12953575609) (lf 11543642156) (lf 12953575609) (lf 12953575609)) (node (lf 6241820701) (lf 138001863278660) (lf 6241820701) (lf 6241820701)) (node (lf 8523849841) (lf 972867685371740196) (lf 8523849841) (lf 8523849841))))) (node (node (node (node (lf 548871) (lf 3514795) (lf 8707908129171172032550) (lf 548871)) (node (lf 125906229502117) (lf 14227767363) (lf 125906229502117) (lf 125906229502117)) (node (lf 97926681115943859833552900) (lf 11677859886) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 6376054815) (lf 127553751547984) (lf 6376054815) (lf 6376054815))) (node (node (lf 1140924423) (lf 3350935) (lf 1140924423) (lf 1140924423)) (node (lf 25841409253391) (lf 11677319184) (lf 25841409253391) (lf 25841409253391)) (node (lf 1679563) (lf 138551887888456) (lf 1679563) (lf 1679563)) (node (lf 1892455) (lf 7231862342004387381256) (lf 1892455) (lf 1892455))) (node (node (lf 9346855575561) (lf 3285391) (lf 9346855575561) (lf 9346855575561)) (node (lf 31339772698647) (lf 9371864809538799108124) (lf 31339772698647) (lf 31339772698647)) (node (lf 1744981) (lf 1071941932593037320) (lf 1744981) (lf 1744981)) (node (lf 1135037413930598604) (lf 8560027917512914272268) (lf 1135037413930598604) (lf 1135037413930598604))) (node (node (lf 3825377289) (lf 10603749406) (lf 3825377289) (lf 3825377289)) (node (lf 2056347) (lf 954875276826345512) (lf 2056347) (lf 2056347)) (node (lf 6510288981) (lf 828752501791981604) (lf 6510288981) (lf 6510288981)) (node (lf 13798732086115580952630) (lf 9076545764274534137878) (lf 13798732086115580952630) (lf 13798732086115580952630)))) (node (node (node (lf 1335443) (lf 3358995) (lf 8707908139066776682552) (lf 1335443)) (node (lf 127005338427527) (lf 1144037463741677664) (lf 127005338427527) (lf 127005338427527)) (node (lf 14430052551) (lf 123157382692916) (lf 14430052551) (lf 14430052551)) (node (lf 15101321433) (lf 1130538760896692312) (lf 15101321433) (lf 15101321433))) (node (node (lf 9597722763) (lf 3375433) (lf 9597722763) (lf 9597722763)) (node (lf 131403384938639) (lf 14227767312) (lf 131403384938639) (lf 131403384938639)) (node (lf 100344827885064449117683724) (lf 9371909876321398472788) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 16040911015) (lf 7305739390291907379208) (lf 16040911015) (lf 16040911015))) (node (node (lf 7748434236364146507923) (lf 3187075) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 135801968418983) (lf 86868935114782) (lf 135801968418983) (lf 135801968418983)) (node (lf 134705007239381) (lf 972854493581082636) (lf 134705007239381) (lf 134705007239381)) (node (lf 16040911023) (lf 8707836057283482812428) (lf 16040911023) (lf 16040911023))) (node (node (lf 1269899) (lf 94565516730412) (lf 1269899) (lf 1269899)) (node (lf 12685058205) (lf 139646433361960) (lf 12685058205) (lf 12685058205)) (node (lf 778323) (lf 1130511269750145062) (lf 778323) (lf 778323)) (node (lf 1040507) (lf 972859988790345750) (lf 1040507) (lf 1040507)))) (node (node (node (lf 11074084997) (lf 3522847) (lf 9076770969544670511172) (lf 11074084997)) (node (lf 10920724715757726105608) (lf 1144052856904466556) (lf 10920724715757726105608) (lf 10920724715757726105608)) (node (lf 57730333745223) (lf 9371954895824997842998) (lf 57730333745223) (lf 57730333745223)) (node (lf 1990885) (lf 1130538762373087342) (lf 1990885) (lf 1990885))) (node (node (lf 42334217805837) (lf 3424597) (lf 42334217805837) (lf 42334217805837)) (node (lf 16308920467) (lf 954848888546983964) (lf 16308920467) (lf 16308920467)) (node (lf 16040681615) (lf 9372081019704308629600) (lf 16040681615) (lf 16040681615)) (node (lf 15638249700) (lf 7969885227341442498568) (lf 15638249700) (lf 15638249700))) (node (node (lf 954862087519248530) (lf 123151745310736) (lf 954862087519248530) (lf 954862087519248530)) (node (lf 4362543157) (lf 123155906297886) (lf 4362543157) (lf 4362543157)) (node (lf 48934106488855) (lf 1130485979774369812) (lf 48934106488855) (lf 48934106488855)) (node (lf 16577896691) (lf 6789077440436839301140) (lf 16577896691) (lf 16577896691))) (node (node (lf 10551960982613777399822) (lf 918839882200670272) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 12953575607) (lf 109962706092076) (lf 12953575607) (lf 12953575607)) (node (lf 2056403) (lf 1130512370469748792) (lf 2056403) (lf 2056403)) (node (lf 1139548160517701820) (lf 8560036937906308562980) (lf 1139548160517701820) (lf 1139548160517701820)))) (node (node (node (lf 4764852231) (lf 3457325) (lf 1098997064119550032) (lf 4764852231)) (node (lf 11068532857727317475340) (lf 105557411561488) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 110514274869385) (lf 12885819456) (lf 110514274869385) (lf 110514274869385)) (node (lf 7047258149) (lf 6789068426640514777096) (lf 7047258149) (lf 7047258149))) (node (node (lf 1171471) (lf 3408225) (lf 1171471) (lf 1171471)) (node (lf 103916265447589) (lf 8264952078723155656732) (lf 103916265447589) (lf 103916265447589)) (node (lf 62128917192777) (lf 828747552714588168) (lf 62128917192777) (lf 62128917192777)) (node (lf 68726792478765) (lf 8781695088973470040072) (lf 68726792478765) (lf 68726792478765))) (node (node (lf 100615985488007) (lf 954848888547205148) (lf 100615985488007) (lf 100615985488007)) (node (lf 417835) (lf 1008905279020367912) (lf 417835) (lf 417835)) (node (lf 118211661586583) (lf 1130537656821645332) (lf 118211661586583) (lf 118211661586583)) (node (lf 139104664330421) (lf 8560181044298291658772) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 303139) (lf 918844280247222339) (lf 303139) (lf 303139)) (node (lf 1581245) (lf 139649520484396) (lf 1581245) (lf 1581245)) (node (lf 15101305045) (lf 1062957274601717828) (lf 15101305045) (lf 15101305045)) (node (lf 8523751489) (lf 1098968476817162276) (lf 8523751489) (lf 8523751489))))) (node (node (node (node (lf 1106053) (lf 3293449) (lf 8560172056890246201400) (lf 1106053)) (node (lf 1026915284114751620) (lf 14362001475) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 125908377247941) (lf 100067638165556) (lf 125908377247941) (lf 125908377247941)) (node (lf 17114603743) (lf 138004682096720) (lf 17114603743) (lf 17114603743))) (node (node (lf 2751602697) (lf 3178821) (lf 2751602697) (lf 2751602697)) (node (lf 11142328850567594852390) (lf 12214255632) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 1663115) (lf 9298113888429124780108) (lf 1663115) (lf 1663115)) (node (lf 7047274535) (lf 8707601867903835865096) (lf 7047274535) (lf 7047274535))) (node (node (lf 1224988445433233416) (lf 3178869) (lf 1224988445433233416) (lf 1224988445433233416)) (node (lf 93694038668630720082395158) (lf 117658213859356) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 64327135043605) (lf 1107970729612066824) (lf 64327135043605) (lf 64327135043605)) (node (lf 9298226494919463764140) (lf 8560117989505461846028) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 1261038683465875464) (lf 94560953106467) (lf 1261038683465875464) (lf 1261038683465875464)) (node (lf 4362575917) (lf 1144026463994478632) (lf 4362575917) (lf 4362575917)) (node (lf 123709622509781) (lf 1130512369127571492) (lf 123709622509781) (lf 123709622509781)) (node (lf 135805995245751) (lf 8560117995003019984918) (lf 135805995245751) (lf 135805995245751)))) (node (node (node (lf 872488965) (lf 3424537) (lf 8560181070686570725444) (lf 872488965)) (node (lf 1035927981061849222) (lf 138546787516483) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 15503909063) (lf 138550545711156) (lf 15503909063) (lf 15503909063)) (node (lf 942181) (lf 1130537662458789992) (lf 942181) (lf 942181))) (node (node (lf 13624270987) (lf 3539273) (lf 13624270987) (lf 13624270987)) (node (lf 12886327468) (lf 917520) (lf 12886327468) (lf 12886327468)) (node (lf 112713566560397) (lf 139652204838996) (lf 112713566560397) (lf 112713566560397)) (node (lf 1908841) (lf 8707691939896383438856) (lf 1908841) (lf 1908841))) (node (node (lf 3557007381) (lf 3506557) (lf 3557007381) (lf 3557007381)) (node (lf 7010591510958326464662) (lf 7895990176750040891422) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 134704738771093) (lf 1071941932861472780) (lf 134704738771093) (lf 134704738771093)) (node (lf 7584211053) (lf 6789077437138304417806) (lf 7584211053) (lf 7584211053))) (node (node (lf 10478164998020038606868) (lf 95665028358190) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 16980091037) (lf 95669054717996) (lf 16980091037) (lf 16980091037)) (node (lf 1007699) (lf 972868789379727398) (lf 1007699) (lf 1007699)) (node (lf 2089211) (lf 8560262110191096102934) (lf 2089211) (lf 2089211)))) (node (node (node (lf 13221601413) (lf 3326245) (lf 972886377069412422) (lf 13221601413)) (node (lf 3154485291) (lf 900805692213133328) (lf 3154485291) (lf 3154485291)) (node (lf 57729796874309) (lf 109964048269376) (lf 57729796874309) (lf 57729796874309)) (node (lf 1990887) (lf 630578719991365640) (lf 1990887) (lf 1990887))) (node (node (lf 95118293049483) (lf 3408215) (lf 95118293049483) (lf 95118293049483)) (node (lf 64325255864357) (lf 10469310492) (lf 64325255864357) (lf 64325255864357)) (node (lf 130856783528134) (lf 139654889193596) (lf 130856783528134) (lf 130856783528134)) (node (lf 15638233288) (lf 9076689871766028861448) (lf 15638233288) (lf 15638233288))) (node (node (lf 1237015) (lf 548880) (lf 1237015) (lf 1237015)) (node (lf 105565532897460) (lf 139648580960286) (lf 105565532897460) (lf 105565532897460)) (node (lf 103366625961301253300994070) (lf 828747553519894548) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 16577880243) (lf 9076473705580984451092) (lf 16577880243) (lf 16577880243))) (node (node (lf 105014031999119) (lf 105564055928896) (lf 105014031999119) (lf 105014031999119)) (node (lf 12819292335) (lf 9298077842039919706156) (lf 12819292335) (lf 12819292335)) (node (lf 9224371956932425629850) (lf 1044936279022436408) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 69826975227999) (lf 7305739405685070168100) (lf 69826975227999) (lf 69826975227999)))) (node (node (node (lf 9597689991) (lf 3408175) (lf 1108013059601662032) (lf 9597689991)) (node (lf 11611234445) (lf 7516520464) (lf 11611234445) (lf 11611234445)) (node (lf 128107668906181) (lf 7822338331533634011208) (lf 128107668906181) (lf 128107668906181)) (node (lf 7852564517) (lf 8559955857719852957704) (lf 7852564517) (lf 7852564517))) (node (node (lf 9961376916589078724614) (lf 3162467) (lf 9961376916589078724614) (lf 9961376916589078724614)) (node (lf 134702591025317) (lf 819740901605031964) (lf 134702591025317) (lf 134702591025317)) (node (lf 12396716473473078755400) (lf 891787497707888648) (lf 12396716473473078755400) (lf 12396716473473078755400)) (node (lf 62129722466349) (lf 9003074032256896827400) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 819742003734659206) (lf 85769423708188) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 1548459) (lf 1008906378532012072) (lf 1548459) (lf 1548459)) (node (lf 9076798002144061571270) (lf 85222218137622) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 1135041812513849524) (lf 1062930883168305172) (lf 1135041812513849524) (lf 1135041812513849524))) (node (node (lf 1351843) (lf 13422362691) (lf 1351843) (lf 1351843)) (node (lf 614467) (lf 7896071250339426730030) (lf 614467) (lf 614467)) (node (lf 14832804045) (lf 1130537660042870852) (lf 14832804045) (lf 14832804045)) (node (lf 8389402689) (lf 9076861023945032040484) (lf 8389402689) (lf 8389402689))))) (node (node (node (node (lf 1597573) (lf 3162383) (lf 8560181064089500958776) (lf 1597573)) (node (lf 30239724216359) (lf 123156241973344) (lf 30239724216359) (lf 30239724216359)) (node (lf 7822338331541218279556) (lf 112162266251316) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 14967038111) (lf 1044953871208480856) (lf 14967038111) (lf 14967038111))) (node (node (lf 79791760605864921497911300) (lf 3293509) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 11745452199) (lf 963880277192015888) (lf 11745452199) (lf 11745452199)) (node (lf 42336231399437) (lf 123158993305676) (lf 42336231399437) (lf 42336231399437)) (node (lf 7986798631) (lf 7231871349203642138632) (lf 7986798631) (lf 7986798631))) (node (node (lf 1225023080250834952) (lf 3309941) (lf 1225023080250834952) (lf 1225023080250834952)) (node (lf 135802102669491) (lf 9371954881531346681884) (lf 135802102669491) (lf 135802102669491)) (node (lf 102762974708232082422267924) (lf 698140415009931276) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 69826572574767) (lf 7969876222341210996748) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 1261056277933621256) (lf 112163272884264) (lf 1261056277933621256) (lf 1261056277933621256)) (node (lf 8389107765) (lf 1008923970718318632) (lf 8389107765) (lf 8389107765)) (node (lf 1008925627905638600) (lf 1044925283906158628) (lf 1008925627905638600) (lf 1008925627905638600)) (node (lf 135805189939383) (lf 7969876227838769135638) (lf 135805189939383) (lf 135805189939383)))) (node (node (node (lf 1409392645) (lf 3473693) (lf 972885277557784644) (lf 1409392645)) (node (lf 57727112241189) (lf 139651063988336) (lf 57727112241189) (lf 57727112241189)) (node (lf 1646665) (lf 112162400469046) (lf 1646665) (lf 1646665)) (node (lf 843843) (lf 1099008061853302892) (lf 843843) (lf 843843))) (node (node (lf 42332338626571) (lf 3440973) (lf 42332338626571) (lf 42332338626571)) (node (lf 1573038) (lf 17046683664) (lf 1573038) (lf 1573038)) (node (lf 1062970472097464516) (lf 1144031961552912470) (lf 1062970472097464516) (lf 1062970472097464516)) (node (lf 62129453998121) (lf 7305793433487435923464) (lf 62129453998121) (lf 62129453998121))) (node (node (lf 46732801187861) (lf 85766403489808) (lf 46732801187861) (lf 46732801187861)) (node (lf 9076653869361651826838) (lf 105563719991326) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 9003002018649834406084) (lf 1130511268139532302) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 7584211025) (lf 6789149494732342476814) (lf 7584211025) (lf 7584211025))) (node (node (lf 12684861581) (lf 98966986162228) (lf 12684861581) (lf 12684861581)) (node (lf 4362592287) (lf 98967589650476) (lf 4362592287) (lf 4362592287)) (node (lf 1810635) (lf 1062940781927301158) (lf 1810635) (lf 1810635)) (node (lf 8389501021) (lf 9076843001849941131286) (lf 8389501021) (lf 8389501021)))) (node (node (node (lf 7231862348606289805445) (lf 3260711) (lf 8560262136579375169606) (lf 7231862348606289805445)) (node (lf 11611234443) (lf 1134992876326060048) (lf 11611234443) (lf 11611234443)) (node (lf 57729259970569) (lf 116561118134336) (lf 57729259970569) (lf 57729259970569)) (node (lf 1925315) (lf 5534662808028219293704) (lf 1925315) (lf 1925315))) (node (node (lf 112711552835717) (lf 3277145) (lf 112711552835717) (lf 112711552835717)) (node (lf 93091568025198314593337380) (lf 7527046286976412385308) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 130856783495310) (lf 1130480481410842632) (lf 130856783495310) (lf 130856783495310)) (node (lf 15906726059) (lf 1071931485487497224) (lf 15906726059) (lf 15906726059))) (node (node (lf 5838725143) (lf 711654507528044572) (lf 5838725143) (lf 5838725143)) (node (lf 12886417588) (lf 963864884028997672) (lf 12886417588) (lf 12886417588)) (node (lf 135804250415315) (lf 972862741596012564) (lf 135804250415315) (lf 135804250415315)) (node (lf 68727329415253) (lf 7969741118750436147220) (lf 68727329415253) (lf 68727329415253))) (node (node (lf 15101075615) (lf 12885450816) (lf 15101075615) (lf 15101075615)) (node (lf 17114325167) (lf 1008900882047959084) (lf 17114325167) (lf 17114325167)) (node (lf 8389402717) (lf 1071957876786708536) (lf 8389402717) (lf 8389402717)) (node (lf 1148555360443678910) (lf 8707691955289546227748) (lf 1148555360443678910) (lf 1148555360443678910)))) (node (node (node (lf 10134610055) (lf 3375413) (lf 8707908156658962727000) (lf 10134610055)) (node (lf 15906218149) (lf 783720896249823248) (lf 15906218149) (lf 15906218149)) (node (lf 1044953874296258756) (lf 116561655005256) (lf 1044953874296258756) (lf 1044953874296258756)) (node (lf 15638241477) (lf 7231799291609604079624) (lf 15638241477) (lf 15638241477))) (node (node (lf 96217938911371) (lf 3211625) (lf 96217938911371) (lf 96217938911371)) (node (lf 6936804533563976614036) (lf 9371810766343270563868) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 5839167571) (lf 137997836746760) (lf 5839167571) (lf 5839167571)) (node (lf 110016382146554406048989228) (lf 5534689831825006821388) (lf 110016382146554406048989228) (lf 110016382146554406048989228))) (node (node (lf 963870386419851398) (lf 810734798842003486) (lf 963870386419851398) (lf 963870386419851398)) (node (lf 1564843) (lf 12885426216) (lf 1564843) (lf 1564843)) (node (lf 9076798002144061472918) (lf 1130531059885998102) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 69826975260759) (lf 9076861015148939018260) (lf 69826975260759) (lf 69826975260759))) (node (node (lf 1351717) (lf 954875276826345539) (lf 1351717) (lf 1351717)) (node (lf 1663171) (lf 112161863598126) (lf 1663171) (lf 1663171)) (node (lf 14832738461) (lf 1130522267014070342) (lf 14832738461) (lf 14832738461)) (node (lf 3219847) (lf 8560118003799113007142) (lf 3219847) (lf 3219847)))))) (node (node (node (node (node (lf 90117) (lf 3350935) (lf 1044926379995037734) (lf 90117)) (node (lf 88255274414891845003001860) (lf 13691805772) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 97926090784102505085681668) (lf 123156980039726) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 8523620447) (lf 1130537660177088582) (lf 8523620447) (lf 8523620447))) (node (node (lf 13356032135) (lf 3359035) (lf 9076870070726705397868) (lf 13356032135)) (node (lf 130303739076749) (lf 1135001672419213328) (lf 130303739076749) (lf 130303739076749)) (node (lf 1044953874296242312) (lf 9298167929425630068808) (lf 1044953874296242312) (lf 1044953874296242312)) (node (lf 16443547845) (lf 9076473698983914684424) (lf 16443547845) (lf 16443547845))) (node (node (lf 11745222791) (lf 3195245) (lf 11745222791) (lf 11745222791)) (node (lf 9002857885867424645268) (lf 918820093407363100) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 14430134419) (lf 1130531058946473992) (lf 14430134419) (lf 14430134419)) (node (lf 139104127590573) (lf 9076473701182937939980) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 3825393673) (lf 1008893184392585246) (lf 3825393673) (lf 3825393673)) (node (lf 2056371) (lf 13422362664) (lf 2056371) (lf 2056371)) (node (lf 5973401685) (lf 1107970730551590934) (lf 5973401685) (lf 5973401685)) (node (lf 13798732086116386390070) (lf 6789149499130388987926) (lf 13798732086116386390070) (lf 13798732086116386390070)))) (node (node (node (lf 1204363) (lf 3457297) (lf 1098979471933440056) (lf 1204363)) (node (lf 88859811120685952352403462) (lf 15033983072) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 12027736542807803314182) (lf 9371900851529957670964) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 6510321745) (lf 1071975468972752984) (lf 6510321745) (lf 6510321745))) (node (node (lf 13422895238) (lf 3260743) (lf 13422895238) (lf 13422895238)) (node (lf 16040452263) (lf 1135019264605519888) (lf 16040452263) (lf 16040452263)) (node (lf 59928551661581) (lf 9372081008709192351820) (lf 59928551661581) (lf 59928551661581)) (node (lf 15638257831) (lf 8781397851398063046664) (lf 15638257831) (lf 15638257831))) (node (node (lf 14161191059) (lf 3309943) (lf 14161191059) (lf 14161191059)) (node (lf 135802102669479) (lf 774706000279437342) (lf 135802102669479) (lf 135802102669479)) (node (lf 119311307530389) (lf 85221547048972) (lf 119311307530389) (lf 119311307530389)) (node (lf 16040943791) (lf 1098955282677628940) (lf 16040943791) (lf 16040943791))) (node (node (lf 1286299) (lf 900814488306475052) (lf 1286299) (lf 1286299)) (node (lf 12953559197) (lf 1144037459110920232) (lf 12953559197) (lf 12953559197)) (node (lf 778333) (lf 828753594659684379) (lf 778333) (lf 778333)) (node (lf 1144050110474928310) (lf 7969885235038023893014) (lf 1144050110474928310) (lf 1144050110474928310)))) (node (node (node (lf 4630814725) (lf 3440927) (lf 8560262135479863541828) (lf 4630814725)) (node (lf 57728185999397) (lf 17046683715) (lf 57728185999397) (lf 57728185999397)) (node (lf 48933703852103) (lf 1008906379606097974) (lf 48933703852103) (lf 48933703852103)) (node (lf 106994141370981130044981282) (lf 1130538762238869612) (lf 106994141370981130044981282) (lf 106994141370981130044981282))) (node (node (lf 42333143965709) (lf 3244369) (lf 42333143965709) (lf 42333143965709)) (node (lf 16308936883) (lf 819740897712603164) (lf 16308936883) (lf 16308936883)) (node (lf 1062970472097415308) (lf 1144037459111051360) (lf 1062970472097415308) (lf 1062970472097415308)) (node (lf 13282160193960348811304) (lf 9002893888271801679880) (lf 13282160193960348811304) (lf 13282160193960348811304))) (node (node (lf 117110136348821) (lf 112155286855696) (lf 117110136348821) (lf 117110136348821)) (node (lf 3825655861) (lf 117658348077086) (lf 3825655861) (lf 3825655861)) (node (lf 48934106587159) (lf 1062934733740933134) (lf 48934106587159) (lf 48934106587159)) (node (lf 13577312605488510992464) (lf 1107963581578215438) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 10551816850382935736334) (lf 12215148598) (lf 10551816850382935736334) (lf 10551816850382935736334)) (node (lf 4228243487) (lf 864785693971841068) (lf 4228243487) (lf 4228243487)) (node (lf 2056415) (lf 1107976778201088038) (lf 2056415) (lf 2056415)) (node (lf 1139548161054703836) (lf 7231871364596804927524) (lf 1139548161054703836) (lf 1139548161054703836)))) (node (node (node (lf 4764803079) (lf 3375405) (lf 9076861042636729712710) (lf 4764803079)) (node (lf 1417261) (lf 1134993975837704208) (lf 1417261) (lf 1417261)) (node (lf 99135164195684672269221896) (lf 123158187999296) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 7315726437) (lf 8707502788712033533960) (lf 7315726437) (lf 7315726437))) (node (node (lf 918828892453707914) (lf 3539291) (lf 918828892453707914) (lf 918828892453707914)) (node (lf 99517816152213) (lf 8264925057125391384604) (lf 99517816152213) (lf 99517816152213)) (node (lf 62128917192781) (lf 738675560167014408) (lf 62128917192781) (lf 62128917192781)) (node (lf 68727060930667) (lf 8781623031379431981064) (lf 68727060930667) (lf 68727060930667))) (node (node (lf 100615985488019) (lf 864776894858919964) (lf 100615985488019) (lf 100615985488019)) (node (lf 516147) (lf 11677319208) (lf 516147) (lf 516147)) (node (lf 119311441649815) (lf 1071941933398343700) (lf 119311441649815) (lf 119311441649815)) (node (lf 139104664576181) (lf 882786896194338836) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 123158188507292) (lf 1144019866924638272) (lf 123158188507292) (lf 123158188507292)) (node (lf 1581247) (lf 1135001672419770412) (lf 1581247) (lf 1581247)) (node (lf 8389369933) (lf 972885277557686299) (lf 8389369933) (lf 8389369933)) (node (lf 8523849825) (lf 1044925280483409956) (lf 8523849825) (lf 8523849825))))) (node (node (node (node (lf 155659) (lf 3178761) (lf 9076861025044543668262) (lf 155659)) (node (lf 125905692565637) (lf 1135023662652096579) (lf 125905692565637) (lf 125905692565637)) (node (lf 117111747322053) (lf 138550143057966) (lf 117111747322053) (lf 117111747322053)) (node (lf 8523603999) (lf 138004279394384) (lf 8523603999) (lf 8523603999))) (node (node (lf 2751537159) (lf 3375425) (lf 2751537159) (lf 2751537159)) (node (lf 34637770711055) (lf 954862082686615568) (lf 34637770711055) (lf 34637770711055)) (node (lf 15772262603) (lf 139651399532616) (lf 15772262603) (lf 15772262603)) (node (lf 7449944167) (lf 738665111048454152) (lf 7449944167) (lf 7449944167))) (node (node (lf 44531361898509) (lf 3309935) (lf 44531361898509) (lf 44531361898509)) (node (lf 65424767508519) (lf 8265096193911231774748) (lf 65424767508519) (lf 65424767508519)) (node (lf 64327403610181) (lf 1130534357481406472) (lf 64327403610181) (lf 64327403610181)) (node (lf 1135037413930598572) (lf 8560036924712169029644) (lf 1135037413930598572) (lf 1135037413930598572))) (node (node (lf 5972860937) (lf 1134993975838007326) (lf 5972860937) (lf 5972860937)) (node (lf 9224227824150015983770) (lf 112157702848552) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 5973385289) (lf 1130504672546062372) (lf 5973385289) (lf 5973385289)) (node (lf 113039213249465437307715638) (lf 7305739397988488773654) (lf 113039213249465437307715638) (lf 113039213249465437307715638)))) (node (node (node (lf 1597587) (lf 3277079) (lf 9076861034940148318264) (lf 1597587)) (node (lf 819750800901554310) (lf 1335408) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 15503794375) (lf 9298167918430513791028) (lf 15503794375) (lf 15503794375)) (node (lf 15101305049) (lf 1062977065811017832) (lf 15101305049) (lf 15101305049))) (node (node (lf 11476770955) (lf 3408201) (lf 11476770955) (lf 11476770955)) (node (lf 131404458745999) (lf 1144030862041055248) (lf 131404458745999) (lf 131404458745999)) (node (lf 100344827939109294114947084) (lf 123159530176596) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 16577781959) (lf 828737103596027912) (lf 16577781959) (lf 16577781959))) (node (node (lf 1220629) (lf 3219847) (lf 1220629) (lf 1220629)) (node (lf 135801968418967) (lf 10603528222) (lf 135801968418967) (lf 135801968418967)) (node (lf 121510599237781) (lf 1130531059214909452) (lf 121510599237781) (lf 121510599237781)) (node (lf 17114718383) (lf 8707908114877520871436) (lf 17114718383) (lf 17114718383))) (node (node (lf 1286173) (lf 11543273516) (lf 1286173) (lf 1286173)) (node (lf 16980091061) (lf 16912449576) (lf 16980091061) (lf 16980091061)) (node (lf 778315) (lf 891803996086911014) (lf 778315) (lf 778315)) (node (lf 1007731) (lf 1044917583902015510) (lf 1007731) (lf 1007731)))) (node (node (node (lf 13221568645) (lf 3178789) (lf 8707908145663846449220) (lf 13221568645)) (node (lf 10920940896786378440712) (lf 783712100156669968) (lf 10920940896786378440712) (lf 10920940896786378440712)) (node (lf 48933166964745) (lf 12214730806) (lf 48933166964745) (lf 48933166964745)) (node (lf 1876163) (lf 1108019659154571380) (lf 1876163) (lf 1876163))) (node (node (lf 80999653353768227677749252) (lf 3473749) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 8929043885775664726162) (lf 963856087935942684) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 16040845511) (lf 16912449648) (lf 16040845511) (lf 16040845511)) (node (lf 128108541542600) (lf 8560181037701221892104) (lf 128108541542600) (lf 128108541542600))) (node (node (lf 954862087049461892) (lf 7516741648) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 3825639465) (lf 9371954882630858309662) (lf 3825639465) (lf 3825639465)) (node (lf 65426915254295) (lf 738675560972320788) (lf 65426915254295) (lf 65426915254295)) (node (lf 16443662547) (lf 7231799298206673846292) (lf 16443662547) (lf 16443662547))) (node (node (lf 10671546511) (lf 954868679756505152) (lf 10671546511) (lf 10671546511)) (node (lf 12953575599) (lf 7822338316140471222316) (lf 12953575599) (lf 12953575599)) (node (lf 1728667) (lf 138001057972280) (lf 1728667) (lf 1728667)) (node (lf 9335178535360133824700) (lf 8707610890496253411364) (lf 9335178535360133824700) (lf 9335178535360133824700)))) (node (node (node (lf 2617434119) (lf 3506477) (lf 1108004263508508752) (lf 2617434119)) (node (lf 11068532865973856059404) (lf 109955994943504) (lf 11068532865973856059404) (lf 11068532865973856059404)) (node (lf 128107668906183) (lf 1135012667536048192) (lf 128107668906183) (lf 128107668906183)) (node (lf 7852630117) (lf 7305577260705321746440) (lf 7852630117) (lf 7852630117))) (node (node (lf 25839664226315) (lf 3440993) (lf 25839664226315) (lf 25839664226315)) (node (lf 103916265447573) (lf 98966515908636) (lf 103916265447573) (lf 103916265447573)) (node (lf 53331750363153) (lf 1130504670667014152) (lf 53331750363153) (lf 53331750363153)) (node (lf 59930564993069) (lf 9003056017858387312648) (lf 59930564993069) (lf 59930564993069))) (node (node (lf 118208171532423) (lf 963856087936163868) (lf 118208171532423) (lf 118208171532423)) (node (lf 94905178124558540946620442) (lf 12080021544) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 135804116164759) (lf 828747553654112278) (lf 135804116164759) (lf 135804116164759)) (node (lf 134705544077493) (lf 9076689878363098628116) (lf 134705544077493) (lf 134705544077493))) (node (node (lf 319523) (lf 954873077803057219) (lf 319523) (lf 319523)) (node (lf 1581241) (lf 9372080991117006307372) (lf 1581241) (lf 1581241)) (node (lf 15101305037) (lf 1130533261996294212) (lf 15101305037) (lf 15101305037)) (node (lf 8523620417) (lf 1107975676206120996) (lf 8523620417) (lf 8523620417))))) (node (node (node (node (lf 1138821) (lf 3326217) (lf 8707746009480191049784) (lf 1138821)) (node (lf 1026919682161262724) (lf 1135024762163740739) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 117111747289221) (lf 105565196386356) (lf 117111747289221) (lf 117111747289221)) (node (lf 15101321375) (lf 138005084799056) (lf 15101321375) (lf 15101321375))) (node (node (lf 4899086345) (lf 3195205) (lf 4899086345) (lf 4899086345)) (node (lf 11142328842320922066958) (lf 105560632983568) (lf 11142328842320922066958) (lf 11142328842320922066958)) (node (lf 1679437) (lf 8265105227498765598796) (lf 1679437) (lf 1679437)) (node (lf 7449927751) (lf 8781388844198808289288) (lf 7449927751) (lf 7449927751))) (node (node (lf 10035389073414974177288) (lf 3195253) (lf 10035389073414974177288) (lf 10035389073414974177288)) (node (lf 93696104730989123407855638) (lf 1008892085954936860) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 102762974726248130400632900) (lf 1130538755527983112) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 1135037413527748780) (lf 8707691942095406694412) (lf 1135037413527748780) (lf 1135037413527748780))) (node (node (lf 1261056275651919880) (lf 109962102112296) (lf 1261056275651919880) (lf 1261056275651919880)) (node (lf 4362575901) (lf 116555749425192) (lf 4362575901) (lf 4362575901)) (node (lf 119311441764553) (lf 90170356006948) (lf 119311441764553) (lf 119311441764553)) (node (lf 140204310323415) (lf 9076626829067826954262) (lf 140204310323415) (lf 140204310323415)))) (node (node (node (lf 1409359877) (lf 3375389) (lf 8707755023276515573828) (lf 1409359877)) (node (lf 8486322024707295297670) (lf 138551552344176) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 14430036103) (lf 139650057355316) (lf 14430036103) (lf 14430036103)) (node (lf 827459) (lf 1130538761970434152) (lf 827459) (lf 827459))) (node (node (lf 7453250302387237781643) (lf 3162443) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 12886327468) (lf 138546787516432) (lf 12886327468) (lf 12886327468)) (node (lf 130306960629957) (lf 1008923971792142422) (lf 130306960629957) (lf 130306960629957)) (node (lf 62129454243881) (lf 8781478916191355863048) (lf 62129454243881) (lf 62129454243881))) (node (node (lf 5704491029) (lf 3539325) (lf 5704491029) (lf 5704491029)) (node (lf 9076653869361651925158) (lf 98966650126366) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 121510330671253) (lf 1130537656284774412) (lf 121510330671253) (lf 121510330671253)) (node (lf 62129856946257) (lf 7969669057857863204878) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 10478164998020038606860) (lf 11678277678) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 1564735) (lf 7084360466799689891884) (lf 1564735) (lf 1564735)) (node (lf 104576584825608356753915930) (lf 1130522264866586662) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 2056435) (lf 9076770944255903072278) (lf 2056435) (lf 2056435)))) (node (node (node (lf 11074183301) (lf 3162407) (lf 1044943972181082182) (lf 11074183301)) (node (lf 3020251147) (lf 954848888546885648) (lf 3020251147) (lf 3020251147)) (node (lf 44535120437257) (lf 918839884616663104) (lf 44535120437257) (lf 44535120437257)) (node (lf 1892547) (lf 8559919828922833928200) (lf 1892547) (lf 1892547))) (node (node (lf 112710479093899) (lf 3424599) (lf 112710479093899) (lf 112710479093899)) (node (lf 64325255864341) (lf 1144000075715117084) (lf 64325255864341) (lf 64325255864341)) (node (lf 122059348295822) (lf 16844980251) (lf 122059348295822) (lf 122059348295822)) (node (lf 7449976939) (lf 972852292208951304) (lf 7449976939) (lf 7449976939))) (node (node (lf 2080563219) (lf 1597456) (lf 2080563219) (lf 2080563219)) (node (lf 105565532897460) (lf 819749693805658152) (lf 105565532897460) (lf 105565532897460)) (node (lf 103367511432038939215151126) (lf 1130504671472320532) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 16309182643) (lf 6789140490831622602772) (lf 16309182643) (lf 16309182643))) (node (node (lf 8191210140077751713934) (lf 105560633008192) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 12819292319) (lf 9371864818334892130348) (lf 12819292319) (lf 12819292319)) (node (lf 1810525) (lf 1130531062167699512) (lf 1810525) (lf 1810525)) (node (lf 69826975227967) (lf 828752496758816804) (lf 69826975227967) (lf 69826975227967)))) (node (node (node (lf 10134560903) (lf 3440943) (lf 1071986461069115472) (lf 10134560903)) (node (lf 15906218155) (lf 327696) (lf 15906218155) (lf 15906218155)) (node (lf 119310502109321) (lf 918844282663174216) (lf 119310502109321) (lf 119310502109321)) (node (lf 6778560549) (lf 8707529810309797806088) (lf 6778560549) (lf 6778560549))) (node (node (lf 9961448974183116652550) (lf 3195235) (lf 9961448974183116652550) (lf 9961448974183116652550)) (node (lf 134702591025301) (lf 100066027552796) (lf 134702591025301) (lf 134702591025301)) (node (lf 12396716465226405969936) (lf 891797947497889800) (lf 12396716465226405969936) (lf 12396716465226405969936)) (node (lf 68726792233005) (lf 9076861008551869251592) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 963857191810515078) (lf 10469531676) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 1548443) (lf 100063074762792) (lf 1548443) (lf 1548443)) (node (lf 8191327264458147414166) (lf 137998776270870) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 1103514964915290292) (lf 8560262109091584475156) (lf 1103514964915290292) (lf 1103514964915290292))) (node (node (lf 1368227) (lf 13423370312) (lf 1368227) (lf 1368227)) (node (lf 680003) (lf 105564793733166) (lf 680003) (lf 680003)) (node (lf 16980353237) (lf 1130538759554515012) (lf 16980353237) (lf 16980353237)) (node (lf 7584096321) (lf 7231952430489609371686) (lf 7584096321) (lf 7584096321))))) (node (node (node (node (lf 1138823) (lf 3244303) (lf 9076689898154307928120) (lf 1138823)) (node (lf 56628540203047) (lf 123152819290179) (lf 56628540203047) (lf 56628540203047)) (node (lf 8412634141899923931268) (lf 8265096207105371308084) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 2089183) (lf 1130531064315183192) (lf 2089183) (lf 2089183))) (node (node (lf 9195012228) (lf 3342661) (lf 9195012228) (lf 9195012228)) (node (lf 11745452175) (lf 109958679560208) (lf 11745452175) (lf 11745452175)) (node (lf 59928820162629) (lf 13691125836) (lf 59928820162629) (lf 59928820162629)) (node (lf 6912794663) (lf 747672310303211528) (lf 6912794663) (lf 6912794663))) (node (node (lf 1543675923) (lf 3162487) (lf 1543675923) (lf 1543675923)) (node (lf 105015777091751) (lf 10469900316) (lf 105015777091751) (lf 105015777091751)) (node (lf 102762974726246480931749908) (lf 882782497342185484) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 13503521126143666995246) (lf 8560172032700990390284) (lf 13503521126143666995246) (lf 13503521126143666995246))) (node (node (lf 1269787) (lf 123158389325864) (lf 1269787) (lf 1269787)) (node (lf 4094009373) (lf 14362001448) (lf 4094009373) (lf 4094009373)) (node (lf 123159866687700) (lf 1062939682415673380) (lf 123159866687700) (lf 123159866687700)) (node (lf 1144050111280365782) (lf 8560172038198548529174) (lf 1144050111280365782) (lf 1144050111280365782)))) (node (node (node (lf 2483134469) (lf 3490077) (lf 1044942872669454404) (lf 2483134469)) (node (lf 31338833174537) (lf 16912769148) (lf 31338833174537) (lf 31338833174537)) (node (lf 44535120453701) (lf 954863184077553718) (lf 44535120453701) (lf 44535120453701)) (node (lf 942187) (lf 1130537662727225452) (lf 942187) (lf 942187))) (node (node (lf 42333143932939) (lf 3457357) (lf 42333143932939) (lf 42333143932939)) (node (lf 1573036) (lf 1144052852273938448) (lf 1573036) (lf 1573036)) (node (lf 990904631520952460) (lf 138552827412566) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 13282160193960349040712) (lf 882780299124572168) (lf 13282160193960349040712) (lf 13282160193960349040712))) (node (node (lf 99516339626131) (lf 86865915133968) (lf 99516339626131) (lf 99516339626131)) (node (lf 9076653868811560468630) (lf 109961766567966) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 8117540287063797563540) (lf 85221681266702) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 7584194665) (lf 828740402130911246) (lf 7584194665) (lf 7584194665))) (node (node (lf 14832607389) (lf 12080144436) (lf 14832607389) (lf 14832607389)) (node (lf 8523358271) (lf 7527091331768779194412) (lf 8523358271) (lf 8523358271)) (node (lf 2056413) (lf 1130533259983028262) (lf 2056413) (lf 2056413)) (node (lf 68727329366077) (lf 9076861016248450646038) (lf 68727329366077) (lf 68727329366077)))) (node (node (node (lf 1105927) (lf 3309863) (lf 8707836089169320017990) (lf 1105927)) (node (lf 15772000427) (lf 1144000075715018768) (lf 15772000427) (lf 15772000427)) (node (lf 57730333810761) (lf 963875880890449984) (lf 57730333810761) (lf 57730333810761)) (node (lf 1925283) (lf 6051171642093026263048) (lf 1925283) (lf 1925283))) (node (node (lf 112711552966797) (lf 3359067) (lf 112711552966797) (lf 112711552966797)) (node (lf 93091568025198314593337364) (lf 8264916049926136627228) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 1071978770662473870) (lf 698136016694919176) (lf 1071978770662473870) (lf 1071978770662473870)) (node (lf 16040943819) (lf 1098953083654373384) (lf 16040943819) (lf 16040943819))) (node (node (lf 5838921751) (lf 774704902311346204) (lf 5838921751) (lf 5838921751)) (node (lf 516157) (lf 1008900880973791272) (lf 516157) (lf 516157)) (node (lf 119311441748119) (lf 1044920335634071572) (lf 119311441748119) (lf 119311441748119)) (node (lf 68727329169461) (lf 7305739396888977145876) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 15101075613) (lf 13087801408) (lf 15101075613) (lf 15101075613)) (node (lf 17114325151) (lf 123156845821996) (lf 17114325151) (lf 17114325151)) (node (lf 6510321693) (lf 1130537659237564472) (lf 6510321693) (lf 6510321693)) (node (lf 1148555360443547838) (lf 9002839860469435924516) (lf 1148555360443547838) (lf 1148555360443547838)))) (node (node (node (lf 11208351879) (lf 3424565) (lf 9076861052532334362712) (lf 11208351879)) (node (lf 12684992653) (lf 900814488306286608) (lf 12684992653) (lf 12684992653)) (node (lf 972888033719779464) (lf 9298113886230101524552) (lf 972888033719779464) (lf 972888033719779464)) (node (lf 15638241445) (lf 7305586267904576503816) (lf 15638241445) (lf 15638241445))) (node (node (lf 10671480971) (lf 3228009) (lf 10671480971) (lf 10671480971)) (node (lf 9002857885867424759972) (lf 900805694897848348) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 14430150867) (lf 972852292208517128) (lf 14430150867) (lf 14430150867)) (node (lf 139104127639757) (lf 6789068428839538032652) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 7896026205551422750854) (lf 819741998096760862) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 1564827) (lf 918844280247222312) (lf 1564827) (lf 1564827)) (node (lf 9076798001593970114710) (lf 1062934734277804054) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 69826975260727) (lf 6789140491931134230550) (lf 69826975260727) (lf 69826975260727))) (node (node (lf 29140078370853) (lf 963882476215304259) (lf 29140078370853) (lf 29140078370853)) (node (lf 1728707) (lf 116559910174766) (lf 1728707) (lf 1728707)) (node (lf 16980353181) (lf 1130531063107223622) (lf 16980353181) (lf 16980353181)) (node (lf 3227907) (lf 8707691956389057855526) (lf 3227907) (lf 3227907)))))) (node (node (node (node (node (lf 286725) (lf 3449251) (lf 1062940778772955174) (lf 286725)) (node (lf 88255274414894044026257412) (lf 1135019264605519939) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 97926681079912863791333380) (lf 9298167915131978907694) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 6510338079) (lf 1130538759688732742) (lf 6510338079) (lf 6510338079))) (node (node (lf 7305658333200028598407) (lf 3473723) (lf 9076897092324469669996) (lf 7305658333200028598407)) (node (lf 8707709974640019669132) (lf 1144008871808172048) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 1663051) (lf 9371954905720602493000) (lf 1663051) (lf 1663051)) (node (lf 16443547813) (lf 6125057697579801018376) (lf 16443547813) (lf 16443547813))) (node (node (lf 11745353871) (lf 3244397) (lf 11745353871) (lf 11745353871)) (node (lf 1499191) (lf 112160655638556) (lf 1499191) (lf 1499191)) (node (lf 16309182611) (lf 1062934733338279944) (lf 16309182611) (lf 16309182611)) (node (lf 130307497500845) (lf 6789140486433576091660) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 5972877321) (lf 86868935335966) (lf 5972877321) (lf 5972877321)) (node (lf 1400987) (lf 1135017065582231592) (lf 1400987) (lf 1400987)) (node (lf 6510288983) (lf 1130538756467507222) (lf 6510288983) (lf 6510288983)) (node (lf 13798732086116386258998) (lf 747680006884605974) (lf 13798732086116386258998) (lf 13798732086116386258998)))) (node (node (node (lf 1335435) (lf 3490065) (lf 8560262128882793775160) (lf 1335435)) (node (lf 100617059360903) (lf 1135030264486920288) (lf 100617059360903) (lf 100617059360903)) (node (lf 98531217821732469624815622) (lf 117659824472116) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 6510288977) (lf 1130534362850115672) (lf 6510288977) (lf 6510288977))) (node (node (lf 13422895236) (lf 3293511) (lf 13422895236) (lf 13422895236)) (node (lf 12819226767) (lf 1144026463994478608) (lf 12819226767) (lf 12819226767)) (node (lf 100344827939109294114947140) (lf 963886876006727764) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 16577847527) (lf 9002758780282980319240) (lf 16577847527) (lf 16577847527))) (node (node (lf 12013723795) (lf 3342711) (lf 12013723795) (lf 12013723795)) (node (lf 135802102669463) (lf 918821190502776862) (lf 135802102669463) (lf 135802102669463)) (node (lf 117112149942421) (lf 137998105182220) (lf 117112149942421) (lf 117112149942421)) (node (lf 17114718439) (lf 1107962482066587660) (lf 17114718439) (lf 17114718439))) (node (node (lf 1302683) (lf 963864884029186092) (lf 1302683) (lf 1302683)) (node (lf 16980123837) (lf 917544) (lf 16980123837) (lf 16980123837)) (node (lf 761939) (lf 828753601303609382) (lf 761939) (lf 761939)) (node (lf 2056315) (lf 8560181045397803286550) (lf 2056315) (lf 2056315)))) (node (node (node (lf 9463472261) (lf 3473695) (lf 8707836088069808390212) (lf 9463472261)) (node (lf 57727112224777) (lf 17047249022) (lf 57727112224777) (lf 57727112224777)) (node (lf 57729796874311) (lf 123157516910646) (lf 57729796874311) (lf 57729796874311)) (node (lf 1892581) (lf 1099009161364930670) (lf 1892581) (lf 1892581))) (node (node (lf 42334217707533) (lf 3375445) (lf 42334217707533) (lf 42334217707533)) (node (lf 12282388627) (lf 900805692213231644) (lf 12282388627) (lf 12282388627)) (node (lf 16040681671) (lf 138553498501216) (lf 16040681671) (lf 16040681671)) (node (lf 13282160193960214593576) (lf 9076680864566774104072) (lf 13282160193960214593576) (lf 13282160193960214593576))) (node (node (lf 810733704834072708) (lf 116553870237712) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 4362543159) (lf 9371909846634584522782) (lf 4362543159) (lf 4362543159)) (node (lf 52232775720983) (lf 1130533258372415502) (lf 52232775720983) (lf 52232775720983)) (node (lf 1990771) (lf 8707908115977032499214) (lf 1990771) (lf 1990771))) (node (node (lf 10551960965571011592206) (lf 12214362166) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 8523341871) (lf 105564659515436) (lf 8523341871) (lf 8523341871)) (node (lf 1826971) (lf 1130538757541249062) (lf 1826971) (lf 1826971)) (node (lf 1139548161054703804) (lf 747687703466000420) (lf 1139548161054703804) (lf 1139548161054703804)))) (node (node (node (lf 1543626759) (lf 3391789) (lf 1044953867785797712) (lf 1543626759)) (node (lf 11068316684945203691532) (lf 98959536488464) (lf 11068316684945203691532) (lf 11068316684945203691532)) (node (lf 119310502125765) (lf 9298167925027583557696) (lf 119310502125765) (lf 119310502125765)) (node (lf 7852597349) (lf 9076437670186895654920) (lf 7852597349) (lf 7852597349))) (node (node (lf 7527046286980775231620) (lf 3318163) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 134702322573477) (lf 95667980976156) (lf 134702322573477) (lf 134702322573477)) (node (lf 53331750395921) (lf 747682759421771784) (lf 53331750395921) (lf 53331750395921)) (node (lf 62129722712141) (lf 9076770936559321677832) (lf 62129722712141) (lf 62129722712141))) (node (node (lf 118208171532435) (lf 900805692213452828) (lf 118208171532435) (lf 118208171532435)) (node (lf 516139) (lf 900818886352863272) (lf 516139) (lf 516139)) (node (lf 135804250415255) (lf 1130534358286712852) (lf 135804250415255) (lf 135804250415255)) (node (lf 139104664461525) (lf 8707745989688981749780) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 15033958558) (lf 1144021520621748288) (lf 15033958558) (lf 15033958558)) (node (lf 12953559225) (lf 1144008871808729132) (lf 12953559225) (lf 12953559225)) (node (lf 6241755165) (lf 1130522266879852612) (lf 6241755165) (lf 6241755165)) (node (lf 8523849793) (lf 1062939679261327396) (lf 8523849793) (lf 8523849793))))) (node (node (node (node (lf 548875) (lf 3211529) (lf 7305793459875714990136) (lf 548875)) (node (lf 810742502000967812) (lf 1144030862041055299) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 125907840344261) (lf 139649654702126) (lf 125907840344261) (lf 125907840344261)) (node (lf 15101321431) (lf 129752774836304) (lf 15101321431) (lf 15101321431))) (node (node (lf 1140924421) (lf 3408193) (lf 1140924421) (lf 1140924421)) (node (lf 61026049777679) (lf 12080021520) (lf 61026049777679) (lf 61026049777679)) (node (lf 13758980235) (lf 9372081006510169096264) (lf 13758980235) (lf 13758980235)) (node (lf 7986815079) (lf 7969732104954111623176) (lf 7986815079) (lf 7986815079))) (node (node (lf 44531361898505) (lf 3457393) (lf 44531361898505) (lf 44531361898505)) (node (lf 65424767508503) (lf 954848890426392604) (lf 65424767508503) (lf 65424767508503)) (node (lf 48933972254741) (lf 1098963530357309448) (lf 48933972254741) (lf 48933972254741)) (node (lf 1067481769849749676) (lf 7231952416195958210572) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 5973155861) (lf 1144001175226966046) (lf 5973155861) (lf 5973155861)) (node (lf 1548349) (lf 13690830888) (lf 1548349) (lf 1548349)) (node (lf 6510288969) (lf 882795697320525860) (lf 6510288969) (lf 6510288969)) (node (lf 140204310421719) (lf 828744800177422358) (lf 140204310421719) (lf 140204310421719)))) (node (node (node (lf 7158066364012550996100) (lf 3375385) (lf 891820483728162884) (lf 7158066364012550996100)) (node (lf 1035927981531652258) (lf 917571) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 13490512007) (lf 9371954894725486215220) (lf 13490512007) (lf 13490512007)) (node (lf 123709958095064) (lf 1130533264412213352) (lf 123709958095064) (lf 123709958095064))) (node (node (lf 13624254603) (lf 3424585) (lf 13624254603) (lf 13624254603)) (node (lf 8781505959233624260750) (lf 14362001424) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 100344827939109294114897932) (lf 14227996756) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 16577781927) (lf 7969822176946659196936) (lf 16577781927) (lf 16577781927))) (node (node (lf 5704425491) (lf 3391869) (lf 5704425491) (lf 5704425491)) (node (lf 135802505322663) (lf 1144001175226744862) (lf 135802505322663) (lf 135802505322663)) (node (lf 134704738771141) (lf 1062934733606715404) (lf 134704738771141) (lf 134704738771141)) (node (lf 1144045712696983726) (lf 9076861010750892507148) (lf 1144045712696983726) (lf 1144045712696983726))) (node (node (lf 10478020865789331144716) (lf 864786790463569966) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 12684992669) (lf 17046683688) (lf 12684992669) (lf 12684992669)) (node (lf 1007711) (lf 1130512369261789222) (lf 1007711) (lf 1007711)) (node (lf 1007723) (lf 1062931982679932950) (lf 1007723) (lf 1007723)))) (node (node (node (lf 10000375941) (lf 3195173) (lf 9076843027138708570180) (lf 10000375941)) (node (lf 10920940896786378424328) (lf 810733698323546128) (lf 10920940896786378424328) (lf 10920940896786378424328)) (node (lf 57729259986953) (lf 138550679928886) (lf 57729259986953) (lf 57729259986953)) (node (lf 1876131) (lf 1130538762775740532) (lf 1876131) (lf 1876131))) (node (node (lf 81000833945388945089052676) (lf 3539285) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 1482805) (lf 1008892084880736284) (lf 1482805) (lf 1482805)) (node (lf 14966907023) (lf 17046683760) (lf 14966907023) (lf 14966907023)) (node (lf 128108541542600) (lf 8707754990291166740488) (lf 128108541542600) (lf 128108541542600))) (node (node (lf 7822230220957683957892) (lf 286736) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 4362543145) (lf 10604118046) (lf 4362543145) (lf 4362543145)) (node (lf 65426780905495) (lf 1130493676355878932) (lf 65426780905495) (lf 65426780905495)) (node (lf 16443662515) (lf 675621313334919188) (lf 16443662515) (lf 16443662515))) (node (node (lf 12819095703) (lf 963875879145463872) (lf 12819095703) (lf 12819095703)) (node (lf 12953575583) (lf 8265060173910305767468) (lf 12953575583) (lf 12953575583)) (node (lf 2056395) (lf 972878684984377400) (lf 2056395) (lf 2056395)) (node (lf 2089087) (lf 9002758795676143108132) (lf 2089087) (lf 2089087)))) (node (node (node (lf 4764917767) (lf 3522861) (lf 1062977062656868432) (lf 4764917767)) (node (lf 11068532865973856010252) (lf 112155286634512) (lf 11068532865973856010252) (lf 11068532865973856010252)) (node (lf 119310502125705) (lf 138551351017536) (lf 119310502125705) (lf 119310502125705)) (node (lf 7315693637) (lf 666607517010395144) (lf 7315693637) (lf 7315693637))) (node (node (lf 25839664226311) (lf 3473761) (lf 25839664226311) (lf 25839664226311)) (node (lf 134702859493557) (lf 7527091322972686172188) (lf 134702859493557) (lf 134702859493557)) (node (lf 62127843385361) (lf 882790748243132424) (lf 62127843385361) (lf 62127843385361)) (node (lf 68727060930637) (lf 9076842994153359736840) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 118209782210711) (lf 1008892084880957468) (lf 118209782210711) (lf 118209782210711)) (node (lf 1564861) (lf 900819985864507432) (lf 1564861) (lf 1564861)) (node (lf 122609976533143) (lf 882790749182656534) (lf 122609976533143) (lf 122609976533143)) (node (lf 1135041812513980628) (lf 972858889278717972) (lf 1135041812513980628) (lf 1135041812513980628))) (node (node (lf 352291) (lf 963880277192015939) (lf 352291) (lf 352291)) (node (lf 565315) (lf 8264952088618760306734) (lf 565315) (lf 565315)) (node (lf 16980386013) (lf 1071964473856475204) (lf 16980386013) (lf 16980386013)) (node (lf 8389533793) (lf 8560262117887677497380) (lf 8389533793) (lf 8389533793))))) (node (node (node (node (lf 1204357) (lf 3195149) (lf 891813886658396216) (lf 1204357)) (node (lf 8412526040113556504708) (lf 1144031961552699459) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 125907840311429) (lf 109963242962996) (lf 125907840311429) (lf 125907840311429)) (node (lf 1827031) (lf 138005219033168) (lf 1827031) (lf 1827031))) (node (node (lf 40134926016521) (lf 3227973) (lf 40134926016521) (lf 40134926016521)) (node (lf 11142328850567594852366) (lf 12885426192) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 44535388921925) (lf 963882477960216652) (lf 44535388921925) (lf 44535388921925)) (node (lf 7449927719) (lf 9002749773083725561864) (lf 7449927719) (lf 7449927719))) (node (node (lf 1225023080250851340) (lf 3228021) (lf 1225023080250851340) (lf 1225023080250851340)) (node (lf 101717107957927) (lf 123155772080156) (lf 101717107957927) (lf 101717107957927)) (node (lf 102762089264516544363790356) (lf 698136016963354636) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 1957999) (lf 8781478918390379118604) (lf 1957999) (lf 1957999))) (node (node (lf 1261056277933637652) (lf 109964249595944) (lf 1261056277933637652) (lf 1261056277933637652)) (node (lf 4094074925) (lf 14227767336) (lf 4094074925) (lf 4094074925)) (node (lf 123709622509769) (lf 137999715794980) (lf 123709622509769) (lf 123709622509769)) (node (lf 140204310323383) (lf 7305793441184017317910) (lf 140204310323383) (lf 140204310323383)))) (node (node (node (lf 2483101701) (lf 3391773) (lf 9002902928456405270596) (lf 2483101701)) (node (lf 31338833174565) (lf 139648916504688) (lf 31338833174565) (lf 31338833174565)) (node (lf 15503777927) (lf 105565330604086) (lf 15503777927) (lf 15503777927)) (node (lf 827427) (lf 1071986464089030764) (lf 827427) (lf 827427))) (node (node (lf 1155085) (lf 3375437) (lf 1155085) (lf 1155085)) (node (lf 1425580) (lf 139646433361936) (lf 1425580) (lf 1425580)) (node (lf 121509793800333) (lf 123159664394326) (lf 121509793800333) (lf 121509793800333)) (node (lf 62129454227529) (lf 9002839845076273135624) (lf 62129454227529) (lf 62129454227529))) (node (node (lf 5704687637) (lf 3383707) (lf 5704687637) (lf 5704687637)) (node (lf 9076653869361651925142) (lf 819742001116659742) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 134705007206549) (lf 1107970729880502284) (lf 134705007206549) (lf 134705007206549)) (node (lf 7584211049) (lf 9076473702282449567758) (lf 7584211049) (lf 7584211049))) (node (node (lf 10537312397) (lf 11677491246) (lf 10537312397) (lf 10537312397)) (node (lf 4362592311) (lf 8264952087519248678956) (lf 4362592311) (lf 4362592311)) (node (lf 1827037) (lf 1044926383417786406) (lf 1827037) (lf 1827037)) (node (lf 2056427) (lf 8707908120375079010326) (lf 2056427) (lf 2056427)))) (node (node (node (lf 13221666949) (lf 3211559) (lf 1062958370958999622) (lf 13221666949)) (node (lf 7181017131) (lf 85769423388688) (lf 7181017131) (lf 7181017131)) (node (lf 57730333745221) (lf 112163071557696) (lf 57730333745221) (lf 57730333745221)) (node (lf 1892515) (lf 8707493781512778776584) (lf 1892515) (lf 1892515))) (node (node (lf 95118293049477) (lf 3473751) (lf 95118293049477) (lf 95118293049477)) (node (lf 64324987297813) (lf 6420241642551826022428) (lf 64324987297813) (lf 64324987297813)) (node (lf 130855441318030) (lf 129752774959212) (lf 130855441318030) (lf 130855441318030)) (node (lf 16040960235) (lf 1044909887320621064) (lf 16040960235) (lf 16040960235))) (node (node (lf 2080563207) (lf 138546787147792) (lf 2080563207) (lf 2080563207)) (node (lf 12416630964) (lf 900814488306286632) (lf 12416630964) (lf 12416630964)) (node (lf 103367511432038389123694614) (lf 1130511268542185492) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 9224480056519836713138) (lf 738671708118220820) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 12953313437) (lf 107215269527616) (lf 12953313437) (lf 12953313437)) (node (lf 17114325175) (lf 116559775957036) (lf 17114325175) (lf 17114325175)) (node (lf 6510321749) (lf 1062950677531951160) (lf 6510321749) (lf 6510321749)) (node (lf 115457101795695841518534718) (lf 7969822192339821985828) (lf 115457101795695841518534718) (lf 115457101795695841518534718)))) (node (node (node (lf 11208302727) (lf 3457327) (lf 1099008059235991632) (lf 11208302727)) (node (lf 12684992677) (lf 138546786926608) (lf 12684992677) (lf 12684992677)) (node (lf 128106595131529) (lf 112163608428616) (lf 128106595131529) (lf 128106595131529)) (node (lf 15906709733) (lf 6051207670890045292552) (lf 15906709733) (lf 15906709733))) (node (node (lf 9961448981879765196806) (lf 3309923) (lf 9961448981879765196806) (lf 9961448981879765196806)) (node (lf 103915996881045) (lf 864776897878818844) (lf 103915996881045) (lf 103915996881045)) (node (lf 12396716473473078722576) (lf 1130512367248523272) (lf 12396716473473078722576) (lf 12396716473473078722576)) (node (lf 110016824881924623630630988) (lf 6789041407241773760524) (lf 110016824881924623630630988) (lf 110016824881924623630630988))) (node (node (lf 963870386419851410) (lf 1134992876326379548) (lf 963870386419851410) (lf 963870386419851410)) (node (lf 2056381) (lf 12214255656) (lf 2056381) (lf 2056381)) (node (lf 9076798002144061571222) (lf 972862741730230294) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 1135041811574325428) (lf 9002983966861419020308) (lf 1135041811574325428) (lf 1135041811574325428))) (node (node (lf 1400995) (lf 1135017065582231619) (lf 1400995) (lf 1400995)) (node (lf 1614019) (lf 109962840309806) (lf 1614019) (lf 1614019)) (node (lf 14832803997) (lf 138001997496390) (lf 14832803997) (lf 14832803997)) (node (lf 3187075) (lf 828753596270444582) (lf 3187075) (lf 3187075))))) (node (node (node (node (lf 1204359) (lf 3375377) (lf 972878680488017976) (lf 1204359)) (node (lf 88858040197222780681601030) (lf 123158389456992) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 8412670170696942895236) (lf 954862084565925940) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 1826975) (lf 1062968266563715099) (lf 1826975) (lf 1826975))) (node (node (lf 109960357789828) (lf 3162439) (lf 109960357789828) (lf 109960357789828)) (node (lf 16040452267) (lf 13422362640) (lf 16040452267) (lf 16040452267)) (node (lf 44535388872717) (lf 1144026463994773580) (lf 44535388872717) (lf 44535388872717)) (node (lf 16040927463) (lf 7969741112153366380552) (lf 16040927463) (lf 16040927463))) (node (node (lf 82814444134824463330082835) (lf 3211639) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 105015777091735) (lf 1134992876326748188) (lf 105015777091735) (lf 105015777091735)) (node (lf 102762974726248130400518164) (lf 882790748511567884) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 13503584176538450182190) (lf 972854491232206860) (lf 13503584176538450182190) (lf 13503584176538450182190))) (node (node (lf 237595) (lf 10939662376) (lf 237595) (lf 237595)) (node (lf 8389107741) (lf 123152819290152) (lf 8389107741) (lf 8389107741)) (node (lf 119311374647496) (lf 1071946881670430756) (lf 119311374647496) (lf 119311374647496)) (node (lf 1144050111280365750) (lf 8707745990788493377558) (lf 1144050111280365750) (lf 1144050111280365750)))) (node (node (node (lf 4630618117) (lf 3522845) (lf 1062957271447371844) (lf 4630618117)) (node (lf 57728185999399) (lf 16912449603) (lf 57728185999399) (lf 57728185999399)) (node (lf 48933166964805) (lf 116560447045686) (lf 48933166964805) (lf 48933166964805)) (node (lf 876611) (lf 1108015258624950299) (lf 876611) (lf 876611))) (node (node (lf 42334217674763) (lf 3539277) (lf 42334217674763) (lf 42334217674763)) (node (lf 3691421747) (lf 711654505716105244) (lf 3691421747) (lf 3691421747)) (node (lf 1062962225558880396) (lf 139652339056726) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 13282160193960349040680) (lf 7969876220142187741192) (lf 13282160193960349040680) (lf 13282160193960349040680))) (node (node (lf 117108525670547) (lf 94562496643088) (lf 117108525670547) (lf 117108525670547)) (node (lf 1515577) (lf 112160789856286) (lf 1515577) (lf 1515577)) (node (lf 9003002018649834406036) (lf 137998239399950) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 62129722695761) (lf 8707745986390446866446) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 121506572181645) (lf 864791188510081078) (lf 121506572181645) (lf 121506572181645)) (node (lf 4228309039) (lf 8264961094718503436332) (lf 4228309039) (lf 4228309039)) (node (lf 1810587) (lf 1071947981182058534) (lf 1810587) (lf 1810587)) (node (lf 114852565098911132447113276) (lf 9076870023447705403414) (lf 114852565098911132447113276) (lf 114852565098911132447113276)))) (node (node (node (lf 1006706695) (lf 3326247) (lf 9076770970644182138950) (lf 1006706695)) (node (lf 11745452171) (lf 86864103194640) (lf 11745452171) (lf 11745452171)) (node (lf 48933703852041) (lf 117660629778496) (lf 48933703852041) (lf 48933703852041)) (node (lf 1990851) (lf 6789041405042750504968) (lf 1990851) (lf 1990851))) (node (node (lf 774704907278172292) (lf 3391835) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 93091568025198314593222676) (lf 774704905331245084) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 53331750395977) (lf 698139315229851656) (lf 53331750395977) (lf 53331750395977)) (node (lf 16040943787) (lf 1107960283043332104) (lf 16040943787) (lf 16040943787))) (node (node (lf 47832446984211) (lf 783712101566103580) (lf 47832446984211) (lf 47832446984211)) (node (lf 499763) (lf 11543085096) (lf 499763) (lf 499763)) (node (lf 122610110881991) (lf 1130531059751780372) (lf 122610110881991) (lf 122610110881991)) (node (lf 13724936101522781798452) (lf 828743700665794580) (lf 13724936101522781798452) (lf 13724936101522781798452))) (node (node (lf 12886196380) (lf 1135012667535679552) (lf 12886196380) (lf 12886196380)) (node (lf 1581121) (lf 9298167914032467279916) (lf 1581121) (lf 1581121)) (node (lf 6241820749) (lf 1130512371275055172) (lf 6241820749) (lf 6241820749)) (node (lf 1148555359906676926) (lf 882795692287361060) (lf 1148555359906676926) (lf 1148555359906676926)))) (node (node (node (lf 13355835527) (lf 3473717) (lf 8781713156148537688168) (lf 13355835527)) (node (lf 15906349229) (lf 918828887084204048) (lf 15906349229) (lf 15906349229)) (node (lf 1044945627757707400) (lf 9371900862525073948744) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 16443613413) (lf 675614716265152520) (lf 16443613413) (lf 16443613413))) (node (node (lf 11745222795) (lf 3260777) (lf 11745222795) (lf 11745222795)) (node (lf 9002857885867424759956) (lf 109961632350236) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 16309199059) (lf 972862740790706184) (lf 16309199059) (lf 16309199059)) (node (lf 139104127639725) (lf 666609716033650700) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 1543675913) (lf 864777994370547742) (lf 1543675913) (lf 1543675913)) (node (lf 2056383) (lf 954873077803057192) (lf 2056383) (lf 2056383)) (node (lf 1777753) (lf 1130533258909286422) (lf 1777753) (lf 1777753)) (node (lf 65428660084791) (lf 738672807629848598) (lf 65428660084791) (lf 65428660084791))) (node (node (lf 29140078338053) (lf 112157702848579) (lf 29140078338053) (lf 29140078338053)) (node (lf 1613893) (lf 963865985285799982) (lf 1613893) (lf 1613893)) (node (lf 9298167940976408625308) (lf 1062958374113345606) (lf 9298167940976408625308) (lf 9298167940976408625308)) (node (lf 3293443) (lf 9002839861568947552294) (lf 3293443) (lf 3293443)))))) (node (node (node (node (node (lf 548869) (lf 3482023) (lf 8560262118987189125158) (lf 548869)) (node (lf 99517413499013) (lf 963886874261880899) (lf 99517413499013) (lf 99517413499013)) (node (lf 97926681115941660810297348) (lf 9371954891426951331886) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 8523604055) (lf 138003205521488) (lf 8523604055) (lf 8523604055))) (node (node (lf 1122313) (lf 3506491) (lf 1122313) (lf 1122313)) (node (lf 1433647) (lf 95665028186128) (lf 1433647) (lf 1433647)) (node (lf 12175328511995280900106) (lf 13422690376) (lf 12175328511995280900106) (lf 12175328511995280900106)) (node (lf 15369543845) (lf 6789140484234552836104) (lf 15369543845) (lf 15369543845))) (node (node (lf 783713206178758790) (lf 3162479) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 31339772796967) (lf 9298077833243826683932) (lf 31339772796967) (lf 31339772796967)) (node (lf 8929188018558074372242) (lf 1130533257969762312) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 139104127393965) (lf 738667310071709708) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 5973155863) (lf 10940039198) (lf 5973155863) (lf 5973155863)) (node (lf 2056363) (lf 1144024264971190312) (lf 2056363) (lf 2056363)) (node (lf 5973401673) (lf 747687708499165220) (lf 5973401673) (lf 5973401673)) (node (lf 13798700558169410289718) (lf 7969741119849947774998) (lf 13798700558169410289718) (lf 13798700558169410289718)))) (node (node (node (lf 1597579) (lf 3522833) (lf 9076770962947600744504) (lf 1597579)) (node (lf 127005875364007) (lf 1144037459110920259) (lf 127005875364007) (lf 127005875364007)) (node (lf 12027736550504384708614) (lf 1008905280094470196) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 12986944728738600517712) (lf 1130537661385048152) (lf 12986944728738600517712) (lf 12986944728738600517712))) (node (node (lf 1006739467) (lf 3342663) (lf 1006739467) (lf 1006739467)) (node (lf 16040452239) (lf 116555749425168) (lf 16040452239) (lf 16040452239)) (node (lf 100344237589254090412032012) (lf 117661971955796) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 16040911047) (lf 7231952413996934955016) (lf 16040911047) (lf 16040911047))) (node (node (lf 14161207443) (lf 3449251) (lf 14161207443) (lf 14161207443)) (node (lf 100617327796375) (lf 1008893184392364062) (lf 100617327796375) (lf 100617327796375)) (node (lf 134704470319253) (lf 972854491231772684) (lf 134704470319253) (lf 134704470319253)) (node (lf 140203773452463) (lf 8560262104693537964044) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 1269907) (lf 94568939651116) (lf 1269907) (lf 1269907)) (node (lf 12685058221) (lf 138546787516456) (lf 12685058221) (lf 12685058221)) (node (lf 761931) (lf 1130504672680280102) (lf 761931) (lf 761931)) (node (lf 1024123) (lf 9076689879462610255894) (lf 1024123) (lf 1024123)))) (node (node (node (lf 10000343173) (lf 3490079) (lf 8781623064364780814404) (lf 10000343173)) (node (lf 57728185999369) (lf 1144052852273938499) (lf 57728185999369) (lf 57728185999369)) (node (lf 44535120453641) (lf 9298167919530025418806) (lf 44535120453641) (lf 44535120453641)) (node (lf 1925349) (lf 1108016360619688046) (lf 1925349) (lf 1925349))) (node (node (lf 42333143932933) (lf 3391829) (lf 42333143932933) (lf 42333143932933)) (node (lf 16308953267) (lf 918820090991149084) (lf 16308953267) (lf 16308953267)) (node (lf 13624729743) (lf 139653010145376) (lf 13624729743) (lf 13624729743)) (node (lf 128108541542600) (lf 891787498379329544) (lf 128108541542600) (lf 128108541542600))) (node (node (lf 954848892909928580) (lf 117653516083216) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 3825655849) (lf 1008893185466564638) (lf 3825655849) (lf 3825655849)) (node (lf 65426915254343) (lf 698140415546802196) (lf 65426915254343) (lf 65426915254343)) (node (lf 7986913395) (lf 9076861011850404134926) (lf 7986913395) (lf 7986913395))) (node (node (lf 10551960982613777399830) (lf 900825483422752832) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 8523341855) (lf 9371810775139363586092) (lf 8523341855) (lf 8523341855)) (node (lf 1728715) (lf 1130511270958104632) (lf 1728715) (lf 1728715)) (node (lf 1139548161054572732) (lf 7969741127546529169444) (lf 1139548161054572732) (lf 1139548161054572732)))) (node (node (node (lf 2617368583) (lf 3440941) (lf 1062968266563715152) (lf 2617368583)) (node (lf 11068532865973856059428) (lf 100059182333968) (lf 11068532865973856059428) (lf 11068532865973856059428)) (node (lf 128106595147973) (lf 9371954901322555981888) (lf 128106595147973) (lf 128106595147973)) (node (lf 7047258181) (lf 5534689829625983565832) (lf 7047258181) (lf 7047258181))) (node (node (lf 918828892453707908) (lf 3375457) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 134702322573461) (lf 7527082315773431414812) (lf 134702322573461) (lf 134702322573461)) (node (lf 62127843418129) (lf 1130494775062216712) (lf 62127843418129) (lf 62127843418129)) (node (lf 68726792478797) (lf 8707908112678497615880) (lf 68726792478797) (lf 68726792478797))) (node (node (lf 118209782145171) (lf 918820090991370268) (lf 118209782145171) (lf 118209782145171)) (node (lf 1007679) (lf 954862082686615592) (lf 1007679) (lf 1007679)) (node (lf 135804116164807) (lf 1098963531162615828) (lf 135804116164807) (lf 135804116164807)) (node (lf 139104664461493) (lf 891794095449096212) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 15033958556) (lf 918844286085726280) (lf 15033958556) (lf 15033958556)) (node (lf 12953559225) (lf 138550008840236) (lf 12953559225) (lf 12953559225)) (node (lf 8389369885) (lf 1130531062973005892) (lf 8389369885) (lf 8389369885)) (node (lf 8523751521) (lf 1071946878650286116) (lf 8523751521) (lf 8523751521))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3227913) (lf 882806687403638840) (lf 77978150488493595035746308)) (node (lf 1026919682631049378) (lf 117655261069379) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 112713432342661) (lf 8264961099116549947444) (lf 112713432342661) (lf 112713432342661)) (node (lf 1843423) (lf 138004547862608) (lf 1843423) (lf 1843423))) (node (node (lf 2751537157) (lf 3547567) (lf 2751537157) (lf 2751537157)) (node (lf 11142112669538808283150) (lf 918834384642424848) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 1925323) (lf 116561923440716) (lf 1925323) (lf 1925323)) (node (lf 7047274567) (lf 8560027915313891016712) (lf 7047274567) (lf 7047274567))) (node (node (lf 44531361882121) (lf 3482023) (lf 44531361882121) (lf 44531361882121)) (node (lf 65424633159703) (lf 116558702215196) (lf 65424633159703) (lf 65424633159703)) (node (lf 64327403610133) (lf 1130537656016338952) (lf 64327403610133) (lf 64327403610133)) (node (lf 1135037413930401964) (lf 828739302619283468) (lf 1135037413930401964) (lf 1135037413930401964))) (node (node (lf 5973155849) (lf 1144021518340046878) (lf 5973155849) (lf 5973155849)) (node (lf 4362575925) (lf 1135019264605519912) (lf 4362575925) (lf 4362575925)) (node (lf 12691792317210438565960) (lf 891802896575283236) (lf 12691792317210438565960) (lf 12691792317210438565960)) (node (lf 140204310421687) (lf 7969822184643240591382) (lf 140204310421687) (lf 140204310421687)))) (node (node (node (lf 1089541) (lf 3408153) (lf 7969885260326791331908) (lf 1089541)) (node (lf 1035923583015338118) (lf 1597552) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 127008023060679) (lf 12080513076) (lf 127008023060679) (lf 127008023060679)) (node (lf 843877) (lf 1130534363923857512) (lf 843877) (lf 843877))) (node (node (lf 11476787339) (lf 3457353) (lf 11476787339) (lf 11476787339)) (node (lf 12953444525) (lf 15033171984) (lf 12953444525) (lf 12953444525)) (node (lf 130305886871749) (lf 138552693194836) (lf 130305886871749) (lf 130305886871749)) (node (lf 15503777959) (lf 8560117987306438590472) (lf 15503777959) (lf 15503777959))) (node (node (lf 29139004465171) (lf 3416479) (lf 29139004465171) (lf 29139004465171)) (node (lf 135801968320663) (lf 94568603549726) (lf 135801968320663) (lf 135801968320663)) (node (lf 119311307415701) (lf 1130533258238197772) (lf 119311307415701) (lf 119311307415701)) (node (lf 62129856946281) (lf 8559955861018387841038) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 10478164980977407000588) (lf 963865983540813870) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 16980091053) (lf 1144052852273938472) (lf 16980091053) (lf 16980091053)) (node (lf 680011) (lf 137999850012710) (lf 680011) (lf 680011)) (node (lf 2072827) (lf 1107967979624726550) (lf 2072827) (lf 2072827)))) (node (node (node (lf 11074117765) (lf 3309861) (lf 9076861041537218084932) (lf 11074117765)) (node (lf 1400875) (lf 819740897712504848) (lf 1400875) (lf 1400875)) (node (lf 48933703852101) (lf 139650191573046) (lf 48933703852101) (lf 48933703852101)) (node (lf 1925351) (lf 6789032397843495747592) (lf 1925351) (lf 1925351))) (node (node (lf 81000834017453136196747268) (lf 3359063) (lf 81000834017453136196747268) (lf 81000834017453136196747268)) (node (lf 31339638464533) (lf 85769423487004) (lf 31339638464533) (lf 31339638464533)) (node (lf 16040648847) (lf 1144052852273938544) (lf 16040648847) (lf 16040648847)) (node (lf 15638249672) (lf 9002902895471056437256) (lf 15638249672) (lf 15638249672))) (node (node (lf 954862087519248516) (lf 1335312) (lf 954862087519248516) (lf 954862087519248516)) (node (lf 106115288719541) (lf 138549069316126) (lf 106115288719541) (lf 106115288719541)) (node (lf 103367511432038939215151174) (lf 747682760227078164) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 16577880275) (lf 7969669061156398088212) (lf 16577880275) (lf 16577880275))) (node (node (lf 14966579351) (lf 1008911876090257472) (lf 14966579351) (lf 14966579351)) (node (lf 17114341567) (lf 112161729380396) (lf 17114341567) (lf 17114341567)) (node (lf 1663131) (lf 1130522266074546232) (lf 1663131) (lf 1663131)) (node (lf 8523800687) (lf 7231952429390097743908) (lf 8523800687) (lf 8523800687)))) (node (node (node (lf 4765048839) (lf 3359023) (lf 1099005860212703312) (lf 4765048839)) (node (lf 11611234469) (lf 116553870016528) (lf 11611234469) (lf 11611234469)) (node (lf 128106595147913) (lf 139650862661696) (lf 128106595147913) (lf 128106595147913)) (node (lf 7852564549) (lf 7969660047360073564168) (lf 7852564549) (lf 7852564549))) (node (node (lf 25840603766799) (lf 3514795) (lf 25840603766799) (lf 25840603766799)) (node (lf 101716973625493) (lf 8264961085922410414108) (lf 101716973625493) (lf 101716973625493)) (node (lf 62128917192721) (lf 1130511267736879112) (lf 62128917192721) (lf 62128917192721)) (node (lf 68727060930605) (lf 8781713103371979554824) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 118209782145159) (lf 89620667564060) (lf 118209782145159) (lf 118209782145159)) (node (lf 1548467) (lf 918834384642424872) (lf 1548467) (lf 1548467)) (node (lf 135804116066455) (lf 1130511268676403222) (lf 135804116066455) (lf 135804116066455)) (node (lf 1135041812513980596) (lf 1044916484390387732) (lf 1135041812513980596) (lf 1135041812513980596))) (node (node (lf 417827) (lf 109958679560259) (lf 417827) (lf 417827)) (node (lf 581699) (lf 98967723868206) (lf 581699) (lf 581699)) (node (lf 15101304989) (lf 1130534361507938372) (lf 15101304989) (lf 15101304989)) (node (lf 8389533761) (lf 8707908128071660404772) (lf 8389533761) (lf 8389533761))))) (node (node (node (node (lf 1335429) (lf 3244301) (lf 7969885253729721565240) (lf 1335429)) (node (lf 1368103) (lf 1144031966183538774) (lf 1368103) (lf 1368103)) (node (lf 8412670172896167502018) (lf 7822338320538517733428) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 17114587351) (lf 1044953867785797659) (lf 17114587351) (lf 17114587351))) (node (node (lf 4899282953) (lf 3260741) (lf 4899282953) (lf 4899282953)) (node (lf 11142328850567594819598) (lf 918844280247222288) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 59928551710789) (lf 117661435084876) (lf 59928551710789) (lf 59928551710789)) (node (lf 7986798663) (lf 6789149491433807593480) (lf 7986798663) (lf 7986798663))) (node (node (lf 1225023080250851336) (lf 3277173) (lf 1225023080250851336) (lf 1225023080250851336)) (node (lf 101717107957911) (lf 9298167905236374257692) (lf 101717107957911) (lf 101717107957911)) (node (lf 102762974726248130400632852) (lf 1130484879725854732) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 62129856929839) (lf 882782498147827724) (lf 62129856929839) (lf 62129856929839))) (node (node (lf 1261056277933637640) (lf 112155286634531) (lf 1261056277933637640) (lf 1261056277933637640)) (node (lf 4094074909) (lf 1135023662652096552) (lf 4094074909) (lf 4094074909)) (node (lf 123709622493385) (lf 972867689868099620) (lf 123709622493385) (lf 123709622493385)) (node (lf 140204310192311) (lf 882787995705966614) (lf 140204310192311) (lf 140204310192311)))) (node (node (node (lf 4630585349) (lf 3440925) (lf 9076689904751377694788) (lf 4630585349)) (node (lf 22542605918217) (lf 139646433361987) (lf 22542605918217) (lf 22542605918217)) (node (lf 8486466154191170060422) (lf 109963377180726) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 942183) (lf 1130534364192292972) (lf 942183) (lf 942183))) (node (node (lf 24740152582155) (lf 3391821) (lf 24740152582155) (lf 24740152582155)) (node (lf 12886327468) (lf 16912449552) (lf 12886327468) (lf 12886327468)) (node (lf 130305886822541) (lf 14362214486) (lf 130305886822541) (lf 130305886822541)) (node (lf 57731139051561) (lf 9076626821371245559816) (lf 57731139051561) (lf 57731139051561))) (node (node (lf 46731190509573) (lf 3506559) (lf 46731190509573) (lf 46731190509573)) (node (lf 9076626847213796245654) (lf 100066161770526) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 134704470204565) (lf 828747553117241358) (lf 134704470204565) (lf 134704470204565)) (node (lf 62129856913489) (lf 738668409583337486) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 12684861589) (lf 1135002771931029550) (lf 12684861589) (lf 12684861589)) (node (lf 4362592303) (lf 810742498443296812) (lf 4362592303) (lf 4362592303)) (node (lf 1810643) (lf 1130531060959739942) (lf 1810643) (lf 1810643)) (node (lf 8389566573) (lf 8781695096670051434518) (lf 8389566573) (lf 8389566573)))) (node (node (node (lf 13221798021) (lf 3227943) (lf 1098987168514834502) (lf 13221798021)) (node (lf 11745468587) (lf 10469212176) (lf 11745468587) (lf 11745468587)) (node (lf 48933166948361) (lf 7896161332227578953792) (lf 48933166948361) (lf 48933166948361)) (node (lf 1990891) (lf 9076428662987640897544) (lf 1990891) (lf 1990891))) (node (node (lf 112710479093893) (lf 3539287) (lf 112710479093893) (lf 112710479093893)) (node (lf 93089501971846011145191444) (lf 6715389547731715719196) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 130856783528078) (lf 698134917183275016) (lf 130856783528078) (lf 130856783528078)) (node (lf 15906726091) (lf 1062924286098538504) (lf 15906726091) (lf 15906726091))) (node (node (lf 3691241495) (lf 139646432993296) (lf 3691241495) (lf 3691241495)) (node (lf 12886417590) (lf 918828887084204072) (lf 12886417590) (lf 12886417590)) (node (lf 119311441748167) (lf 137998642053140) (lf 119311441748167) (lf 119311441748167)) (node (lf 2007157) (lf 6789149498030877360148) (lf 2007157) (lf 2007157))) (node (node (lf 15100797085) (lf 12886237248) (lf 15100797085) (lf 15100797085)) (node (lf 12819226783) (lf 117659287601196) (lf 12819226783) (lf 12819226783)) (node (lf 6510321741) (lf 1130533261190987832) (lf 6510321741) (lf 6510321741)) (node (lf 1148555360443678942) (lf 8560118002699601379364) (lf 1148555360443678942) (lf 1148555360443678942)))) (node (node (node (lf 13355786375) (lf 3506479) (lf 1108015258624950352) (lf 13355786375)) (node (lf 11611185293) (lf 139646432772112) (lf 11611185293) (lf 11611185293)) (node (lf 128107668906121) (lf 954873079682203720) (lf 128107668906121) (lf 128107668906121)) (node (lf 16443580645) (lf 6789077433839769534472) (lf 16443580645) (lf 16443580645))) (node (node (lf 9961448981879698046982) (lf 3178857) (lf 9961448981879698046982) (lf 9961448981879698046982)) (node (lf 134702322458773) (lf 105563585773596) (lf 134702322458773) (lf 134702322458773)) (node (lf 1728595) (lf 85221278613512) (lf 1728595) (lf 1728595)) (node (lf 110016824881924623630630956) (lf 9076437672385918910476) (lf 110016824881924623630630956) (lf 110016824881924623630630956))) (node (node (lf 963870385950048390) (lf 1144000075715338268) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 1564851) (lf 1144014369366392872) (lf 1564851) (lf 1564851)) (node (lf 9076770979996205891734) (lf 1044920335768289302) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 2023543) (lf 8707908119275567382548) (lf 2023543) (lf 2023543))) (node (node (lf 1466531) (lf 1144024264971190339) (lf 1466531) (lf 1466531)) (node (lf 1630403) (lf 918829989012013102) (lf 1630403) (lf 1630403)) (node (lf 16980353229) (lf 972886377069330459) (lf 16980353229) (lf 16980353229)) (node (lf 3195139) (lf 7969822193439333613606) (lf 3195139) (lf 3195139))))) (node (node (node (node (lf 1335431) (lf 3408145) (lf 1044936275599687736) (lf 1335431)) (node (lf 88859811084653856798556166) (lf 15033172003) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 8412670172895966150788) (lf 116560312827956) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 17114587295) (lf 1062968269717995608) (lf 17114587295) (lf 17114587295))) (node (node (lf 109960357789828) (lf 3211591) (lf 109960357789828) (lf 109960357789828)) (node (lf 12819226791) (lf 112157702848528) (lf 12819226791) (lf 12819226791)) (node (lf 59928820162573) (lf 138552156323916) (lf 59928820162573) (lf 59928820162573)) (node (lf 16577798375) (lf 8560036922513145774088) (lf 16577798375) (lf 16577798375))) (node (node (lf 10134659219) (lf 3252619) (lf 10134659219) (lf 10134659219)) (node (lf 135802505339063) (lf 138548935098396) (lf 135802505339063) (lf 135802505339063)) (node (lf 119311307530437) (lf 1130511268005314572) (lf 119311307530437) (lf 119311307530437)) (node (lf 17114718443) (lf 1044912086343876620) (lf 17114718443) (lf 17114718443))) (node (node (lf 253979) (lf 1335336) (lf 253979) (lf 253979)) (node (lf 12953559221) (lf 15033172008) (lf 12953559221) (lf 12953559221)) (node (lf 123159866687688) (lf 1130537657895387172) (lf 123159866687688) (lf 123159866687688)) (node (lf 1144050111280234678) (lf 9076680872263355498518) (lf 1144050111280234678) (lf 1144050111280234678)))) (node (node (node (lf 2483200005) (lf 3359007) (lf 1098986069003206724) (lf 2483200005)) (node (lf 57727112241161) (lf 16913031292) (lf 57727112241161) (lf 57727112241161)) (node (lf 57729259987013) (lf 963870383332311094) (lf 57729259987013) (lf 57729259987013)) (node (lf 942147) (lf 1108015261108060268) (lf 942147) (lf 942147))) (node (node (lf 24740152582149) (lf 3178833) (lf 24740152582149) (lf 24740152582149)) (node (lf 12282405043) (lf 86871887822876) (lf 12282405043) (lf 12282405043)) (node (lf 1062970472097464460) (lf 15033303136) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 108807456308923179341512744) (lf 8560172030501967134728) (lf 108807456308923179341512744) (lf 108807456308923179341512744))) (node (node (lf 99516339626117) (lf 105557613084688) (lf 99516339626117) (lf 99516339626117)) (node (lf 35737953558581) (lf 116558836432926) (lf 35737953558581) (lf 35737953558581)) (node (lf 9003002017000365523092) (lf 1044920335231418382) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 7584194641) (lf 972855590743834638) (lf 7584194641) (lf 7584194641))) (node (node (lf 8117414155484147122316) (lf 963870381587324982) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 4228309023) (lf 7822284272944942678060) (lf 4228309023) (lf 4228309023)) (node (lf 1827027) (lf 1130534359494672422) (lf 1827027) (lf 1827027)) (node (lf 139104664527069) (lf 9076897045045469675542) (lf 139104664527069) (lf 139104664527069)))) (node (node (node (lf 1543577607) (lf 3424553) (lf 8707908146763358076998) (lf 1543577607)) (node (lf 15772016811) (lf 819741997224149008) (lf 15772016811) (lf 15772016811)) (node (lf 57729796874249) (lf 9371909865326282195008) (lf 57729796874249) (lf 57729796874249)) (node (lf 8929278100447367282850) (lf 639585919246123016) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 918820095354028164) (lf 3440987) (lf 918820095354028164) (lf 918820095354028164)) (node (lf 101716973740197) (lf 94568469331996) (lf 101716973740197) (lf 101716973740197)) (node (lf 62127843418185) (lf 1130484879457419272) (lf 62127843418185) (lf 62127843418185)) (node (lf 9224444023324234301610) (lf 8560262102494514708488) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 47832447049751) (lf 810733699330375708) (lf 47832447049751) (lf 47832447049751)) (node (lf 499755) (lf 1144008871808172072) (lf 499755) (lf 499755)) (node (lf 122610110881943) (lf 1062934734143586324) (lf 122610110881943) (lf 122610110881943)) (node (lf 13724904574675183108148) (lf 7969822183543728963604) (lf 13724904574675183108148) (lf 13724904574675183108148))) (node (node (lf 15033680028) (lf 1135014321366990912) (lf 15033680028) (lf 15033680028)) (node (lf 1441187619047702584) (lf 9371954890327439704108) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 8389369941) (lf 107762542051396) (lf 8389369941) (lf 8389369941)) (node (lf 9408965512754617893054) (lf 891802891542118436) (lf 9408965512754617893054) (lf 9408965512754617893054)))) (node (node (node (lf 11208417415) (lf 3359031) (lf 9003074085033454960744) (lf 11208417415)) (node (lf 15906218125) (lf 94565516541968) (lf 15906218125) (lf 15906218125)) (node (lf 8560262138234951729288) (lf 117661166649416) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 15906676933) (lf 7969669054559328321544) (lf 15906676933) (lf 15906676933))) (node (node (lf 96217938911367) (lf 3309929) (lf 96217938911367) (lf 96217938911367)) (node (lf 9002839869819446395028) (lf 7822338307344378200092) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 14295916691) (lf 1130522262853320712) (lf 14295916691) (lf 14295916691)) (node (lf 130307900154029) (lf 675616915288408076) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 3825393685) (lf 900806791725080606) (lf 3825393685) (lf 3825393685)) (node (lf 1466539) (lf 1008916274136809512) (lf 1466539) (lf 1466539)) (node (lf 53332287348821) (lf 1071941933532561430) (lf 53332287348821) (lf 53332287348821)) (node (lf 69826975031351) (lf 7969732112650693017622) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 55528894341157) (lf 112163273179212) (lf 55528894341157) (lf 55528894341157)) (node (lf 46734412161093) (lf 117659421818926) (lf 46734412161093) (lf 46734412161093)) (node (lf 1826911) (lf 1130533262130511942) (lf 1826911) (lf 1826911)) (node (lf 3318163) (lf 9076626837863919976486) (lf 3318163) (lf 3318163)))))))
set_option maxRecDepth 524288 in
private def p32976 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x151c212520385464422900c2a3045d47fe3a38786a397472c42e51fd8022008434191fb8a5a10728fcc1b500220074297814684f709ec138838aa3ef03ac00751f58022007429891f385e6052a8f8c3eb06ad47be3cf87a10d4a12b28f6c8e510b547ae472885b044647a614382b8a3cf195c39651e5a3c61b047f2866704fe3f7425b80e0a3c7198c360455f8abe156c2e851e18d82477e8b591dda28a23da8edc3251fd547661f6866f0a16101a8a6c889114e45aa2bcc3f708d245322bbc5770b7e15e28ebc7490d06197a8eac50d080d474e2d084290b354746341852d229d426e1fa909aa39f01340da917ea39b0c3c1b751cb9112240435e51c98872119436086671fb905860b0818303823f4c8e3c3eb03b9471601a80311e0d470e34b854d084947060e79194867323944084337866e0ddc19c51bf8cee1b3289cc1e922710dbe0f5836ea37b01248ddc077014146e60f5830b047a08848ab86c2a36f215c8dac91f103546ce2b18436a36300540088170a35f00440b9436f8d2201ac110430388ee028a17fc30306de0bfa8d6c615085215c285cc083217143161ec90c4a35716ec2da83d50fb505e6022809b003603820bac179003a05d28d4c68d0cca1d1c35d88f71252246c3c151a783e2013c10651a5869a304a3bac48909a51dc608f81448e271dd432487708e1f1c4c323870e90d3243c43440b189b21344058810690db223c43651a38d1e1b028d0c929233f22748b6519d84a20a528cdc5250ba1466605480dc84670f4c1eb8232a32f0f441985195823e05ca8c9c6452323191c396518f904e12a444788bc96030314580518d911224028c5c11f029546260548106a30f02a407047a38e921dca3cfc79f0ca21e8a8c2c6ad0465460e1fa85e90bd6107a440c927110146061928572a2ff02a406f517d8352068c06f517b913e45e64958912a2ef0b840a2517583ea0964016517380c645528b8c30b044145be00f865ea2db1a6c8b5c3ef084545a61f7806f0849245e4848916a2cf0afc1c5516580aa051a8b1c1f30d52197a8b0c8f11015457e093855b0a0d45760908144a2b7183c26951598d5201d4117484d81322134495880ca2af23c447b48bfa28a22fa8aac3ef0846026444e89291015454e22f844519e935a66ed82cf1ad1232649388c8a2a3041c269514f87ea11cc8a6c04b0839452e32f87b30e9e17428a4c69d0d91451e1f68404a28b24a444e51438b7a173c25d420183d208028a0c073013944ee3d9913aa27f0fb43338451080944f6139838aa2771d2c2e85139859e19a401f8202a26f199c22a86c0a26b095c0578106a2671da43e35131823e051a897c61f07b61f72071c0e30026039a896c4e5022944ae2f8840b097544a63d886170f2e1f6a893c19f077e055c0e351258eca1d8432f47c98f620f3c30887db0d4a0e942f687c90daa4472256c611224512a625485a70959448e3d883cf0fb9330e2a98c67900a210a632ccbf0fc2331a5a3cb4b0fc22d1a630ccc318ce31843f08c649987448c66187e51981448e3f487ef199144862fb87c8a23f123c3da861b0e3e1f741bc86dea23b1ebc3e387c90e9219f432f4149829200540a740a583e2012434282f10425028e05280110145446e03980a2a233015420c47f9801e1fe43fb511791d620c64938830a22b0f643ef51138cf2105a888c6690401443e0f98321046144361ea87d8a217158421b510983e61a8c11751078f0e18c436051058cee1b22881c1cb21ee05e40b983d105360494093838b098e13341f485d121c307942f781dc8013002400090e0a2030b1c1c550ff857e0cca87bc1cb21ee041a87ec055029543ee02a90f98a6e052a87bc02302e543d649488f6a1bb068c86e50f3a1122c140628adea1e3047c0bb47df8f621f7a877c3f503e2015c01650ed8cfe12cc20f49198be21742483c929120d1ffe3ff8918a1d71f5c3e78c8aa1d31a1c02b841aa1cf072c0b88023020d4396495884ca1c71d243d0485182420e2a401c80310a102ce0d480b285330a7c14c838aa1c3199c36086d1080d437e06180c515b943762e88375037d436e2f590c9891212ea5f1c7e70fc62f8a41fd0c9107d43663d887dca1af1ec411986a90d5a1f7a86ac6ad0461434e39590caa1a307cc11950cf824a05c2866c11f02e1432e24484d6a19324d447350c7828204f401650c58f62186c39587dca18707cc3578232902f247c40b4905923e2412860c7490ed942fe2f683ab217b1ebc3e450bb9256224a85cc6af046142de482891f112942d647388cf926a233a469c82511d121964978864900b2014469484f9132239442750b390f6249c41b50918c86424444847d98f621f62858c6c10da3224c49588f88d9f1b3c32286d0926320ec498490d8d4a1e72403c807121942be1bf82aca15b07d40fb838aa1571ebc1d787070f9542a64038823022920d64468825925e20d2404c8091049429e1fc83fb0ba1429627c8552a1470afc850c257074e0e2a84fc19d0bce06c284ec5070ba1426e341841ca133212c478c92910a51fd63fa88f10c8521d6487887490df24d4437509789f614f2496c92f125942564459093926a20fa423c8ef108d424649488f09077202441d508f833a03040d9908d822a422e41a892f103d42268448bcf01862a02844c0c101922a82843c48f09a1) (ReplayFast.packedGroup 6 0x489238ec3191fd61a5c031910924060a1c92b8fe7114a1b4c472890b0f9e1c7218cc69f247e0c62885c4b708350c6618c910b1fbd12d625a84b10ba1442e8858fe124a6442c9174319a4323f1418c8fe100c2063c7e983eb24ba0d5a931c6150ba148ce2b28176863348647e28fe50d3e48cc7e9831923e148ce90c8fc5030606247be8f550aca48cc8ca8f070396042479b5233a42e0fbc0309261244a0c141849232a4c32154495889324bf060c0c48f7d1eaa047c02681b5243a051a907d20f10b9497634d83ef060a0c949128f7d10ba152444488a70849496e2888fe8a2170fdc34f846b221549669138fd2a4af480c3c5cfe70a4b1a4c8b542ed9fc60bb4330913d24b2149492b8fc504763f4c7ef925b247e1954327869d1fce08ec7e9925b1fd601843e791f10c6a18c431783050f163df418b831d24ba088c8a6d14d10b949766ca8d93050e0a3479b925d071609f41f282b2a4bb09cc0578260a4b73fac03086610c6218bc6ca8fe50cd619b47f48fdd0d92194492d8fe1240a151c45288e512461e1c18291f0a4b70fd4238852d0ee6444c3b683ab22414966330918aa4af1984920c6a30d9148de030830b0442214c494880b246e0262918c66f1fd1488625785d08e2f1d341c545258e2e4904292432d86520cb41c545258c5e3f7c8d086a30d3e3f149108524a42306247aa81cb2329468633086c88e2f3f943368fdd24a23f943368fdd07ea19ac7f486611b263f7c38b86510d461a7c7e2852508e214b490a841d22261db43b98f5500a217dc1d581bf15fa04cc63c471780c63f943368fdd0cd63fa4319862f0e2e3f8490888131112229c9028feb0e924682908c099031e06140c5802f238a3f4c7be8f55036a0bcc3b851a18c6618bc409881111122394453885b084a48442a0854924623f1238bc063242e11c429680991026222445384250a821672176cfe314e60bb433a8717227b1a84364471785da47647f58fdf00c61a5c91f86510c9e1a8c34e8fc504763f4c38b8fe1240a247645288e510b647c40f5830504460a1c3c1c3eb05711c5e11d8fd323e21b3c2388fdd242e07ac7f5869700c60fbc33a8d951b260c1438b828707a2088c42a885d1256222444988a7080a470c2498f7d0e1a0c5c13e913c8e2f0c140f58fe71fd61a5c1f7910d0f9e46847f487470f063034666891d0e2e23ce49588f30c85468603183ef234236546c98405080e124c28487090e1a1dcc3e08273057e0bcc1c58f55063a49560be8f7ca48b1c2438687c122791e2e34b83ef23861534452878b241b239449151d98cea462e34f86c88fff1ffc44c491b9252246a176c2ed0d423f948c592511fba00dc922920d1f8a01848ec823b23e23f4a8eccfeb0d3207ac1f68fe1060a1b2432386771fd21d1c8ec889911ca23d442d89230c86088c3c186d3050e1f343968fe6a41b0bb48c58fe10d42063c90652459fc249147e2823b24a73f4c0c28f7d064a47c2922c6a103e6491411852518d42493e233924d8cf21b32922cfe106464822921d1d91fd1462e176874588d61b3a372c05523150bb67ef806307de3f949218fd3248a3f140f5869b0dca1a7434f8fe71fd61b4c04791f105da3f84902818b113e3d5449583eb11e60d6432182f30e8e3fa2176cfe50d3a3f9c369869f1fd6191432986510d3607ac1f7830522da227c452892b11ca23cc449885b0c86088c14382ed1fba101c2848745069e0ae2176c7471fd23654238852d0e8a1db488982ed22411bae29b82f30ee51b967f292451f8a1a6c3728fe123e2018c182818503163df47aa832507d63fac1ac92050a8e0bcc4528fe911ca1d1c49187868dcb47c47f29217248a3f1403183190d9219e433b8fdd23423fac7f487471f8a1a6c0f583ef080a1b94321924d11e51b967f28d950dca1bac3738ccb17c20ebc3e2524d9256492e44f916c8633485c03183ef1b2a364c1928319063e3df40be8f5507d60d64175838b24923c1c36486791fba128c20291a1a3422242924c04d036a02ac13880dca48b018c1f781f30d46443c118822f1efa0c8c18d8feb2386227c4958893248a491e0c28fe0a48b0fbc90b817d1eaa48749228fdd0cf24852922cd951b26101424984a31e0e01340da814f028e428c01180e4a4873f7c03183ef04763f140f986a3045e480c1438fe70da61a4c21188a511ca242c398871aa4831a8491fc6750d9148f60f5806122e31a648b8523b8daa1c3291cc323046148de90b922ea46b15041828176a42b0fd490a523383123df47aa856521e148c63d0832f1ef948369068fd2a45f063c7f0522d904a21023c4c25f07151e163c486370f0948ae0f58699061e0882914c46b17051d163a287471fd219dc3b9522783063df290ac055242948960f5869b0441488e351910ea43b142429784071fb9486690c8f7d243a0c8c0c18fd2a443485c8b9521f925e23a4313521d8d46486e0f98230a4331a8c0f9832f0461485e017803700663d547ee852f07ea19e490ac4710839484e0e58f36a4230fbc0f5869b0442109418285410f4114967ef869b03d63f840318feb240a229444e88e51252216c405822101320c14187818b005e00dc8e28f7d1eaa3f740da811f219a44c40bb81cf0a4a15c2907c889114e45b2906d10f241706147be5209831e3f4a903c1b5009a44c2902c3ef0d2e)) (q (ReplayFast.packedGroup 6 0x4aae0408436a13b17ac21b801d0912183c84e52a98a5e1672953c061254e07cc7e252a780c2017c7e28f7d254b0c8485c52a3815a1742950d2271d15487e90f88c6a53f1a3c8ef529d91ee24a444e84228dd71d2434186eaa53719948d152398d5a48e294cc0850d1a11947ee83ed08724a1444c88e511fe472294bc7cf19994a563db8ccaa527021422683ef0b3a142429792311fba00dc20392918da2468a947c68d23914636409918d0d7d4a368c68812a5171cac88a525d81024972944c5230ba149ce0c58f54899b13342e8525987ee02042b78436a4ab14dc20e490387ba07722e0c92b1205136624485d089ab13542e084d89fc719bc288875e903324a440c40859fc60214919c4390d9d48be92a8f54a42f3f74025809ea42b14b42ce491d8cf224728ffd1ff1fa548360e58172a40701bc91951ff83123d5248ec52f2429220e49a888306d502367be80899fa6060c74540859fc6022404280771d1602040468f7c863f0fac15d408d8e8a491a042c08900b63f8c7ef83ef245e021403980751efa3f1434d83031fc2152448e8424810b3f8c0448fdf241a3f1434d8e8b245e016c042831f1fc202340c588a51eaa23941f5892306b20d5c93482f3060a3fac7f4854723fd298e32786c8863f3f8c7459217011248bc9068fc51fbe1a6c04280791e6e07ac02d8d951b260fac1ac835724d20afc182831d063e0bac1c58a630446217444488a70a4a3f9c14e82b894c73f8c6ca8287051a3f9c34e86dd0e5a186c3ed431f8d3607ac1f78f55063e088c42a885d1256222444988a70a4a3f9c34e86c90cc219e47ee9259080d0c7e143828d1fce1a7436482b30cee0e9c180408d9fc23f7c9028feb0d3e0232042d20d1f8a3a2c9178fdf00b636546c98f7d010a05f47aa8a630122480c7f583eb06b20d5c170831f24e60ae2943c15b0849298e7458f7d030a3f84917817d1eaa47d490680851fbe3f1434d81eb07de016c1f5835906ae0b84175830514c610948f588a494c748bc1f5835706b23fa47ef8d951b2615340ac8feb063e0e2c93982b104e604047f287c50f6e298a870d0e103ca49e6307862ca4e703fc14d81dd07520e2a92dc7490f35496633c867724b63f72906ce8b00fe3df49069246a46f49cc292520d80fe3df49178fdf00b6007c0be8f5523ea48dc8f88fe907de0c141918feb0d2e470c3a3920ca46f1a8c2a0854d1fd60c8c3cf90c5045948be9178fd300e63df41819278a45f3f4c7ef8e8b245e3f4c02d801124b201fc03c8fc51e6e485c1f781891eaa48dc084919f1e0e24a49038891250948de34d823b03d6485c1f78099246e20344088feb125623942b2889310b64a1491291310b360c140eb8174a50b48c490e52838612489293fc0470139476e0c08f7c811302247458fe324fe476a940c1f3217149fe23780a2a4fb1ffc3af5279830e3f828edcfdf07de02247458fe324f249f47be92231f8a01bc34d80a308ee11d47f08fdd01360054017804723b63d54212850d113e229449588e51126248c203863123e20c1419287871fd549f605184771fc249de0c09276a3b715042a391db02ed49ee1fa841ca4f33f4c05184771fc2063493bcf5524eb011c04d5233a44a45c418292331fd549ce07991b51141492e449892b00de492a8d0c0450135424634d806f22990bb6022809c81133f8c17690910d42468404446358c6a18bc938c3090441495e25b841ea2170fd4028910a861b18cc318862f0a9a470c186920d914a48343c350919fbe42447f0818f24ad424684892579fa6024403180890c5e0fac1ab830524e23c1c92b8fc5229a4892938c3eb06b20d5c15f8d951b26499c7aa817d1efa0c7413d82baa1230244044818303123df47aa811f2462481c783810924ae3cdc7e281cb212205cc2b28feaa46314bc29892311fb90f9e1f3926f85d60d62936c565064a05d2935c29b071549a61928356a4cf0fac92481b503ba0d641ab83d324870bac170838aa2e307ac8b847858f9e1e12848c0610616424491252298da61be2848c85d1112229c929490b8da6424218cc30506ad023636486cf0cf211ea044c091011202347ef83191fd6242c7e292671e0e47140848f3724523df492e8fe1241e21544958893031e062c7e98f5507d649441ac8fdd05e6490a907c69903d6087c9078220a45306149148fe0a4cf242c0468fdf063236546c9926724ba3f840c7818b1fa63d541f5804d036a047c924835706b245dc18e82eb0715499e7f58fc51efa0c3c0c2817d03063f847aa8fd308d606d41f58b6d06b207741e982e1067549960da81dca4bb1a841fb925ca4bf18ac29585a0921702347ef86a107ee242c8878fd3031e3f8492ec46b2365495e08480e71e6d242e7be81f3011a3f7c3508d951b264424118817d03063d547e983eb062a0d64175829881cf0a84884408d811a242c0178037006647147ee8f55096e06d413f80e6a433194c32a802c92170c647f580632432242a929c06322d94866046871d8cea4902046c08d1fca0c647f580630e3a242e7e292031efa07ac34b890b1e0e042479b916d114a239442d9225043e483e182828721cd480e1f7830f238648948f6d1ed1149242e18c8feb00c6467c494889112163f84902818f114a3f4c47283eb10b60d5c18292249217018c1f7925f1fa60fac1ab8305241e) (ReplayFast.packedGroup 6 0xfac0e58f37238a481c0da850903ce18842c751fb810a0fb43338037226e23e447f892b11ca224c40881cb080e3cdc28492b0a3c745dc887808d1fc2482c74551d587da199c8ea5177a1f615040468fe11d1602143588fdf09020fbc3478063084a229447288ff2536062c7f48f55234644dc3308fdd07ea015492a50ed80aa02146ca8d930d82478c33086651fca3fa429b841f21da488287dc08d1fc23a2c042910f23f645dc7f5868d2422047c90e8081254a43c47e2830503d60184110885d1112240487d521d810a45dc7f5808d1fc21ac47ef84810a8e31fa908ce8b011a49cc7f05177a3f6443c7458d951b260c949048f55023e43c40ba801b0022016c0408079039a3f7c79b92b3238a06d48bb827b01b948260468fe103163a2a8fdd1f71ef920d641a83dea3ef02347f081851d15466e1f792aca21f02347f092091d1543ae89d85d1024e141a85cd1e70f350c36299919a811b3a2c0428d951b260c3404685410aba15842b18feb1efa017c0c18fd321c624947e281f301061abc85c822f062a0c6c150817d0532074c7aa83e5036e0772871c305061e4a047e2408d861a3a2c04692a7011a0c347458085243a3df48fd90e31fd61a348878f55006643ac04c51c983d60a3410f50eb8102364c6ca91031e6e0fac0428feb0d1a443c7aa83f7233e3f148e484370b3e1a9c31490eb1fcd47260f5808508ca47247ee88f911ee0fb4333892b1252224c3fb8853080e087c09691f6a21f020404290f1060a0c847e281eb0442217444489010d824724918859ca1c70c3490e8f7d0102023474580850d560c94871910f21e23fa47e28f550cca1a4401986c10da249828fdc30d243a3df404083f7010a204c4089211111223947e2890110b607ac3488221060a05dc00a86c12392198433286671fd247ec7ee5261810243c47aa80850d56496487184651fd23f7433292578a22489e1f68406a43b0c3404292271f8a1a4490e8feb239a217444489010d82472433286671fd248547ee521da44e3f14745830d02fa3d5490e8fdd08ca4aa290ec17d1eaa1aac04286911b2a364c1f68667006e1b0447c88f7125624a44498853243a0dbc2cd830502b6055c31586290f3e1e845a1874f225e494e26285d0a44f3a2c046830d07ee36546c981f301061abc21b90b9045e11940be8323062a0a647ee8f551fd600dc0db929905d60522908c81311122404046830d07ee02140f980830d5e10dc85c822f08ca0c8c1518fdd1fd63f9c333868d241f1cd435f408d9d163f4c046805b00be01747be92111e6d02360428fd3244e3fac346830d011a483c35786a71f8a3f9c39a91b8a41f0c3404092271fd6483c1fb8e8b086e06242328f551fba465401b81cb25324ac479b52279d16489c030805f00ba3f147be8f3705424612913c30d0d56483c74580850312060c7aa8f7d0102496408f919508ca05dc0e58fdd060a0cbc79b83ed0cce00dc7e291c503d61a449308220a41f0c341fb8e8b010a204c907888900b6018402f805d12023f147be8f370d5e0a8421b9185251e3faa907c30d07ee0214409881111122394480885b254202049078feb0d1a45c48e48fc50d5e10da907c0850d5649648e4868b0d223f9c8f28fc48fbb07ac11046eb83d61a44938430d9d1602147ef83ef0d1e018c18687dd0a821094452889d11ca24a442d88ff1246202c8d186310cca199c7f48fdd0a5a495c8e28f3707d61bac7aa817d1efa159403c919f1fd6483c7e246eb85e61bac1a98feb060a1e1a3eecfdf1d16018c3ee8f7d244e3f1493692931d16018c0ba9253114a239447f929d238a484a929d2531d154a76042929b23463fa43338fdd0a5a495e0289256a5270214347842387de0c142119224a5070eac1c5526da56a3f7a913cfdf061a1f747be81f324070c8403f910f04561aa415084d4a33f0c841ab47dd8fba3fac7ef854d17351f767ef830d1d16018c042868f07de467c19287dd0d4a438c7f48665253a468a8f2c2a323091f76186926d064a1e7c30f83db1b2a1f728cfcfdf061a3a2c03180850d1e0fbc3588f7d233e3f140be8f55252611f43758fe90cca468c47b892910a62274943836ea33f36546c981f306461ab43d0822d0ea20a641f28356861b3a2c03180851fa60c347e292271efa467c2b285411fd60c2c492519f9d16018c9598fd3061a3f149138f7d1d16018c042868f03123d54901801b002201e479b919f238a43d48f25203823e018c0429203232a21740e588891e6e24048e291a32462481a913ce8b00c6021434783ef2506108e42e888908450c367e98e8b00c6021434783ef03e64a8c2a08425114a2274472892911fe248c40592271fd64a6c8d18fe90c62199c18687871fba3df4182852d00fe08ac15081891e6e3d54958d2072389489e74592a31fa6159491352a39fa63a2c0318d951b2602247be807f2562222440981891eaa047c8ca91c102ee0f4c0e583271e6e4714026827b036a481c06e852b0a464a8a8e2cf07238a4ade08480988847229c211518580fe07cc19791848f170a8c3c5525787ea021434791a323c6198492b8fe4a56b3a2c03192b390262224958c8a7010a441e347916a924b1a440f5822110ba22244808925220d482e952920aa1f744dc3608fdd0cca3fa417990faa54b07cc95252af81fa00b2956c5490849))) (q (q (ReplayFast.packedGroup 6 0x221e23680a284631b5438440b980160214358823101723df403980a30136012c23c481b808e1fde039809a8c831a3c46c90f5234502e60428fdf04623f84224868f07de002c35885490302061c2128f551fa6229402388e50146026c47f8479003a02e435d86651fd214dc8f940b9801608c47f081811eaa011c04d80711e6e02147ef868f07de11242a484251142247c40d88a511ca216c0c38fd307d602e40f5873b05720aec7f2828704fe088c7838157014e03da318c4390145167e33f910a846308c46ca8d9307d60d5c1ac82bf05720f4415c90a1057510760f5868f07de468c47b892910a622749438220880f0f448514231846210e4202c0a3001508c604280b91fa608f44848fdf0d1e478205cc0b90872002c7e28075010a3f7c21f9216825b23bc44340b99f8a02e40058f55008e03d603a809a817b0b340a540b980163f1403a81f3010a3f7c34780b911fa3fac05e88a511ca23fc49180f51fc2151c318823081eb3f1404289090d7607cc00580850e6a3f9c1519158817b002c47e8feb00ea02147ef868f07de10948e185411efa0c8420e40b9801601d47e9817f1efa053c7e9818d1fc224240bf8f7d001601d40428fdf0d1e0fbc7f5878b2342028c04d8fdd1e0e004c01780f50a821654212859f113e22941a3834d1256239444987f71246101c2028787025a190400780bd014e02e45408f37152a0abc0e581069213002c04286650cce3fa48e88fdc8b3f02147ef868f07de002c8d188f911ee24ac4948893113a10942a0859b0b3e14242398fdd0082101a47ec07501192176444885c8dd708f437548d983d60fbc429889d044248d421248a3891a12fa42cc489097d20ae8ab86be8f17012c23991408f031b5484346318642476a118c2310d523f9c39a87cf0d7618c43c047858e6a1aea20ec00b05c305dc00a809a85671a9436a865e8377010489b86d123a906e611e917102c3455c360414f83e60cbc86a40f5801601cc04d8015003246847838041010a199c1f78d951b2605cc0bb83d3039e0c9c07a889f1256224c20284070926128c28485111fca3fa433e92450cae1b6436b915f071617443e0862b037617f207ac1f30f16149411786a91fcd02be8ef86be811f477435f40898b8e15ea005c0851d1602241238fd30016018c9538fde80173a2c0428089048e3f4c6c98d95047e3f1400580830d5e06dc1f292a51efa05f49378f54801702147458089047e3f140f982471fa63f7c1f7868f089a02bc2a084251142247c40d81b91eaa002c7f0818501223df4190807f219a072c11581c11e6e0a1c07a400b810a3a2c044823f1f8a07cc1238fd3029e3a2c0428089048e3f4c0dc8f551fbe1a3c1f7844d015e150421288a511ca248c47f889f1256244c449823f1f8a023c94283eb10b23fac005801d002247d40a58fe9059a19943a3875d0d761f843c0400b83723d5474580850112091c7e9823f1f8a0fac0488fdf0d1e0fbc22680af0a82109445189091056228448f881b114a239449182b31e6e0b8414380f301ea002c05381571e0e06d40b042e19d16021404482471fa608fc7e283eb10b23fac0f9822f04561aa418287851fcd0ace15082b883733a2c0428089047e3f140f982471fa610740a7d2031ef902be0428e8b1fbe1134044823f1f8a07cc1238fd3015e0c8403f822b0f16228448f881b010a3a2c044823f1f8a01fc0f982471fa60c8411582a11e6e0a7c1438d951b2605d40bb81c10046005409280f505320424783827b03720372057ce8b1efa491c0428e8b011208fc7e280af00f63cdc008801d1efa10747aa8fdf089a0fbc1238fd31b2a364c047809107d621647f591c3113e24ac4498815250a052c0a3814f05c206ac0da829905663c1c13180a7019521661918356902307cc19186ad045902be7be8e8b248e3f7c1f780851d16113404482471fa608fc7e2808d1fd6470c44f892b1126153420e8f5503e61ac46ca8d93011e024494283eb153211f402a814f015e08ac1a882e1053102be0428e8b011208fc7e28d931b2a091c7e9841d1eaa3f7c1f7844d011a3fac8e1889f1256224c04792850d6215340488a9908fa01540a781b70d520fd4322841f062a0c6c113838b015e1352078c15301e102be05781070c3a163e24484d0836f07cc118822f062a0a620a7c2eb036e053a20ec17d1d1502360f9923881133a2c042808d0872116422684611fba3f7c7f083f50112016c030805f1f8a3df435791b281133a2c042808d08b23f741fa84611fc211347ef84391b2a364c044852f00aa446420e86610c921934322867f0d063f947f4858f0a8215842b18feb1efa1a3487187470f0e2484484885911fa0dbc35e8fc50e5e020c9008fe68b1f42742cc408981123a2c042808d08b23f741fa84611fc211347ef84390b1e158c04092a5086e3f1434486a71fce204442e8889120248547f48665118f1cd435e481187ea020421b86a71fce07ac3448221043e0c14146921302e9163e9178e8a81133a2c042808d08b23f741fa84611fc211347ef84390b1e14bc02a841d0c8a02247be85632555163e8ff8e8a8adb24bc463408d9d16478c7e28061010a478c7e2869122ee0fdc88790fb0a8202347f08e8b24123d548fb8f7d0ad215bc2b680811fd6249418290cd23f63f7487688fd11fe242447288d91022) (ReplayFast.packedGroup 6 0x28c21c846d08ee418c84090770d1e3f92911c07120f648947bc92232102039c8059231209e010428688e300923fc433980a3087211bc913924b20c548c60258475013d488e911907b244a3de4492904f00e248be025809aa44b01c493a52238d121a44449900aa44342ec7f59076a43b439447c86c0a42f01c48d052158e6a420a7f2c0451fca3cb2909c49d14d9484683b904f2422199c34886c111f242ec7f591a11e5902f602192270406142405e521184723fc4905c0490135130e348823f043d12f625e85b90985434633392911fd50aa615486a921a13f4e1548fd2a16342c47f5452b8a564a22904c50924070b340a4519b80da466a0ddc0a7093a06ea900c2bf05f147fe356822ea3f716fc2e384d6846708cc8f151f78da21b128efc8890cce477a8fac8f90d7547ce2e285cf09a514de29b841ea3db1a3c33391e0a3d7193c38451e38c3a074a055c6dd015609828efc6d10d7547762c28cb6a3b71a7491f51d7893644fa480c90109e5475633b918aa3a317ac31651c5891212e28e1c3d50715470639f84f2a37318840ef51b78bda1f0a8d9c92f24f145de331873d0d7545c61798538a2db20a4419515f836a0522047d16b0e6e023a8acd1451b29455e3a090a2a27317ac25c41bb81e606ec20151378cca1b027f5c03d1fd544ce0ec8c50a25f19bc91351298fba47b421251218a5e49ea88cc7410d7d444e3a086c4a22318741e981d2801f003c079510f8096442e33c841aa2070afc17d50fb8d3e1b3287bc04b2375423e184908e815b02b406f50f5858204a2876c69f24b5003e8da800e98e3143463850eb80ea3f72480c8b31129200640089008d8b1b1431786c2a1d307ac18486eb047a058442a86330ff1439e33f8858a1c714dc84d50d780ee24d286ac7a10f360f4c861c61f03a53646308862c891b12340594d8f9b1e36442e850b9893a451a858c6d1214542ae8518667008223e485d9226a147199c35f509d8d4e10da847cd95210f47b47834feb893a44fa7efcfdf1b293fa633f841a9fcf16fc2e384d29fcb127401e8667216244fa7f0c0f3236e087a7efc8a710ba087a7eec2a31fa71aa4117492f8b6a24ba7e2c60f0ee93df63578436926b1a8421b492f8b72134a495c67d248924a685390ea85c301fc17049278d2246e248fc39b211d236602688d883731a440dc490f8d4a42e247ac07921cd23be03c90f691cb07cc86b48e380e2026a46fc69d0d9518d6035863491bb0fd48eb48db87de470a461c1e92221223e3d791328f931f2425641b1833a06c20e1c19f038507260cf81c88f7b1e9c3de420583d20812101c1e9040506ce0ce81b2835b06740d641af833a06ba200c3ed0801100e1f6840288130fb420441c7833e071a0e2c19f0389088e0f58222843b07ac10e442587de109210fc1eb043d1f563d487d4884f0fbc213488988aa23ba424c88f109120f6447883c904f223c413480191122002409c88910251ff647287fc914b239445248bb921e22ea457c90f115d218648788609047243c41148ad924e22b243dc92710f5217e493885e8ff724bc3fd48b7925e22da414c9351051047649a811c90ff24d443f48b3923e230a40ac92b1029121e49484868c8723d432145b391c616ca442c8df0b6520a646d85b28ff723742d944879166121a1b5c88506d50476414811c801f1fec00747fd8ffa003a400c801001d3d5632b870a8a4b01a42924f3780e64682783c06f244908ce0f982329d170fec8af4d9580de45b26c9c7af22412a66121913892470fd488c492187ea444a094c1a702511d563d9875484c307d413047d78f621f5a3edc7b10fb508be0f9822e845b07cc11641bf834606fa10ac1f10429084e0f88212841f07c4107421183e20842115c1f3045510661fa8418883f0fd420f46df8f6a1b7a3e3c7af0f8d1f163d787c48f871ebc3e1443787ee10da165c1f70595141e1fd8506841b07c410641d3834a074a3e5c7af0f95106e1fa841a882f0fd420b414f80fe053a489c61b251522663559258910f01fc91140e780f6039a429c3d5225110163d8912e8443020c86140b987ea43a2042c5f72155002e11080851fbe02e40378fc50016221c03980691e6e026c00982a105c307cc115816d020d08860428fdf017201a479b800b110e01cc0e5809b002a05ca042c00b110e02149528fd3044211b47f0818d1eaa01cc21486af23820fdc08f81f3008e00b424891950396248c26b42218016221c9528fd30d5e0fdc03984370ac63f840c689128377206444840859f8a02140dd823d1fa6002c20284691fba11b47f08439110e01cc6c98d9508520b844908f550442019c8818f368443021434881eb11de22641f591ea83770214005840508d23f742368fe108723f143488887037644dc7aa88f7023e24a442980850d2207ac005888700e610a417081730442072c0338f36924b11540dd492383e6002c44380732401058634881eb02c20882490c00b1036221a170c429060a002c443807305c1224e03a81f3054208ba443c00b12423f84449800b12423f847be806d110e3f7a490c00b124201d493b8f7c92433df47e289211fc206047aa800b00d602e403b927491c31cbc35d412d8b660dac09688e09243002c0358892922749fc7aa4909814e03ca477c04123a923660da8145113b008c06e48938172)) (q (ReplayFast.packedGroup 6 0x29b2292c6eb00063cb40459083013e3bcc83b810f14d6119c831848b8d2600c4087917287cf122c36f43178d421b2a079c2bf066903c633785112441000e83b809f1de60c5c81580032016039c7a3810d01e2495c04f8ef301ce3d1c02e808b210603cc82780370132202c8a2852520c6020c1f340f3813e3bcc48e81891ef1000e815808b2106027c77980610d2a42847a3810d051a087c42b91b501e6000c201845308ba0624827907b123a3de2850d0830d2a027c779902b011602a407890a1246e418c2359256a48b072c7dd5237a1061a5404f8ef300c2022c8b5908f114e3eec42e81cb00f2087c1438106a14302a404f8ef300c240ac85081cb246e01e40839063050e3f7a91bc09f1de6497492b50a1842e40ac7dd833706122db2078c09f1de6111c0789062862f0fac18b925920150c5e04f8ef320ee1bac15d82771fe200d404590831c8638fc2018f47015249547dd81cb00f20d5c1ac8107063a0c5c850489f8d42119c8df4887813e3bcc017803504223fc20dbc083036d100e34a8061021a0a3404c9161043d022e841809f1de6022c92290810dd6100c796804f1fe208dc120926088074914840802f0022027c7798887201608dc11d8ff12056015c029904f1ef244248319077093a365444f90bb07d6100c1ac851105e242128a6d14d04451b36350846b0d99442604f8ef302fa062c7dd925d20f5221e04f8ef301ce44247a3828700ba029c084923720c60f9e351809f1de6390c71f88871f76060c0be902b1ef20f9c0db4887813e3bcc443925d2056495e0c7907aa48b004404f8ef3047e091c122900b20563fc402b8053009e413c7bc8f2d08b24914831806324ae3eec190822b050e0a847a380a7021248da92bc09f02fa3bca922c09f1de6091c815823f20164a94140c17d1f7507a692b90848117420c1408f2d03d2022a375c09f1de603c4175d24520c507a604f80971de503c604f8ef324a2413c065c45320ed022e04f8ef30062390c71f808b0122032c84083e11fe207a411b8241201640ac35180e7110e3d1c7dd80a702fa06147bc907b123a0fac827835907da0bac0db808320c6149444f88a10ff246d407843e1813e3bcc7218e3f0cf6084c10883a724e23eec375900b047640ac13783e08dd701fc37543e1a4e23eec7218e3f05be0e2c1f0831d06ad49c604f8ef3030605f481582ef1ef1032e04f8ef3012200c47218e3f047e091c122900b20563fc4938801d010601fc03d90631f763d1c0be80a70a4a3de444f82ef102a08340a282630356032a938d271036e1914109821105be09bc14c838b063608aa938c27505d20832937c467083549b6357822ea4cf084c10882e904de0e2a140c09f1de60a047f88245046e09048409261a01640ac92cc8871f76495604f8ef31c8638fc0be92671ef1491e04f8ef3248b111c83b52398c42079a140c09f1de649148158281201608fc91c5245813e3bcc1239239a10209dc8ef42819c8638fc130c28104ee08448d386450c8e0b7c0db8299003608b4130831b071548d60be8f7885030ba41405231a2b2402a917c06d23d9488e3428212a43b012405051df8cf60842874d0e511f21afa54cc4fb24c5200e44d880304052406286922691270b3c815428185020832375c6a30cf6486c1178213080e0842318c6870425027e31886eb2016224c875809f09a90c663438210813f1bac80590eb210601d418c8f7912023cb4022809f08d211b4237904f20f6420483b868b0e6e477a480c6eb201643ac84183191ef2224c7a390770216028c234846d08de413c83d90811112127439b89008dd71bac83d863106323de454c908121d201cc918904f00821434051846f20ee418c6ca889f2176489c20186610ce612747f88f2d0092484613b8210a1d33eec18c8f790dd6060483d4a998dd641ec18c8f79153208e47f880490fee06047dd4a998d221bac83d863111263d1c03383191ef22a647f88049242240ac492904f0d0e084413b8f2d014e00e43fb8fbb023643a2908c8931e8e0c647bc86310dd62a647f880490d2241ec0338e431c7e02948428665124a058482783050d0e0844109827504de0b7c1c583e106ad2a663488067007e19a49088a99118640ac13186c111ee23c410f828705630fac15852118d224872375c63106323de4051847308da11dc827906320ee42040208d95113e42ec872913f1fd6124c79686eb02f147a61018ff08dd7098c13b8ff10472230a18cc6eb20c601dc18c907b08da49fa8cdc91d209d1bae02380f52016028c18c907b08e6413c23b908120ee224c7a380690d1e10e48b5889f21763fac79688a710ba011c93a80731f761bac815919b04723fc413b82ef0419466e03491ec8633011c18c87f71f750c6602380f520160c648318077013a10e4234846f2422420218cc04701ea402c4498f4700ca1a6c91183eb014610e48cd88a710ba0c648f48222a447061c8154fe588de027a449c071112648bc827489380e2026c449900b014610e47f2802f0092011c7f88f790ce608e4840847708de41ec831850d2443492c9134893a44640ac051843900e2039c44982a121021a24357822b242e418c1908f2d1f7601b48b59221113d488e7f292231fe24896038920aa447090c11a908101ce402a7f2c07124463f94827804b08e6027a7f2d22311c6) (ReplayFast.packedGroup 6 0x489c9048202817b032c04f8ef31e8e01740e6904f006e0c6c04c880d21ca42ec3a2863503063eec08f9131017a14247f8922705ee19bc84246358196027c7798f4700ba073482780370636026440588f1101a42ec3a2808b201605243b885091f7618d491344cb87d6498218dc8631e8d032e0e680cb209d07363a2808b2016027c7798f4700ba38f472080550636438c265907b123a42044508ff1006a0a2c0e68863813e4914779428b8cd200d4348805d101a202c87288f11186080c26187dd057a0e54144828b1106218c13548a18116402c3a2805521c6132c83d891d210214bc04f8ef31e8e1a1c1f086c324f6124c831843920ee365408688a121f322cc3a084f2a1c71d14045900b013e3bcc11b823b047e3fc481592372101132e3a28f47013e3bcc871908120ee04348cd84caa1c7027c7798f4708c24914265c4cb06363cb43a28055013e3bcc7a3805d013206140c780351f7640ac90a8ff08a67036c0a444cb8116402c04f8ef31e8e0174405833911e223fc26590810d22118429987dd241e43e481544cb9016451418d8f2d0e8a0154045900b0006390c71f867920ee466c6ca906308ce49bc93d84b109960c32299c33911fe022c805809f1de61a4423086c086371d1402a808b20163d1c04f8ef30636420411f86910a66438c8428665240641ec230805f251a1b02901c31b21021d1402a853321c64214332808b2016027c779823f1e8e0424053803100ba14bc93d84190d0e124c7f89203101a0732901c09f1de600c440a90e5019a080c0d592028a67022c805809f1de60c6c84086911e8e08fc21c805f101623c402e87dd067223fc87c8533205543e6045900b0d22027c779823f0e8a01541848fbb0d82047c33486651fe2421417b90f88a67022c805809f1de63d1c18d90810d2208fc02f833911fe483c360431b9e8e027c779810900621d1402a808b2016247483d853320c61a6c2259173046e0c6a299c6790e8a015493784890e8a19e402a846724f614cc93780b5097d1d1604f8ef31ef21d1437551578066115c4805119809e08423a2cf79013e3bcc7a392450e89221e92591468e8b1d14840808b20161a4404f8ef3047e00cc7a3805d110e026419c88ff20ee455c8279119241f198433486651fe2421402b928aa2131a1c94241cd839a02623a2c09f1de64424831808b20164a9c7f8823700663d1c02e9247251248cc4059145101a42ec045900b0e8a36548314745a41e1d1483d520f813e3bcc019920f0cc219e495052a780064a8e33d9148a5432404827529d80a648da94dc509244d02f633980bca5330e2c949c74d05954a4630d87da83d31984343868503d2413a933c0530d0a0bdc109518d91a2153a890c05108311b0e232912087c31a1c02b841e86370f847f843158cd24632045c08b00060a8c354822d0d86000c15186a9045e0044116809f1de6390c71f920f2102091c122902b1fe20c6c18a9266a41f4524001408b80060a8c354808b210208b48a4908380061b0e323872d04c3186c057408b9e8e027c779808b039a027c779805d00be3cb41308ff1006a4a22130c00305461aa404f8ef31c8638fc027822f04c201fc81581831f75022e04f8ef31e8e017404540af87aa1f6a045c09f1de6202c8a2800305461aa4117808320c61134883405f8062017495b40038006420484180af00be0ce447f920f2106000c840868b01161b0a057c73720ed017e02f8fbb241e02bc796908300064204345808b013e3bcc948805b00c20174031900b1e8e418c83b87372162413c94c907b03964a4a94cc56308ca3df2949c09f1de6062c0c78f7920560c848665291a41e027c77980af1e5a00c40458099021e41da02fc09f1de6017c7f8818324e240ac947c3eb06b14a2e1788212a50b015c93d405f80064204841808b241e19a404f8ef3015e3cb402f907724ef00c4345810f0e6e46368c68098a41f000c8408887813e0734779455d8aba155c2e840af8006420404f8ef3015e073622f9076815f000c84081cd1fe219a4841868b0116221c057833911fe483a443c09f1de6016c02f806100ba3eec8058f4703960a848c440af910e022c04f8ef30132000c84081cd1fe219a444380af20c6420c345808b013e3bcc83b8737021a1afc7a388f911ee01f487288f11186080c13182cd11b23de40be818905ea3eec8159189254a4a120e6c8870116027c77981cd1e8e017493b928981324916086907685eb027c779817d2489073602780af20c60fdc0f8807d015200b40e68f79013e3bcc7218e3f04ee461c8cc85f9099a049c14041cd9c8638fc13b81b52492236417a82e324e20e2c7dd83e3039a077293bc04f067223fc93b5287851a130a443c09f1de600d401b8ff1209e1a1c13b8886a4c3063c8155215836a047c1778144815f027c77980632106000c840868b01164984028904f0cce02bc001921521014a1614384c3201549de841800321021a2c04582770422198436052738a5e248a930d077013e3bcc031908300064204045808f0cc219a49088ff0811f1a2c047525980aa438a8cdc09f1de61174229919b20f5133626384cca4af06d48cc52559166203a065c09f01963bca91bc67b24430bbc10950a18ce6451a375c1892055149633990b8800741dc292904f013e3bcc0018f2d01161a4e087849d097a)))) (q (q (q (ReplayFast.packedGroup 6 0x32453d52b583e2012401652b39bda4ac46ec842324c23912958cd9d1bb24a746b14635a176439431a52ad8cea1c3432786c6a557426410f42f780a60bda954ccf3087e33b2953d2a708b2117c6ef52a799ee11446764a79819229e2951c5cf0b8a1342950c6d522c545c60d381a30b7a172c0a3917102894a360d381a50ac605ca944c68d0d8148660d381a924314a162868b88a50730c43f28c32a4e3216c45284269b1b363402b804b19c5363667680491b193476938849f09363472938cd230946377a937c1590389223e2f983ab111d4986178820ea48f03240d952458f6a48ee36d85d0a46f176c261523582ca05ac01652318c061ea40ce85db0ff542162bb857b09f6168217bc2f7210948563b187670cbd483e0488118a41318043018c5ea40719443228772a3d3176c8cd51e78d06496493d826d81ae06fa134c26d06be09a2044c6150112136a8cdc39b018206ca8aad03b1daa1104829512f8876114c754512d8aba134a894c3b10f8d438e27c85830a2d224e2fd8892a1af0e4445050919d223fbc11f8fcaa10b1a1410a44958b5e125428a50838dc242f2840c61120f70f6486c50778bda42f2831c6ad045904a62818128a09f0e9485e502b80f608aa805c8991efa0cca7f8c87b05b13f4e30b91229f7712440594f798d0208427a3c65123cd3cb63a785069de71d440784e4390ee0a52720c61b224538f6340820e963b1ea43d38c8c90ef211c43b48d98d0a1a043e548a184a209aa449c3b12179221e21a84d490f319f491d48638daa19f438446eb8bda0ebc30883d5217a1f6c86c86fd0dd520be33f927a8ee30ebc2f687c68e8b1aa411646eb8d4a4472349c83d11991906218865e86d70af410c836b10ea0a42299c6a50f35132e3bf8cb6898704c40d8441d8b5612aa18ec6f316390c6e29085d085eb0af444142df85be129a175c2ab03210b7e45d883885631a1410742ab904a20ba106c05304190aa633d820e843b031407781c9225a07a64118844837b11bc86b414d809a05340d181bd0ba107463b9876d057e4a0a096c4f9025903c609082ca817b14cc10a409f80f60aa2045c669006a203440590e511e2230c10184c3072a09443488061098602f43ee40038116000c267809e817b0af41de829510ea0daa04fc09f1de603c47f880350006022c05e9063043a07440f4884b0402080c13182cd20ee043c79688d9054e3de4158889283d307a483141d183a2418a10ec21d0006022c04f8ef301e23fc43398669209e4204238907b054e132c15c41d181e23fc4001808b039a402c34d81d1013e3bcc01a8061017a455210ec21d210241dc001869d01160734805869b03a2027c77980f11fe200d405e86cb1702198433c904f22e6139c44342818c221f6a10ed07703a202f43a08b8083d310740e8c08b0006133c923906281e3022c001809f1de603c426782ea81e3000c04580f1099e418a078c21d0006022c0e6900b013e3bcc7218e3f03d2420433d831b1ef200cc320828105563eec34982df05e20ba484280f104220bd4211904f07ea45d41c581d1063a05c217ac09f1de61a6c03080bd0116224447891451e0e1094182854105ea05ea078c09f1de600cc02b80f1209d1a4e0f490810cf6084c02b804f1e5a413c05e809f1de61a4c83b42ab813e3bcc18d92348503190404f8ef306363de40f490810cf6000c34e808b043a07c47218e3f002a084c16f82f105d20a040158023024e1d5432f86dd07160aac0e881068c83027c779831b0dd63de2211c511225d0c6e0f490810006087404581cd2016014c91b831b023e1a6c04f8ef300c202f404581cb241a43342a0830522511076001808b039a48c20f4c00301160734805869b013e3bcc03080bd03d249c47dd841d1e0e087c182828711e91076001808b039a424480541e9811610747dd86411ef20bd47dd800301160734805869b013e3bcc03080bd03d2084c21191b083d3027c7798033249607a2320c21d013e3bcc001808b039a402c03080bd00a6047c10986610c81107604f8ef30006022c0e6900b00c202f40be8f7900a6107210ec09f1de6000c04581cd2016018405e801100fa01e48318fbb043a42042269271083b084c330841c8637000c04581cd20163eec05e908f2055087604580791f76004433d9271042502f60458003013e3bcc0e6900b046e02f47f841cd80f63f4a05ec003013e3bcc11f92a32101022e04f8ef30116402c3a280bd046e438c0298ff08197220c43c82da817b02f4065809f1de63d1c02e81cd209e00dc18d8099101623c4045900b043a1f7418287712102199c43183eb06a5218e05e80cb013e3bcc7a3805d039a413c01b831b013220348728745059a0bbc8f447718116402c04f8ef31e8e017406581cd209e00dc18d8099101623c410e87dd060a02f440690e50e8a4a747f883550ce60b34101421d817a032c04f8ef31e8e01740e6904f006e0c6c04c880d21ca1d14045900b0c5e1a44840929d1fe2080c1668355013e3bcc0e6904f006e032c7a3805d06360264045900b0d224204344880b11e20c1410e828721061b2205ed02b017a032c04f8ef31e8e01740e6904f006e0c6c04c880d102a1d140d581b51e5a029c066849d20ed02f6065809f1de63d1c02e81cd209e00dc18d8099101a439485d8745017a014c7f886730c6b) (ReplayFast.packedGroup 6 0x2ec6a185250b9e17144f386cb8d9611ac2694d439a86338c672823519d126760d181a91339057642685cf0b8a05746384d059b7a08dc6ce4c719a0a31c46804cd58ffe3f8a53dca7b19a9350e6a182410476361a6a1cda5046e3622696cdd1048a36224f3c24713cd34166828db5046e3662682c23f048a361a66acdd1047e3692638cce50472338a53dc247047636d2528c243048e338a4f3cd0104823662365c6a30d95267613f80dc91371a041418210909b213403981a7034617142de81a502e6028c0ef85950c59213605d889b008e2674426489b9136267618188df834617142de81a50c5a077a44dc0bb1136012446f899d1ba2366411a8db4933b2674121823d1b0d26766c482391b49237e87588df133a35ac6a88181258e37324ced0eb0092090c6a592c7031a365a46fcd771ab605fc6e8489b8176213644d8dd1109a366411a80f51b69226e05d884d1136090c11c80f51b49226e6c4823d01ea361a426c0490649203e33a870c901b19d418b480b86e616f4387870d0cfa1f1a317c1a70352196432d802c870b01c4960432584f23de2045c08b1c190c5619281708613011c0a3428b8d0a4a2a100c0cd102e203a0cdd0990401022e2e785c5070a134c317808b1a5a01440cd84692375066e0458d2d0c5e01441fa83851a860c246cd8cd50336341401a810d00ba203440588131b720c5404c828b24a238aa409c1a7035207cc041802c901b0e148f9480b870a0c246cd85cf0b8a08dc6dc80830ff118be2de85cf097237a41c28d430612366c0458d2d0b8a0dbc8be826300220114682810d08a6017431782371b721fe67ee84d68c5f19cc021884d04010e161848d9b011634b42e785bd035206941b782630c5e01f41c281071bd212e414382a70542010c339917d1c6a36e402286951a0a08dc03092ab040118be1848d9b084a01c4682807b1b7208dc6fe842500e2341422380791af6068c0d2908f238e3752212c5cf0b8a06a40d28107054e13421c2c08b1a5a01441fa83091b36069c0d481a500fa041c0169219054e0a8471a8db9249e38ac11c873713390dbe2e781a30b7a06a407180dd00a212e2184c08b1a5a013c0d181a904ee03720aec07b06dd022e1848d431136022c2928db8811718bc682808b0476375405dc3eb2585022e045862f1a0a043c1848d430b9e16f405a84bf034e06a405d90ef242637a205dc03100c20264405914511e220340f585cf0b7a02d425f81a3034a01f403c8dfd1af60fbc34d8f07084a057c0ae8b25157a02ec3fc408b8c5e3414018810f061233540cd8d9b070a38ac22f82450cd2204c6dc806124ee022c04c48138612350c292c2a100f63f7496443858612350c1c280e71b710e166cd85251bd2226c1c280b506e60a143178d05046e204a44dc62f062b0c5468248138c5e34140308031021e173c2de80b5097e068c04c880b228a29442338d951bf914963178d050062043c1848d4308a6149444d80e7102636e40308237013118be1848d430b9e16f405a84bf0b8a01c496782a7054238d46dc84d107ee18bc6f4849d11be366c53d8e2b0606387c2278fe51c3e18bc6f485bd0b96011c6af89e70a7631c253dc6950e6e114411c90b093cf011c6af862f1bd216f42e5846f08da38ac70f853b04724a1246fc1a703524ad2184c3091a0a03a42e785bd016a12fc1c281a706e617140d484d309ae0fdc03b862f1bd2127453d89e711be00b4024828494f7173c2de80b5097e0c2468285c501d2134c3178de9093a042c21c846f1c563fac87c889491bf173c2de80b5097e0c2468285c501d2134c3178de9093a01dc1fb84d70216069c1b981a30702172c0d489e7005a011c0248d5f1b3629ec71588df0cee38e4180853f05aa144460b4a7b88a229424f3c64d13ce237c2288e2a8c5f01dc0258a7b08d2193420d436f8106134a184c30901d2173c2e284d701d2173c2e282a32112134a184c03100ba042c05385cf0b7a02d425f8db903d618bc6bd830904764b4411b8dd51b364a7433d8d5f25aa046c00783ef07da37f496b8de886130c5402f916106110c56223845f08a637f471592511bd10c26053810b00ba36e47f08e350c5e35ec018805f101a202c85d91451b2a37f4184836f1c7e38aa184c0310b9e16f405a84bf0612375471f8e2b1fd637a496b8d9b0e820c5296bc5bd0b9602e402b868707c2119485cd28b04260bbc29e4e3f8d4e493c3648de90cc242e2317cdb90062017496b92db00be203440590bb228a36546fe862f11e21f7418292d88c5f18bc34886991c5638fc44c8467217237a296dc44708be11746fe8e2b24ba387a96cc80b228a069c0d28d951bfa02040b84fe1851a1a547f052d79b7203a42e785c525a208dc6cd867b2292135a96ac28d229238d218ac23708be1a4418a52d38c160722968cdb9047e38aa967c1a9034a01c408352cd8d5610da965c663047e1afa964c5cf0b8a422426852c78b9e171405192c588da1342936c15f0efe360a844c08324d934ee8448a569a2b345469d8109021633da69dccd7021a348a68accdb1a2a043c69d52c3834606940ee52c180ee134a245c44709154afe8ed84d0a57b33cc2228cf6a577126441452b9834606940ef46cb8cea1b2a68cc15701823462874c66921d14ade1fb84d094f7069c0d483f5009600b2528ca9714a2)) (q (ReplayFast.packedGroup 6 0x338c68690ef23fa33dc22d8cfc8073053421c89171a02046c684868b011a173c2e280391a1a33dc222845b0e6e33cc67e91fd086e15842b184d71a22338435e89171a02023447b88f1239a1494672403987fa046c68489171a02023401c8d8d1016439447c8cf70d161cdc35e4039829a10e4045859f19ae0fd448b8d0102363424345808d257a20bc67b845b0e6e33f42978cdd007205ec66e881319ca1d5c0d38373070206a4671830105aa26e4101802d1096016c03e88f10505053648b8d0102363424345808d0116069c0d181a919ee1cdc48480e51a1a199435f88f911f64394459814d19da0fd433f821f19c60bdc405802d0c5e25bc4d3870d092612dc66b80c109e50bde39b868b0d7e23dc478801100b6023c679881300fa3394141d1c919b5087e0bd808a829b245c680808d0e6e1a2c33286bf11f242ec04586352162338c66b821f0505039648b8d011a121a2c67b87371212023442b8ced0cce42c48518cd711f242ec87280e519c6010c94d814c81cb068c0d482f7009e33740728041092644fa0a6c9171a02199c04683890b9e069c2e285cb0086489c10182cd029a04d466e485790ae245c6808d0919ee1cdc44d88c29213245c680808d011609e401d90e919c5230e29681a324b22bec63b813319b9226e2e785c508ca134242bcd09122e340467b87370b8a16f467e862d0c4a32fa10fc02f00a6087a405c02f00aa080c16a8cdc8c6b010c44d8cdd034618d2400c0812519087e2118cdc8237245c680811b1a221a3404586d5011a17141bd87db0e5a0a1c15182a719ca336c033821f10ae23c48da88f7100210e44848cda9003245c680808d1185046e04586d5122e340404683730b8a16f408d843910020fdc405867f08ca33f467b862d0e8218943628a1911f24474872803b0e15202e400811b122e340467684830ac233dc21c808b0daa06943a0880b0d2233948f28ce1196e05645a6480b922e34043a08667011a022c85886bf19ae23e413f90bb1016124c18a802f133920ae415821e8077245c680808d0116098c13f803a900333cc08d8439100233946ca89171a0210e404688a511fe230e8898cf6807709e466b8ce30076230a400c08b0daa046c21c8cf310021cb44ca81f30daa0dcc2e285bd07ea19fc8b1911d0f1e1c2404f87749003023414382a30ff2339208dc9171a0233dc4f38cf7122e34043a08a4d0116023495392bd08b6167c44c84cf19fa335c6708cdb0ac2029c032909d0022020c8fe86c319ca343466e81eb0d22199401c811b0d7a28b44004909a54e167c4844a4d99ee245c680808b0cfe4a9c4f3c741190d265667989171a02023467692a90cce468c47b915919ca47949178ce0922f022c8ed92a30d42245a4c9c08b009a267248bd23f0115242668a890919ad24060d381a9132a264c0164283834606a414180dc913f01c426947f980de1fe244dc42305aa200a44bc02122dd21362e2837b21b11fe634d8fde8f0b04d40998a4c8e3b04c40d6450f8b8a0dec3ed43158cce451a0aec04f1135023604585cf0b8a0dec2de85cb0d96023433a815d0e3a476418a87150fbe143c3c286c90d4215c4426837b0b8a1c543ef8dc30ff236aa426c2371b1e36843fcc5470f9e32f23c2cdb1046e365a34cc7c70e15143e33a8279064a05ec027923f0c9e450c3864315a3b61c740ae86750d9636f46828e231c8e08dc11d832504f205ec6ec92b1005e083c6f69261059a115c72292b30e8e33520aec675248221340ae8ce119ca1b2c67e86750b8a0dec1c085cb231615d419d8d11061e152c620415d909a33940ae83151a8614360298324862b1b2c33a81a70b8a172c0d2918b0a1a0c548b8801102e644f42b84315860a213433a918b1a221a6494e8ce319fa069c0d18055062a051c0a28d0d0a120b3433887470ebe244448d878724a2151c679450d8b8a172c0d290cd02ea02042b8415d909a1b2c67e867506e617141bd85bd0702172c66e815d02f6338c8c583150602343429e850f05aa30743ed87c718461f8461043158b9e171444f92be82f7015c192415d909a33743658cfd0b7a172c29d8ced0a1a213467e86750b8a0dec2e5918b1a221b248ed86a11a121f7c67985710a8e1f3c654408d81161b2c42681a7034a1e140ae81f90d020c9413c805324c20044017820f059a02340bd8d8d1a0233f466e8d0d0cce11544808897122e06047f18ce10e8e0c54688417b82f61fe40c58d5a8ff308fc0c58d4e82f7386411f8db0811b022c0ae868104f2083c166878524c21b2c192805700a60044426817b011a1fe44f38d771ada351c6ba8d831b02199c8ab850d0e8e49f24f3c18502fa35623fcccfd19ba0604670415d909a173c2e28c710a4a05743fc417b834e17142e581a500fe053c19092a50ae205ea3c2c84d0f0a222644489e71a5922266748a511a011e164268a7b0d9607e4192805300223f745318d8d19ba34246808cfd0cce22243458455217623e43c24a6394c638640c78dd094c7091c6a8818b1b991b2e42685cf0b7a02ec3658681064a09e402780570976298c53d85251a7d298e531880e94f729ec6808ce5047a33a269fc5cf0d960c9400885c50ff134de69f82471a6d1b2e05d884d0b9e17146a185251a9633a452886cb1a01352e42680bb1a8614942e785c51a961b2c6964d4b909a) (ReplayFast.packedGroup 6 0x14d660183a71e720afc29a8cc503be068c1988151066631943d88797071623bc127826f05f246540408b4901de0f0c0e1884510ea0a5438a84d49e7314d45cf8c4518060d1c10c8b4901de3ce447a81571f05486603892110135484e36491490d3e1f62908c013020d474638a8e40980f1a6484581109803301c6005113a226310a79bd1d1173914d68da8cc5034a3cdc15f833102da07540e78c65074e0afc83b8333198a1ec43ca878f215a0e2c13782f905f604ac3ab92110eda197c29a90a6a4231dac65a8b151956179c4ce920d8d26438a8f6c7e11451479e32486c89e6f3cdc6014c078fc2301a175c39d05d6427a79bcf371889478627681169e6f3cdc8c58b9ea3b321fc419518b8122462a79bcb9f236a331479b8c44a2271f846244f37843206941d383471b4e3194856861f23b2444c03987f71e6e0b0c93a8019040e34b4159867d05fd47660d283a70f62187c4058369215a01c404d91a124ea00641038d2d05fe19f43a482b2a3a31f845d15113874e01cc04d820722254736115902b00fe478a8dacd9518c5462e10c83471d2d461638a90d8a2fb17141c551718e8a418c3ec516f8036037a8b5c4390d8145868d887f6a14b160c852515982ae0c4a6c6c5f51b19455e03891e2a287182c893408980fe022289ec011045544a6048809316fd444e02382f89b2b3654662409f8c3e0f6c04f50cda19a311a887c835035943e61d58207064a0b943e250f18fd232fa1afc35f07bd34b61d38d2d05f1221e394802d01fe221a649c4e7192543be7068572a1d31aac26d50e7885211ea5cccb9916c12396853911c813f239404f8d8ea1af030c84650d1872612ca866cba104323012861cb150966326285bcb6101de2c9a858c42909a942a626a9281055942862db85c7098142560fb8e1ea11f128c80750778f6a096c1c54dcd8c16373270cc0db1c313f9630d90d89fc742a44224fe1901221aa722ce451779388e0808e2297332c9c6b68b989fbf0f0c0e440ff82064aba07cc0ff01f109b609f826c9adb03bc1e18d6c9efb435c723c8691071391669f8aee9c7f42dc37c4e3990de20ca71ac13b027e00b2205c5f1081538ae28890aa9c4703ec01648e5a30a239403d8368813f027c472807f03a50dc61bf837105f503e607c802c8eab0b0c3aa4cd599aa108a50ec2fb05fa014c1084a199432287432f46df891e1b7a70fc2c1005938662fc81be9af71e546bd4e0d8b8e13426fec5bd0b9e0dbc25f4ded809e477a6f4c04f23313756161838a9b9b03bc0e44dc3980603bc5a44dbd8c9219143d04db987f24ada6dac091173d36c604d847c9b5742541ef4da180a2107a6cec74f0cbd366e30d87d69b3301c41b44d9780ea08aa205c40b097136563f78cbe9b1f187c1ed87de9b1b050c0df4d878e4e197a6bdc78f0cbd35d612d83e69adb18240e44d5f81de18ba6acc72107cd35461e9838a9a9f013c9084d4b82be18240e34d478b8e12e269fc5e7233534b61bf828485c70b8c14247598eb223ca688c28504ae0ae2682c29510de222a67ec61509ad3396062920e99c710a42bb421d8786087205ec04d0179338621d929e90af183c42b4039888a00e22d3c691259512562d38494836f1abc0db408f888a023a66ec44521a1330e21f91ec92df1a0c4b7490989122422409c60110250bde34582f68ce3199494440e58ce20392654c60924dd130e1cb84c298ef01e490641a180c24a1a08ec1a10239121e1f8848698e30e6c4dc4c238c1e432a610c60f23a11a661ce8698983b17ac42c4b378086428257dc68524c1108e020842295e301cc8ca46c380aa1b0a46dc06d11b5245e30e891682430b9c09043158d060c5218cc0570631298e1d2907694a317ec8944a4d88ea443a4f3c0831ef90ace1e7912305661f6a4dcc5e5248d269e2f28835248d05060a081be933b177c099839d036102be30880ae932b0e441ef496f882e17e48f344b38bca12ca48bc3d7020a074a2b3c6ab0ace10da484d0e7097523860b691109187330c0e3489b839207a408b485789ae16e431648558c1205640e348138afe4292405c61f07b61f6a34cc5e7036518d627381148c5f055c0e145378bca030c08a881d103e424c45b841d039112be25784d6861b0154186882e8a4b1c1c6c944f38c420792259c0c3036512be8c4807d09a10da61ed90c2860f0da41da83df060e0a3a21ac4af09661742090c12125250c5602a853685ef198c4704283808619cc913421f8be2122454c420f80e643c20a6c15902b62cda072c2d5040500e6037808e805f245c680808d00721a240178cf301ca016c95e91e1122e340404586670cd233b40bd8ce281cb00bc679814d0072486434489171a02023467b844501c90536037806919ca149466d40e5a2d647b44528d8d11fe19a48d1403ba1760c52017c039086a00e4017928d19fa1a9c6848689122e340467b873708b6242401c86a719ee245c680802f251a33f422d80e50c9e191404583730b7a1a62017c039243200bc3538d0906f61aac68886af19ca193c32289171a02023404581a30702338419d830f239a215485d90e500761c342498cf70e6e44fc5788ced1b1a015420986690406337409c8c3a8073245c680814d00724a9a08dc08b04f21a041b983810a1a0bf41074039829a10e448b8d01034e06a401c86690cca))) (q (q (ReplayFast.packedGroup 6 0x1efe898918e89b70eac00c921505870bf402982fa858306d488c40e1a5520f2c8be83ab012a223c26d837f01c21f1c52887c50b6a16e42fb81df01c62b6c08290f924fa1efc36a9285101e393a070c4db05820b0c1bf92a9079645f41d587af257242b43b382e7132617ec0ea8893037e0384136927d145242a4151890d0e4600844e0899b234205c40488e609453288c07f40e1812a1c340bc864f0f3a038490d817124fa31146da8e6081c3006c00880e093270254965917d09b60b9c44789930f7f49f43df4993a2fa4aa41e583ab09b60b0c3b381df06fe1ebc95c90ad012a041492447bfa5123bea26dd17d0756025426d8a1d0f89136e95483cb22fa0eac95c87af071609743c490ad012a136c2fd81d511261b84495899304da06fc095813b188a2d248be92a90f7e28a4443c88724291efe5cf914302ae210c418928a89b74aa41e5917d07564ae43d7838b05360a743c4888f03be3c543df892b122e187424484db0ba215a44944f15a4fa45f41d580951b26038c56d8f151e261cc465f52e7804e006406e52e58c160f1c0e34f0587561da42f987ca901f1c3440786811e223c141228b9ea493492485480190e454b4e1e392d2a493466406e90a9004e1c8a4c9d1192492264c1c552e3a31e012417c4b3788722cda93ed27d173d43e687c82aca5c3343c3db8d06891b0974069848ca5bf0ed41ef517d998a45f495452dd83d2070a96dc6570c9e1e8296cc83110854b5e33e870aa5ab123c54c52d18c2e1f7a967c3a91b1a050c88c518f85f2463c1084dd58c16226a3eac77f0fa91e263da87888e471c8c394865e979b193c385416982d2058c0164b018f66375256dcb0115b6030c5e652cb97b6030458a52c981222dc2963d0ad258317ec0d188931a5a1b5420252bf8bee364c37d8d2c96030304580426d8bf20ea413652bda4ea46840df52b78a0617425a5c42908f921de5a5887716914ad642192b390620652320c4d709aa123c3205119a31e446417c518f85f21a1417e4e9fa31e04626e6c1cf1251354615f8d5090ef03bc6638e9f10ee373283dc6090b0641ea958c5e30dda1ef250ec2fb0d022872957c84310620642721c7151c854aae0f48110a553025415a52a79c8e09aa952c16d1f054a7e03c8170a53701448cc528d8c32074a945c34701220642631d28b18c546168c4801123313a7e6638cbf078a1c6414a4c498c3205b40e94bdf877a0f1462445ff8786424c43781c9052a17fc8c24b1996321f845894bd997be1f845ec4cdb907a336a5a5c3c3078a2d2a74bcbdd01822c5a742ce971d0a090c74f453b8b9216ec29d5287818249de41c926f90d209a272ec10f1cb9027e41983c52126373204ac09524de17ec0d1809f0f5e0e9c93b86fd250e07941ed90ad1a594a1e943928ba1e2331a943c09f18c549de04a889324dd0cd634e8334a4df027c0f348c38c12230a923c71f248d45fe845811885570aac0cc4d978bc2365a8b7d189002245fa8abd1a1008a45ba87cd28109b543a648288fa9b3317841c98d97826606c2114cfbb0e5200b411482ac9a5b1ebc40584050c3e1a94472409f87d6027a179c2f3037d2e8e3fb915701350ace09990e2813f0abc5cf8095174648bc44783a7079e1ebc93781a503aa202c856809f057e41dc9438d7b003200ac0a3409f879e0e9c0ea922f24261ebc0d290ad111e027c93e80911b2e0b0c87c927703aa187c6cc92852342026c69680190565365e1d3838b250e09bc942927697472e7c93783cd034a02543d783a703aa365c15f838b04de09cc17d904f0ec616d42dc82bf074e069483b90e921122e8c93081cb09b543a615f83331f06072c0b6890f21d21e6a6cbc095111e300c6cb91cd231631126cbd27d1b2e4a1462282191eae4a26655813316294a1e1d3838b04de0be2942d275008e00740a3527d868e311293bce871d5e08e474b526f812a1ebc1d3852507c6077c0d185fb14a2224c37e827f12560b9c0df52618d521cb2927c61b21b21f6c38f8d7aa48f1c9490a522f874e1d9c38187c4a3e3006c11551e78d3e479c3ce453789ce14da85bc0c3035d427e1ce84b29cb7396c4214d95873a427a04acd9518c60f8c04a507b89f2230a630c61720f5025604a90c5216e31828bed0c518c943be21f8ec6a16f0abc04a4f83857e0cc2730ceb71cee0c3c74b4e5b9062065a6ccc0731b3134de27384aa99b724cc3de4b479c46478a29ac5b909b511fe1d38d36866b1a7c3ef432f885208be30a84d0812b08bc04a834f236908be8f88094842f18548774095998a0e9c8da853503e642245a382bf042e3e0c19783350d5a08bc010807b00ea319404a8d372425025604a8dc319b5025642987b1057e0e9c83b838b1af609bc1b886830ed6370c72d80951902166c23f4e5b9cb639741218e609a6f082433b82fa99b734dc66d432f998a14d45a3807f065e3f748868c649f0714d47c18b989747069415f83a7066a1ab4117807b03a6170c30c838b04de496c1b84b9998ca3312593c6ad00f608ba10bc2bf042e0e9c5b08b9d245e42dc59383c30fc22e8c3d888531732211443a8297051e1c54127917d224548be5ce87e117463e0e40584051e73053c0e68368968f14d4662874520c6365c8158f83245e1f646008b4701de3ce2917c7d91e6d3e0e8e685349e73444c04883471cb9) (ReplayFast.packedGroup 6 0x14de05f80b7065607548da432b87b6068c3d883b1258d0b6619582d88a4b488c10986810f8902fe0f383eb017d0b76011801d020d032e8538d9d0ba102fe16e80b7017e09d413c81e7012a0f3c065904f0f8a16d42f986850f461f6a05fc0bf03bd0d061e180ef0a6d02fe05b880b080a3ce40f380b7173e025416e80cb132617cc1a081490a6a149405f8ae90266306a292cf571ec208e47a943c5856238f43e143c1834a1ec485692be86830f3c1d292130cee19d43e242d9824a0b6216ec0b7218a0ad216cc75105950a5e1d68e188323064496c81c2816f331c04a80b7185105062fa83ad01aa0502126c0c322fe12ca124c07f219d02de65f80b718c5088e11c8ed482ab0f043ea40b7816e05545cc82af016e0e842928c9909ce300c1e281d51b6a2d246e18dd482ab02dc1d08b990a4a2c5464c83970186139c2598839104636d408c40bf826221ca05bc0950c6230a45cc88930dc229443ab85fb0f5e318c1d18b9f034632fc5ed839503f6219c1e580b7188a0af41a082d910fa21a41348267016a093c56d81be816f0c1414381fb072a288450f83a3012a14d46da829703aa02d405f80b7169206fc1e3860b02560b74404887d02aa054c43087fd0492093442d86b30445219e5ed8c0303aa094443b485fa4ea011c00e814a90134abc0e34297852e09a4433886b10be20241268741241d0a5e39d873f049a0a5c9074631812a30a45cc8c63173e32fc58a92cb17b60e5c0fd86312186326441c86f124dd18c61cb83a51b261b8431882688197032c5cf4b698346087a5b0c27f056d2d6e2fa8a9896331aac8a54b1789c20462589c84311021ef615e834322b10e661cc87bc96170d0c16d4aef81aa06fa571c18303852b3619f8daa94530ebc1c54a1d8d021c224dcc025003e041a499c3db0f62069485689332179266e1a1831293270e841e787b1034a42b482789338dfa34b217ac3bd05e924b63a9850305950b263d982c9071515163a685448fab181c3ea488788521202439c135161521c61d785249077191439647bf89120a8c26b41d183a21f12097c6e1209d0476097811c8f730e943e347318d42197a38ec8a11c8e26e22a2c5f30ee5150e959883685d70a9c15b429790be2082065c1df198a2c54065809518ca214c61485e7012a14d40ce87a71b6a32d409884c3052e20cc41c883702a2208c4188369033203a42c385830a8a150c0888c81195620a405a80c3090a44ac64c4297812204c41754293852e0d94149463190d620ec38e4535869630a226dc5e70985032e0f383e9019506c61cb85e1027206c216bc3bf1a95032e5cf81e70196025415784db18562c5c6238bdd1d2e0af41a0839703f604c416b81ac89b7032c15786310a6a43145ec81fb16322f6426d80c11a7e1edc93b4535812a14d2318c095181e2bbc6218bbd1c8a1bbc0fd92868a6b309c3f090c51859032e06581e686d7015c31840cb998a032c15a42d7906e21ec16b40cb988a02541b580cb0a6a0f8c0ef81a518ca45c460187b70432369c8c58ffb04f209cc7e0838b05aa3d5c023915c8a6b025461440cb81960dac04a87b904323ff41f1917118c9032e3ab80cb0e622d6c5d08acd018214d43778b9c8e63032c3ab8731177a311c57780c10a6a1bbc6214731812a032c15887310eae1efc15e834110e22f7474b8cc103f60e5416c887d10d209a439f800a90e31d5c8628b1909b71efc1cc8341057a2f640fd84db1a7d1efe04a8c2b15d2309c5da80c10dde14d2398c0cb0569136e7f8883686d702541a3834b181d032e06581e6849719dc3b740cb855e1d5c04a87bf03be136c127827304962da45b08ba116e22b341cc82bd06860ef43d3819d0262032a125c73122e2101438a8cc5012a092c6078aef18864b241cc85e702620d2c26182eb107220f40a8882312660da43de80e91335092e3d380950f720ef410c829110e221cc496885f04960e641a08da306d5092e5748c270bce0e741a380910f7a1cec12547b997da2b8c1cc8341057a179c09884c321660b6a398c0950e6230ac6028b17188e3324660839717be06743d489928e6302546008bdf222647343d38219110e0e641a082bd1b463fec1b588830f721cc441984c31625136e0d280951452136c3d88405101642b41c586a50e924a4c092802b002a00741b49223013603a4267871f11ba197c33e8677050a11f405a8a1d17422b348948c06943b024474290cd180e2b8c8c58aee89b7136c04a8a1d18562c5c62390cd068204c46d38f5715b704841c54a1d812a300450e911294530694815822b00fe074c00e85c32531287610c88870682369c1c592932316270600a801d0135266e39f811693271c641b54887985a1f8461347bf879a077a29ac5e7073a336c34c44db9e6e2e8214dc025002e037a12ec04f009a0be20e7cf0f1d56042479d41638e42361a09fc6d709ad025604a917d027e068c1d587af255207941eb90ad2582318a09fc1e7012b0fac95490c5012903860088146812b038415f917d012a4aa40b185fb25720eac16081bf027e04ec51183ab07960afc3c481cf0f5e0e2c12e90ad110d073e1d58a1d0f95058e1e592b907561ebc15f838b0f1242b40ef8299053a0a6c4478f83066631240e781630f7e136c32886450d56141c29a87af209e1744244870c901f3cfc78e81091da5)) (q (ReplayFast.packedGroup 6 0x11346fa46b58d6a01c42e186610b9a134a35ac4392439198621c8661237a1ad2330ce491c5610e43308de719ff02e4463c5cd0b7605ec84b84be8cc3392421c845f08c21984463823f1bc207c43438d9d1b5d231e6f090cf0d4e38448678689118e02e4249831904c623e42e086b70df31b4c39786f88d6f05ec70746619c920fdc21c87b50b9a0e242e185bb03e2198435b8d9d163236bc6f0837d07060dac88490f905e214b41998dcf17ba38a235ace2b1a0633fc35b86b5174933fe7248cef219e1a9c68584392212142405c849306d60b3418c82631c56340c689863d0c7e33e422d873719fe14b4687875f122a241437c912c9a2707c47248cef0d0e367467390cf0d4e342c2e183f70b761ed42e683891632344c7158d0319f207ac21c91090a12433c344836b059a116c67f852d1a1e1d1c3af89110fea1b4c896c17b1a0d3926724845108b210e48de8cf89c9338ac7248d03087246f2715c1f10cf61cc26e9c6d10845371e6e98dc71bb6354c39e8e2aa25300dc8eb4d9d8f6a1ecc1fb8d9c8eb317043ac86f4a23f15943d987b10d5a1e6a88cc7b30f621aac2b0879a8edf1ecc3d7876ea2231b44213476f85e21dba724c4531c1537967248dfa9abb05f46ae479d8f661ec43cd879d0a820c146f250878d561a9466d4e49888e382a6f2d0871fb51cc63da87b307ee1cc26dfc04f04ee461a493cdbb000638840308461124d35968e5923c8373433c34383f50f6a17341c485c30b7607c458c86a70372392439780028373433c35383fd223238dc6df866300c206e42308de5222206246b251198e5e063c710911103123582889c7b50f621cb414387f89c4b128c8a34df98a5a1db26f2cdf91bca389435390cea2231a1c36150f98cca384a878cdaf00de37d2867c7b50f6607c41fa86870cbd19ae335850b09361002866c6670cca37c27ebc6831fad430e45e883d18e12a7e8618ab30de62a7a861c6f10dde2a8a360c667087e468a213c6910d8101b6036854d084d20ae348882a83230ee41c782bd07be064444550b78266150c6cb50b3879e1f6a48cc489123142a61c0837b0661425e13b83189bdb09dc6f64fdb8d3645a2536c4ed09be29b27d4c1831f51081602182049f9f3f6c7e7850b1fa93ad6753850b1d693ac611a8e9a953716fc31644dd9d622a6c26e8a9e9d6313ac2728c72952f2a5c7488eb1046a3a8254bca97048208ec7e54a979fb208dc7fd44e989d213bc54b40e1803a0382538cb81012629c2847c7e7175d402e0d7900791a6189a7f8c3a50f893fb62ea8601243e438a7efc5ef037d3f5e2f48591212d36566ca922d038d3f26261922d10a93d5e244861f034a1ebc430840510161c0437d872501953d4e1ec87d89e7f1c9430d84d087cf1bec1f34f3b8e021d943e54d8d9b1a13520a7cb27029d3ce62f290b69ab31fac87840e584be356201fc03f01c93cde1cb92368377042c0dd4f158c2a44b277dc08120153a5e8e9847d0b410b260d382c89d1f158c6d14e859d7a114476f4e6185f6496417c4e45873606ca624c67918912d1630186050c022d1270fc5c309a53866341841e9c1b0ee442a4dd580fe46526e1c0ef1fbd36d62e185cd09ad36ae30a85729b47020421b4da18036004406e4d9d8d5e197a6c6ccfd086d2dc625b8b709b0f091411b9002988f311475e8c471dbd2f665ec853e9aa3191421b4d4b87561f2a0a7c14f2222418a69fc123028d34b62fd87ca985701ec6154cdb8b8617342684cc984ba4662663c3a91b19330622c9038993306946a84c658bb6247a62bd10904ee12f2624c05124f53116622904308824162623c43f1d9131162268459205d310e3408710985b014425f4c2ba05647fc0794c279c1a15ea60dc6770cf60bea607c67924f530163bf8c5c87230e4c1c88ade980716242c28c569803176c2eb85d515fd269e1cd89a697db3b5c2518eba97bf0eac90a87ca90fb16d443e4bdd86162dd25edc5f909712f6605c82fe977b17642ed85d7160d14a60098011020d0c6e294831a976b423c8104ba1904a31c25cfd05120ca11347694b998cfe105a5b8c67f1b412d261bb836d06012c5641f81c696271ec415f91c295d32ba458a8b13047209147424b1595d2091c11e8e8496273a1c11f8fc095d32ba4589823504823a12589cff9046e3aba574cfd71f9208ec7474adb95b62ba411c82451d392ba6746823f1f8d2b6e7f68edf046e401a50fc58d1705264e2c4858d18f1220e8568e1f071521f62dc84d090f33fdc8128239047e3f540248eac90ef162462c48738bb2175c2ea8c9090d716142c48ca68a9f18042a748678b0a31720c8c3c3033e06421e0c3db078121862f9861b223e1f0c85e912506da1c9486c485b81921bc493b8c708e3b0324378871c90130f0c42a46b3834a1acc0e9453794a221e4449412f8b7a04bc04645358be644943e34311a2921a748c84289a126449a0c8d09310fe220c0e18289062102fe55780b78a6e079404a80b7079e431405f861b0fb61ddc29b885a817f064405f43a3834621820c8c535173d02fe29b80b7218a214c05f83a3056a370c5a48db5180632d41e1860902b2064444d812b1c322022430c5fb11c9216e6148b49180631141e18b131abd202665f84e719311f561e792908edf1a143b747a380e2484404e46b385b20e2a318c2dd253d) (q (ReplayFast.packedGroup 6 0x265c3fa40698cce108c66a90bb0c6e47d2004c4b900d2002469284210b9a170c3be40399b96091c0bc8cf8801312e4004803900d21b0470584210e222dfc0678e0f0cce1a3c33085cd0b86389485d88f9114a08341778dcb047a36bc17b86b51c2122963338e25217623e42518e130b761ebc2e48d570a7e14445e58c910dde1aea067c263007201a43608e0b0cce198470780cf1c221b4c39782771a4a128c40bce3f1c49033e03480cf0f3b09dc69240cf80d2383c13180390d82382c3338009084219842e685c306fa00f42518e25112a1ad440b8daf047e08f467c8dcb0092489469e80a7019e06ac3fb81d3238d1c4633386610b9a170c3428b7f1a9e383c69284a31c4a2254482877b04c61be470886b51b5e08fc11e87108ef71a141088afb0092372c1238cf88e2333e40528dca8d83108466d84210f6a1a742e685c30f621c42034c4210f6a17342e187b122b21dec01c80690936127425c84210b9a170c5bf877d1a5d01a68ac803909721e745bf8e2d0cda19847148db700d236fc3608d2a8f3b12e421086610f3a31cc23e804911c601a23ced1591c5212e45bf8009084217342e1873d1b7608fc683922509a51df60278277230e134a360d24b1c49143625c8b7e807312e43da87af0072379c33d86c10072379c6f084210f6a17342e187b10a1a1ccc6f7877b8d3a1c4639686e3854e134a286d1590072379c33d8de109721ed43d981f10d3a197c2868d1f093e27fa286c0391bda379a034c4210b9a387a01ccde10972198434780391a7201a445288ff16fe45dc6f54039801210849128cef047e36a40e68cda801312e433080091bc200e46aa92670a1a379c34790cd0dc6347c0ae8deb0e7a1afc47b914500d2473c69c406980d2441a371c009007235549338df100a6378425c87af064a37ac24f915c8a1b002425c87b50f5e19ec28686c18e1237aa01cc00909721ed43d78039143a37aa01cc0091bc212e433087af00722e145bd86f3093e2d5413b8d1e807300242868de70d1e19846f0842108f211f401c86450d0a1b046f986e30f3a36a2371c12b11fa447c6e3817f1add1b06004850d1bce198c34786611bc21cf435f88f7097210842e685c30f5e1ec429d91591b521ad60e684d280731434210847d0012379c331868f0cc2378439e86bf11ee12e43d787b1007237cc8ac853b21d636a229dd14511e20fbc0f58f071fb61df43bf87f5175e1b9c5c84039801214346f386631bc21ed43d981f10a76197c35686a51b5200e46f7453b8012378425c8999093e353c68f450d801237843308ba50e6637bc34e8e29222636a2004c4b90a1a330c35a867b0a1a19b40048041025612e433086c10dc6142429d92270ede22446e59145031233e40248477228243ec6b988db1c291b8e3d987af0ed91b0609585bb0f5e172429f8e130a222e345cb86ed17251ad62868009008204ac25c86610b761ebc2e486b50d0a14fc360868f0dc6384c2888b9717121bb485546e3a3ae1b445b746c19c1638c424d851117111ad6286866d0012010425c83ef0cc21ed43d987af0f6207c435a8e0b09362e3c4cc89971722451c5c586e30cbe2244399868911e238bc3fa91630d4a36dc719877b1e0d1ad628684b90d6a126c39e8b8a8d6b143433686611a9e349471290bb11f21b02286c4b90f6a1ebc2868a1d1c1d143628686b5001204ac286853b097210843308ac71c9214445be847916fe45a2286c009097214343888ac716fe45a47164b7f8f6a1ebc50e4ac782560dd42dd80b5093a06fc5c48133158d1c46004850d0e22198466e86c11ba63922388c7b30f5e1a143b6450d801204ac25c86610b76172429f850d0b86173421084d10b861734330842116fe1dbc26981cd06fa1ec41c1871117362eb43bb877f06662dd25bfc5930b222dec5bf84e317011c4634287b50f5e338413c871099c31ec471690ed00051436284868f0e8242aa004c4b90a1a002424e8b8c8013143468b8ce109720024661c49b17192dbe347873d214500265b785090cc2452c0ae8d2b0d1e0024661514b9c5a1a3c8a54e499c7605746994b6fa4ce014c94e8e490f5e126c5c787b716dd143668b92671c2612e42868e0f22fa34940bc9170a2fb1ebc251915d8f6e2e3a670cd17097233848ae917d1a4a014c1928e0f09462e328bec15d1c1e45c625c84210cc21ebc6a782770cf611f45c28b7b0de62d528aecce109724574692817984ee05e28aecce11a2e143470784a322a5389601e8e2499c3345c8a9849b093a457467051698cf6353c697515d80a6392633d8d4f064a34ba670c49d093639248ae80a322d234ac66c806319c21b028b4c15d1bae341c0c192071af94576029842108fa45744e08146a2bb1274029809b00b606d4661ccc31a5543e68d08d2e9c93499c21086610f5e379417786811c7643e4724847ca2b3108466d4b6f9bb626643da87b306fa0e0c0f8867b0cbe1a8c34f83331b8239341858b6e9a2f355c68b915389722e3268bc49b093a35840ae8d16a297002466150b5a16a189a35ac6850d6944b639d86baa1f32e145be875b16c9392602482ef1382052a714c7b50f620a8c9304de580a648826e7cdd7048e341a689c23b24791ad63d987af24ce14ec3b644b98b9a16ec25d815d097119869198d130d6a19846f28d029a27198435a915319f2) (ReplayFast.packedGroup 6 0xa2c047823f02fa36ec6be83eb233d023e03181790916023c3328e4882f3001446383e119fe170c2dd81790b2e18b20bcc005118e1cfc65f8ab1019f139464d4069800a1a1c02b85bb0b9242e2024cde50a7900e65d48ba70fc62e72004c8c707c1001600480052112020c1084005809200247158005007219840348de7006e19b424d9147112a22cc8e080091c56001401c84b9021a043c6a08dbf1a5501a60248005007212e43d780691b5208fc8a9849f1a3e353c6df86851a7237c408687b714e901a601c80490e7a002400284b90cc2126c89490bb11f2169c03482471b4e1dbc8bb868d1b8a446406740698cc2001402480390e7a47dc8944049801238ac1fb8005007212e433087b50f6607c4024850d1bd638b401b849d1a5e01a471b86a70cbe1a1471d81791b761a4411f80611b7e35140868099067223fc89b41798a1a002403481791c6d01a6286800900d236ec8448715041901a62868039009237ac24e8d2f001238ac7168005006e12e4330823f080636fc6a240498972108c0048e2b09720a340028037010e002471580390092120c89f90bb11f2143433381bb0cc201a42138dba80d3199c0dd80090cc207c46ce86851c7619c403441bb8012001401c84b90cc208fc5bf8dbb2232020c7ee80031c6e1a3439b86ba809300247158005097219842e68b7b16fe38b411f8dbb21121abc0418fdd05423632004c4b9001201245bf8dfe809300246ee80491bf600e4002808708fa12e433085cd0b86126c8948b7b217608fc47c8dad0d6a0bdc7004049800a00246ee8037007212e433081f10cf614346ff866d0936451c44a89050376098c0f780491c0107be3999228837700246ee80390a1a37fc24d8005006e19843369147112223c433d83ed0f6a1ecc0f882a923be006432f869f0d4607bc7028dad1c06344c1788dc8800b00e425c800903e2001433d8e2b1bba14346ff849b19b601263da87b30d3a280c32f40058012001467a8049013617342e1889e800b12e400282b103762dfc68341bb80ee143487c8401092e0c8c2868e2103e21ecc3da83f71c6e1a9c32f86851c76142c03b80390cc21ec401e872d099e0a1c7ee8d451b76019c0dd449787ee1ed43d981f11bd637bc34086a70cbd100625c840108472dfc6f544018cc21a2c01c87370cce1aec47c90bb1fd601dc25c8b7f21f10ac600284b9051b2dfc7164005825a0012108cfdd041b0a846da412d80ee482a067cdc10b761ebc2e48539041a36ca002c12d07ee00e425c86610f6a1ecc0f88d031a1633bc331873d0d4e0fb424d865f0d0a343c1468cd9042245dc47c88f7217645e48eb84230802001466f87590c7605e46738277234e0b34177875d19d608f406742118422340a146c73d0cc63fac85d88f90d7608463488ce702f3020c7ee412d807219840968d0319de1a2c0bc8cd90c6e3faa0bcc715097236fc6da412d85621a2c33180390e661b4c25c866104221a148de812d1be20bdc47c88f70b82241c0bc8d391b7e347c24f87b70de905e638d8287051a42246d4412d8cc200e4108868505621a2c23684970cc200e4250812d097242ec7f581791a6504b6096866a894300e424d868b0cc6198471384a1080218de85d84968943126c1f6868b0cc61ccc369866105ee23e485d8759000a475a108c2b10092084413b80490422098c33180390cc2128468f849f05ee43a437c44a180920844131868b0cc600e4330849b0df2170424bc8f922ed0ac602480390e661b4c3308de70cda126c15882111a9e098c40b8d2a85631a14158832388da46f2158ce310072379c24d84b90b761ebc2e48e1b0a72083628587b7192107be344869d0d3e1a8c7008e051b5a1b4c3a381eb0fe907b611f8061105504b685d88f905ed01a688c8002807312e401c8b7f1c1d00e601c8de1001237d47158e0b0cce19840348e110d820bda034c0691b9600246fa8e2b1c1600e46f086670cc21ed43d886a70c6e1cb413b82a31a4a36bc8888e2480d300246fa8e2b1c1601a4709803904c6378466986610f4a08346d7928101060c141918e15025a3f74708412d8d1a1d1c33383ed0da61cbc17b91a911f223dc3e987d10b8242ec479891b0df21bdc0f6800503de1e1c24b84a10f7604b4913420d801237d40348e1300723784106820b1c56382c333866105621b0647c90bb1c4a1e72158c427047e33e403b809a841b38ac705869103d6199c1f683f70cc21ed42e687b30712170c2dd81f11632379432f8e151aae1a9c3a3842312163842034c0091bea38ac70583f71bc219843da85cd0f660e242e185bb03e21a149338d9d1632197c6ab86890d4e3844397876f1c2a36bc333837d0706372c199823d061635945b6892519f211b470340399bc200246fa8e2b1c16199c25c866106ea1ebc1c181f1007234941068e0f0946389485d88f900d2384c34292670ef62bec1588d9d171e2d5c9718daf0dde169c67c4637848e08f467c90eb1b5d08363da87af188501a66f086670946389485d88f90f6e01a488c8e150d1a44b2034c7571bc216ec3d785c91c0e14e42858c90807300246fa8e2b1c163784330815d009e469c7078211059a1a14709803905de355c39d8068807300246fa8e2b1c16013c10886851c26057470784b90f5e00e43db8baa819f033c5ab89910dce1fd2067c6e90de6)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x4b609680a4891700548d744098812122c78e849b1e31122e24f84a3207110268338f29093a4112106c8c91171006610680190cd6288a201c6110fad0b7e1ea90d88033083451180191c820b7a1fdc61f22450fe6048811681e70f2407943f7869e43fa1fac39b1b2d03ce1a780f285e30f1c42a42df880628ba145c44508be3ae2106c019051506ee1f58ae8837313e40998495105100ae77c849d1e95009e06180218b12122a00cc02b0032186c0dd8a230942008416f8a3280431fb45174019945e00ac00c802103b2009a010c1b9004210244ef41b98fde28fc010c20d004d006601581b9145e288c30d87b105be077c0d283fb0b42194c32583f7004200641fa86b485bf1fb451f402b945e194c32c872d07ee0fe4015860f0dc500ae51187e71446194c32c872d0c3a254c27782df0c9600ac010801907f20fd44c782f117b619c438584a10c2a05cc50b815903ca0a8c19283eb1f0a268400582351f19100e3f38a4485bf100c32c86530972183c51185b505be1cb235ac6c91b610b7e16f86590c96413c157870c8973194c32c872d07f20fdc37143fb87f20fd41fd852b063612e234bc1331e711a461cd871c8ce30fe41fa85f901b612ea30ec3f707f2187408284d283730fd40dc83f708f2194c32586c88cdb3f8c0e442f187f20fd417885f710e24b9c25d466b93b61fcc51741b9837227ca31bc1891e9d13a62ed863689bb137427184e88ccb113475d46619b2e04cc155465d8c4e22ec476464f8b0a170c706463b875e42f231bc62711a63cda2e1c83f0c4d16ee1e18fc88b4f056c85b41958262065229dc1b10d26145a29cce0d02b24ad2286c3b1037d0bf61cf82fc897317cc29f44a18f5e068c2fd90a685fb0afc1a782fc892f0afc1a783c90661009e1fb802107f2009c30d90c522a1122e099900a884f17b493c44098fde276a201c40314661024524420d8bda1ebc1fc83fb0419108e2f68d908377068c2f781ba88131f8451f420d834a0832201ca2f0fc22912200c60d0ae50e162f683238c1a18b2106c6130ba106e60dc8439041901b634b806c85bf0b7c4ea87eb14710b7e3f982de860b3114225846108ae40c217bc6170ba10ac621e84491d7d06e60dc82b085e31964329864b0cba0bc450c91ed14490bc617887e70fc628ca178ca390fda292216fc7e713c90ac61fb83f505623af4764843b1da50ac61fb83f50562111c229902e85630fdc1fa903908824142145c60f1b7106e60dc83f707ea0a2a146c45921dd0a2e1088eb908863aea108c44f087a3b1a0dcc4570371083e0f7909e841b008400c809c83df030c16f40f7903203da0f0c837119214520ddc7b10c22429a0dcc3f707ea1174225902c82f3144420441618c8a193c386412d826a04c456440a596ce04cc560409980ba043422f8098811f19a435f40498daa20ec3844039a17a224c2f681e0801317b43dc4005800a023c02480091b9600e47038005219e170c1be83830b9202947058e2b0d3e1a8c2b88333030e06346b9818f1aae083c67c40a5809200246e580391c0e0294933818d1aad029602480391c0e0014867836b059a19847098665014a384409682f70d6d04b60248661000a433c1b582cd0072381c709866506ea00241c182fd0d62372c47c88f722f245143af87471c2a1aac3568df51b5e43c40c3823d02c23f6c6b983050a82083c2408cfe801300e4002836b0d0e16ec2e482f11bca14f400440a58d4e1aa43528df521e206e470a40a199161f8c64440698e764a5201cc04900d200e47094069800a1a1c3d987af1bf100e601c800506d60dd41c1875705fa14bc0044039809200141b582f11c2601a486780390d5a385433287470f6a0fd43d9868722c6384434482cd0cc21cd435d88f922f21d7c047c509001101a600290cf00721a8c0344039807200141b582f1011e01a4002817b0092433c344836b059a19843d787b11c2636bc67f88c71c1e3854332874708e611941f08cf91bea142411f875f0a762442047c00508e233fa034c0491c1500e60028049219e1a7c7058005219e1a94002817b00921ebc3d88daf1c2233fc4638e0f0e5e11cc1f08cf90b2e08fc01c405797521f8c5d34049800a015c2e685c300d2012423983850141012600290cf210e001486786610b861724052804917362e0c217857080930014034804919fe11a466d40498092023c0bc8005219e1aa40bd8dbb047a375a052c179000a433c052812d0d4e05ec0f7412d825a05e4002817b1c6d0296002817902f63882024c1bb00d2001434385bb0b920294024412d841a04b4034420d8e2a336a0f7cdff0a8e000a0ddc009000906e63a3920522f61d7a047c06902f200140dc8475011d06e60028069025a015c2e685c3113e0282047c17b1c5901a6002808f02f201a40bd8dfe80d306e40028cff118e119403483e08373023c0bc80050d0e0fd43da85cd0712170c2dd81f119fe05ec6ff8d071bae38ac6ce8b1908ca38b40dc8926811f05e400290cf212e05ec6838d2f011e375c0dd8e370916373c11d8e2d0d4636ea0ddcdd71a0e0df41c1869d0d521a947168dbb0666000c1238bdc811f05e4002909702f634bc0878031118e0f8467f90cf0d12198403484711c5a023c71b86a91b7608fc8b9408f800a05ec0bc8cff118e0f8403484711c5a1a1c6f28d6100ae) (ReplayFast.packedGroup 6 0x285e468857d13e62842501c3b113ff0f543e849f387e60fbc0ac855093cb1d5c00445a581220d2c0cc451d873e459a28cc5190b4a14724f0c8e121a907c606181f11b8522fe26191d9117d277e1f883f30ff5276e2108fc48b7f16fc38884d71fce0da43928da293af1bec32f49d586860d1460949d180fa24d24e1c5ed0f950a0e6148cab0eb63312021c0430505152e1e783a50bee005a2a3c54b0a8e3e2a4a7c94f190a1fb464649b993723ab411b8fd4937308d411d8e8c933f3f1c1208ff693230ddc857494f8fce1f84641458f8c1e163a493c06f2299246e7c58f930a8e3e3a41fc67d0dae197a00bc017107d240e00b89029217005c4854907802e246a46ec017124d236e00b88da914b005c4c8483b802e22923c3c0170f0d066e00b819a906b005c41d46c1802e1b023e8c0170fa1006600b80188e63005c3984759802e1d62065c017019514d600b85348e6f005c39b435d802e0d72399c0170e6505a600b81688e47005c3914163802e058a397c0170e5d190600b86408e3b005c38e471b802e1c6a07fc01701fd1c4600b871081f3005c07c470b802e1c2a1d1c01707451bde00b86f68dd7005c37546e9802e1ba2373c0170dcd200e00b88dc8dc7005c37146d3802e1b4a32fc0170cbd00b600b802c85070a0c339880280d701ac91547178e2e1f1a32ac5ef24f114ae295859c8c9b42443269009046e3b9a326c24504723a820fac3ab0ee506ee1c781f4804b0e4c41a8d98803f03247be8c70802f19543268017003e009404d81ba804b009448341bb8d9206ec4cf4907920e275a2bac4fb0b2215d2012c025129d029e2f4927880cb081c3a3400f80ca029c0074129858a04a24d9c6570e19023e226808e89fb13f448c49a1925e23d42b9499b876234b24ccc6770cea1f0a0bbc015002205da4cbcbab16f21fbc5d2499182d2245a479cf5f02fa3ab23bec5f90ef918762f0861c82f301040bc428d88a20a323d2c5e911e507de0fb87a487ef0f241fb498f8bee3cea102c6730409239637f8d7487471ebc472435d8f5e0e8a114c65504510c1e1ae830685830ea416046418c2a19024c3c27918ad1efe15087be8f7b0efc3de4933875e24ca38dc3d50e35249e30b911507ce20ea48dc61710761f6a463cba50fce2eb20e0c8c70ba607042798ba50fce00945d6861b1205242e30b8903874a0f3c41f490189d613bc5c048fd89f6164c40b483f907e448a383c7af16d102161d880850e0e036c14b92671a21236e489872b07ce1c2a463c5d917551e763d78a28843b0f641c541f587722b3416b41f3818607ca012c0250f3a231c05b821d11fa07d2463c02503ca1e7601288db07c6231c0ef421d8762079a0fac90b13c21f9c4e840298c0a0872012c1f5004a231c01483d9124d0bce2ca8ce2853710a43ce4029804a075c014801f004a231c48083d502e207d448d889313720a6c1ee83b10bda270c4c389b302ae03bc798835316c20bca480c92703e9196e13f88928537294401241f5804a076c4eb40259206275c0fa87af074a07dc14d83e3071604bc2e28a6303b217b431686e10cb6193400b801f004a026c0178d15012610940838901055e119486d870c9207249c862892707ba240c47e83af056d254e07784e721ae434246dc1a50f5e236a493ca410fd228aa0f9c82b03e303bc7f141bb83e607c40dd4925874e0be248dc345138524461e992a491fb069447e43238b220c8a485c7f30fd628d2483ca3b0fde28aa47ec7b107b642b2286c5fb0a1923de28f84b491e7165c93c48db879a0e9485642db8eae0b6a2d3c5830b4d0c8e2f483228537005c01280dd10e20a6a469c1571ad5231e0d187af076242b245fc2bd13352296385910c8fbb1e4c3ee489f818a030c5704305953e29f453f86ed15050ac61588e7d1f1a06247a642b1856239b40c18f5c856305fc0be8eaa84230c14623821105623ae206fc01b0022037a44ac61508521dd2441c7a70bbe1fea1f3c25f07cd218633b90c0907f1b043ed483b8f261e3432f482b8c0a370a40cc0c1254e47a23ddd0e30f76215240bc4291b551fd630890b28fbb185c3eb47d387561f1a3e8c6110bda1f6c36090d88a77178409c853a8f93056483d47bb9192210a0cdc7250e3e197a030c035046e01840cd87dc8f4b1a7c3a8865e857710948f9427d84fa0e9415d479d9fce46b2100c44509e222fc883405f814e0424100805e8d831a9485e86d50d811e1e36a86a70cbd0446088908b03651df620780d709751dee3028b150c4d1dbe3d08b130f351d7e0288b71083e1a0c3e5401980323d5a3acc01917bd1d1e00c90948e7b00644414535803214d239bc0191c691cce00c886082d300640b4472380321c8a0b1c01902c51cbe00c92468453006411446418032190238ec019168d1c6e00c924e81ff006407f47118032388a07cc01901f11c2e00c8d7a8df3006495046f7803248d2375c01924291ba600c90c68dcf006437546e5803245d2371c01922491b4e00c87c88d83006488e465f8032197a016c01900591ade29786e48d6b14bc87e4671809a495a335c1df039615ea169c04b08310b4600282d11b16367c1698d4c85a335a416882d51aa5196604e8047037d194e3d987af0d0637e2047c68f011d192e02291ba8c3b04cc0d744b9879e4b42250c1fb04d112565b5834916f1)) (q (ReplayFast.packedGroup 6 0x154446a88af14fa13b451b420f83b2083c4c4455587e60fbc54f420f8fea1ddc36980a70b660fcc1078a131482056446183c3218a26da107c4ad014e16cc2aa89ed12d6251c2f380930e56283c4d784ed01de1604107891f180e26fc4fd89a5016a1c6c3828c1c8aab1fd43bb86090f4e067c1f983ef07e205642aa88d111ae1fec42485e712b922a623180a70b6627c45088ac9144a07644c440a7915624f42f2819d1152029c2c8857d03de0fb41f983f1128a22c4099893b0a2a2314466883d133a365c4aa8361148a26d249ec8ab1152029c2c8857d07da0fcc4a189450bc204cc28a88cd107a26741fa895510e224f2458c1d908c508362ee84a7041a1452455c8a9116224e2454c463014e16442be88a9128225944bf89f914fa22ac2b68969129525fe4b2894108c6029c2c8857d12fe29f445588b714460fb41f880c30bca129a4bfc46312fe232c0ed896912e525fe4b28941014e15f457d4965928222a423180a70b2215f42d989e913d625fc4b289f492ff177423180a70afa0fb41f983f114c6002437087571491250645485b312fe27a44a089ee92ff138427689fc92cb28bc0ed89649297076c4b348a9814e164450480a70afa252c517894b014e15f42d9896911962334457883d147a27c453e887107ea22a24b4c5e1014e15f4514494b92e622c60ed8462915326a427689a28c6b03bc31a4581877a055c0778ae0814f029c231c1ef13b107260f785b3138e0fb41f881d712c617940618a7d0b02129a053c8b10c1a16cc1f983f114ea076c053862d0646174c2f681d908c606740e4893b12ae25144aa860b0f5245b44ce41c989c225fc4fa89f7163a182c1e3839d0391118e5608964814f29d445883ed07e60fc405381d9127224ec4ab819d0bca182c3d48829116a12943708a6312aa1f844a540a794ea22c430681d9092628d450e80a712ee083c52340a7892628741f683f307e21ea4053819d0186129c45a88bd105220f430586991315029e3d485b307da0fcc1f783f1142e25940cf860b012620a44548463014e162c4b44a759162124c2d986d303b6287453a894112a228f4107897294eb16cc53a894b09c227ba53ac6d309262874518894b12e2083e1f683f1041d287650e89750bca2812519c3f307de28ca19ac3350d8d15d6306857492df29441d8896e9483284c2c389f4915b014484d41ef83de22b4458cc21140122b62d989f112a215f45208a2d0c1e0f742d984ed012629f445688b1016a209c08b80e9163217ac24490db183a308c3ba890921ee1e1c68a8cf922761fbc78a81dd14a229d258cc1ef140129060f78a01145a290461085eb0b661fa43f7859d1486006451e4a419842075c191857d14812c5684e877495f722bc53e4ae1a5ba045a566c58313d9281e2c58587140d2b262c38a10958f024c7694ac189c224e254fc9df231929f61f683ef0126118a53aca130c26262a520ca4112e5291630588289433106420b80111aa1256e20b8b9911731a0c3e148ad81260fb41f7811908c622b441041ef945a1fa43f781ef1479160645688b883df290c4ad88930dc229443ab8a45143207bc53a8a090b020c8c5084a7587da0fcc1f885dd094a22e4464858b0a2516061d889ff138a224c3708a510eae1604504888f037626ea2c0c3ed07e60fc42ee8581149312941068512948b16cc4f84a198b6625024adc1ef12e628642be86131422164452046138c1227cc6338e0c83df16cc1f681ef1312184c2f681d712ca24e44a080930fd225dc499895b0de2031474f494189be139c4a046138fde262430981ef83de254250cc7ef0fd2290c2d98611084627d431685e9143128fe1bd83730fa12866505858b143128e61ec87d0943325d451f8a0a8c27075c4ba45b3943228e42d98613084e262a309c613143228d451c8a3c946b17b431641ef89ce07ba50cca190afa165c51a8a41941228fe1f683f31477178409981e11b3128d62d98a34947328643f78a2c946b26240eb89729467277c4688550945f179c1f683f3026607844ce46938d26365a514c3ed07e628aa50cc9d903b216cc4c44a1783b2076c4ac49b5927e1b4c4ab49a187621f420f7c3ed07e243442f281ee8b6716cc2f68a189107182c1e388550b0628ba2d9c5b3147a1e945088a090c12067c1f983f10b06220c51445b3942e28f43d3860d0c5a16dc2e984291b5605444d083c70c1616ca4d0ca1713420c8c4da8a0c934318344d049b5942e18343168429125e03a42db8dab02a217bc51e8973133a20cc84981c3078626d48628a428b67067c1f983f10b6621240e34a2f908620144f94a2991a227ca4aec9391b8625743959080934310a493c90c510a616dc4d041c9833e0fcc1f885b3109220f40e4810b036528762f385e312cd286650b927882bf0fcc1f7815f0aa2235c42482d6942f16542be83ed07e6285c2b68a110c1227cc46b88491c1a286450e8a2514861b4c51489630bc228ae0998514945318244f988d710920ec43e883b310a9289630489f311ae21241784a1d943216542cb8a110afa18244f988d7109238340ac89cb0da64b945064a198b2a165c50b8a110afa18244f988d71092383450c8a1d1416272c2f38a2383b625a250ec19f07e60fc444185e113ba076c4ba4a198c1227cc46b8849033e277c1b38854942f165450b86091421) (ReplayFast.packedGroup 6 0x241c50485551422029c0af87b9138a1c2c8d5420d838a0f3c1f88463000e003430f820f10160c545008777041a138c1f784a514210fbe006860107dd129638f890687e71ddc94843f1838a39041f6c513148508362bc800c82730e9429a4007801a04e431286470c8a071400385db07da0fc423183a50a6a28240538ff10dc21c0c38089ab07e62802053c007001a176c3ab86eb014e26ea09cc6470c8a071423183a50a6a28241068ff10dd604e44dd420d8c8e118c32281c5074a14d450484a5000e1c0c38089ab14020324099820c894b1294231c00d08c628f2252c1c5001a0e9451684e3140217dc38090bc838b071400643f3a18612921f7c007001a176c1f983ef216a153a09cc00d000e06c409c8837119213fa29ec4892255029e05388cd107a06c228dc5010ea90e8e3d890d9109a0db41d185d10dae42f21b3c4110826066c1b390ca814f001c1f683f30272146a003c0a7000e28820cfc429091208ba06bc6190dee074a003c973000e067c2bc40d381a6035c01643138cee19d44cd419f833e28f4003819f0b3214f430187a907da0fcc1f887071402175c3f586251126276437081d5094a262418988b48b331614508453d8b0a28f4521853d142115e62c48a08833f1f8c0cf88831311067e30287a70bb2067c4ef88410fda25444158a43218a26c22aaca110afe2822003c0070a2700343f38a2c89ff0fb41f985d50a29119e27d85f509fe1da47828143198e167c29f4007801a25cc2338007147a290c2fd85128a7b17d4289c90b038913fe2fd84fb0ed2050c2c9853c800f001c508446f8bf607ba233c00d08c71fb4516413b8a06059409d90f48627067c41441c593b21fcc516400792e6003400381c50626118a1b3c3671231118e00381c5014e07920e2c15908cd001e0068007038a25cc231846783aa2622231c00d12e6029c0f2831393b21fc43f987eb14620cac5214307860e0c4a1b3c4ff0e210c562f98902841f187c2a541c587de0fcc300855111ae21240cf8613038e0b5c97283671466174c2eb85d9038a25dc4b18967039225d20e2d2e5038a272c50689f91416072630d854a838b071c1e192e5038a290c07481c903de26dc502861b21a507be30d8902839327744de89ad13920ec44c788da819b0ec42fd875f0a1a015418a841f0cfe266a003c007001b029c0e4400788c614242a080a707da16fc0f780070b36378a003c4630b7e07bc10785090a82029c1f780070b3237dc2bc8cfb0fd61f9c4f780930cb9001e23185bf03de16cc28485410c7218cc31e83ef087211bc006846508ce385c3f387e30d7623e42e088150dea001c70e8b71110900361f788a91bed001e0068007021e0332237c46f1bee11cc678446f88ca11a467d41ef8baa181c3d485090a8218fc1f683f30c7218cc31e83ef03de155451988c50a2a144c09a817d0fc61f9c3e7875d122a45e448288f90dea11bc45584390d7622bc232846908ce3b7a457c8af1d9211c476548af88e611d482c48ab814e0fbc2cc88ab20b63b24025882e915715e47718ee1213a0044417457980ee35442bc446f814e0fb41f7846f0b32411c8178ebd00ee4272237c3ed0c7218cc1f784390d7622a48178ebd08de410a454c0a70b3516ce23187eb0b66276232ec8a9127d16fe2ea84630c0e0fb41f885bf1156197425248ab89ca118c10788a90fd624fa454c8a9127116fe2df8462910b029c1f683ef1a42349c4428d1a9153075449d45bf8b7e139437087e31272224c4aa45bf8baa181c1f683f10b7e02d432e84a68b7f1fac2d989630baa181c1f683f30c4e23a42b68515025614343f187eb13b916ce2ea86070b66189c2ea83ed07e60fbc47388e9119e15b42a785150a261dfc09581350eae07544b082fd12bd16ce2ea8607041e0fb41f983ef0c4e239c47488cf0ada153c28a85130efe04ac09a87570b7d118e107846312ee029c4b685d50c02083c4ac83ed07e60fbc40587770a9e2344402856d11d61454313813512be16cc4ba83ab0782259c27189708b67029c4b687ed12e1118e2318a3d0b66029c4c187ed1309221623285988b6716cc441c7ed0fe207544e945b3814e286c3f781d5139d118e23185b3131a28dc3f981d513c516ce2ea860107da0fcc1f78a5111260cac3ab867d0a262314467855102b61c6c4bd4463814e289c1958982841f029c1f983f1033e18240ac89f311ae201442481c706ce22142ea81c9816e2522053c0a70392118c0ed820f0b6622a450b896b110625da2d9c1c90a12029c2d98a07159922a6107846303b222ac454898c915707242f0819d11560fb41f983f10f5220a44628a2a915322ac10780a7142a056445448ab841e029c455860b0c122852455c20f08c6076405389810c0e2632107c46303b6083a106c3ed07e60fc410648a9839217840ce846307da0fcc1f78551146623443d3856d148e279428945bf92f60bf44bc41ef87e60fc43d48607105107260f788ab115e25f40f788ab127e16cc4e381c909da274a0e4c1ef0b6622ac4e380a7139a161c49f8093034a22a44f186110f62272c2f483ed0392272424489191b2213fc28f85bf21b6011475d48af814e07bc45589cd0c1222a44f185b3138e161c4f988d7109221541e190c5135922ae45480a70b660fcc1f781db041e28544fb81d9131a255c30481590b0e))) (q (q (ReplayFast.packedGroup 6 0x90c11a9002929f407c11c8ff485cb0b941c5405780ae1fb4847422181461884110894f1da5257632291ea92a3172c4a849598396077a428c9590b1a2b1a3a2c1a710a108ae06f82ec844316242c68c7d0fc631ea044c22120561d1411590630111170e30285c3105525665c387e31709255e4dc8e9c929f0244049894f14e12556922872c92a70fac37149518b9224b41c5494b89de13945fb4949857a04c458545a5826a16242d28626928b118422a8eba841b162410646e38dc62a544a0c7f315611b8e37188b190e222764a287f18fe61fc466546e38c4222743718947128a17cc49981e48dc722743f987eb0fe23334665800d875e17cc00687c70dfa1b8c3eec7250fb922764a1889d128e2514862922f128222c462a8bf315ee07cc59c494598d21fb4636489d89e6250c44e9239128a251e63787e718d12516429832b115e0d4c38988a9204522c64588a5111261f7437e86ea928713cc3f887eb0fe618840f38ccb065633324a0c40510161e340cd493f88f2012c240493d8b6e351a3acc5f70eb124ee0b188dc92730ebc2db85010f8e226c85e491598aa030c57b4905898a1572481caab0fce2a9a472c6e501b2133c25e88e5082a197a46dc1a7256d235e24484d11212066a3c2c78514a604c454548d5890211ec33c841e843b1ec412b821c916b22d414b48d19fce15ea45ac1a30bf2036c244830c82133c9476e81091e8522c62fd83ad0e5e1c944cd87070d82146a457c8af13aa30d2424c849167d033e27780ce915f27541a48c109157073437b48a9982631b43ad8c58913b13bc2728c52912f0b2c328921a8f23162455442e386fe0b8a37bc2bf06751b9638286ff0cbd19963cc8791112d0c3625d830d097d05ae8aa828d0cca40b2059c16b0dee1b9405940d5808e1432068c0d101a9226e3818772910b16246584883858a1e72440cc9f19120ffc65744b98e8a418c25c48498eb62cca40ecab70fda2ac240acb4f0fda2d323fecb510fc62d3a3dccaa109c62ac23d3c7a715761fb455a47a78fc61f9c55943f1802e46e431f81e90c4224cc2f98aad002e2c4443883f1192e329c5cd80c3012245fc30e476f8c9226ca3b4c01d0022052a32ec82b01de4aaa0f7c1ef0c7d005e00c81db155a005c1e7863f016d005e00c81db03d217ec00b8cb50c7f32dc3f38cbc8b4b445c2d243f18cba0fc465945c18bf6068c1d287af209e294433e86fd04e624ac38b82e70ee5005e1d2861b002d153e94d91c489ff3c8c78b85111df90c1e1a48131221d006665b85c103ba31740f484ff060e17042a784890c1e17b43d781a50ba200644058405084624cc3a7872503363a2c28387a113c2242400a91988b83317418381e909fe153c244860f034617b43d78a510846224c89d831b0e021bec32f859d0aab10ac79f435fa1260e3c1af4307996e317418387e90c7d153e3f48cbc860f0c1c65b435f91160d241ef4307992e317418387e9155a31741af8b1117fe254c5a1435f83d213fc2f68b11197a2ffc348893317ad0c1e62e87e903d213fc62e8aad197a183c19585c1076227fc5a18bff01de31042a78555060e2114849877710ea222c1af87d68ba7007421b41ff84fe143206ac0d5005907f60fe81ff0ba51d7e8628bf084d70314378826a8eab1d3c09385068e0f1c0c37e865e8deb0cac0f244ff955a02dc37a84ff0fe61fac65c46f583ca079c19581e883670e5c0d941f389ca07ca365c6491ea918ce3198c2486cf1ec430f84fd06cd18ce3ad8ca68ba7174c319427584de09d41c5409f813e427a35dc7ed016d19762778c9288070c1c0e18777108a424c201887511160d7e38a835e860f0ee41a2815703862114421909310ea2204445830683d307a465d464381462ba231fd0c5197918f620691c48c731ecc880400f80a6084a003c007001d18ce00386428ba7001c3fe4555868a31020f4c55503d117061dc83b7166115563f78cb683d315540f48c5c8b7f22740b945b38a3e24620f4c5bf03d11046049889a83d307a41f785b3155a2c440ec8c210bd60e743d884ad0fea1c9438f84111686170438d8909081a02d48e286990dc21c1441c886917fe22845eb45c18912183c2f58dbd019618cc05a86991066424c2a7cbff0b823102208c3ef095a16cc5568b1103b2308430785eb0b3a2d0c2a7871b121210448e287050ba5153e256871f0e4a1fd43d884890c1e17ac6de80cb0c6602d434c88332126153c5fe85c1187d153e5ff8c410a9e31fa319cc1d0d962e6a309c09323c1176660e882f21b5174e8c28da1162917061df8d5e8b6716cc2dfd0c503d116ce5568b1107de325c0ec8cb7213e20e445d80c30bce139c2d98bff168616ac0f845b38dda34da1ccc5df0eb60e622ccc093162d16061df81570af304cc6ca455587de076c62e41e9996e1f8465e4113a5a607a408943358cea0cd22a7c09309da160220ec0ef022a207440f9093116e10746e1453d81b614f21afc35f0529144e1db82511a0a265227fcc5f0fce316a231cb010edd0fc627784e519290fbe1f680b715590fb665d87ed196d08360ab877a838b03bc1e180911135057e0ab8c40827303cc6ea83f6814f1b043c38570801b185c27d85f30f5e1f0c85e876506da0dcc483923b21b1001e1f68a2d038a0f3c1f88463000e003410689890c0a066c32886570272) (ReplayFast.packedGroup 6 0x1ebc13c826f00961492032c0a700ca045c07386e3008e390431083eb03be231c0678049112609e411b40658dc6045c053804701f604041e681a501ce39041d083eb0396019446380cf046d019636784290c2a001413c826f0cf61b7c1c586c903ee01942bb82210af5045e31081bf03be029c37183cd037e011c72083a107d6045c46342218ab20cdc4964117819e072c07d8101034a074c08b8ae883a718540e94117800a09e4137838b00ca0dac5a58221022e21f40b590bd0141045e27d84c7099a25c405081170562163492f8ed28443052415841d3829e422461341bf8dc6029c0ea861512ce0b740d180471c820e841f183eb03a621f466d80b1045e01e42e38dab118e2ba413c826f04ee224c1c581bf102a0b8c35a862508fa13720e9c6e3014e075430a89670346011c7208621098e10a426e88c7129e001413c80b916b6224c74b8220814f011c05390b10d9d029e05380472162028a053c62103a6077c0e986e3008e33f424885b91c8213542198429059602d413f904f014d0b2e26e83a10c4206fc1f186e90b821684110425b8e2e1c1a0e9c6e307d6011c67e8491079a035c4ab861503a623840ea848f0b7239041d084d5085210c42b184dd04b609dc13f823b209e214212dc80f143e0de429a825a83a31b5434e872c822f024c052cc870fda3222025c2e50f89011e02386e3039a0e844a9804b2292476c36783110cf619dc42987c511ea23f408b807108ee49d44b591a1102e033c00580a50b1225d208bc6e30742012c8ed91490cee1f143678311079e011c42988f511fa188495c86150fb6132426789690ab20bdc2fe81d510bd012e4a980470dc6073426484cf01d2074404380a300e2109404d920b0a52012c1e681d508f2164c13886150c421f6c06f855905ee17f491780cf022e253c40f882516d63cdc56841d192a6011c0e684cf05960744240847d0b260f8443941d18c42011c26784c90dc60734165919325720f8c7a389530742137425288c7129e001413c826f017205ac050897103a112962678615121a23d484242cb92a6011c37181cd0992133c1d080df059611f4343867f0d062ba43e289728597214c37183a1079e23d431092b90c2a1f6c3c687b109ba0b2c4a7826f04120e2c07882b08597188495c8a1f12e625c42d0896083e70f3c48341658b12323a06fc3cf094902ce0618f168093189440a40478dc607cc024804704ee037c8d08fdd232645241f58872808f1b8c1f180490dc607cc7a380470742188429881df000a18540d288e103a602cc1c58165040e0b2a298c6e303e6464c8a48f47008e0e8414286f90dc60fac138c8c7019e253a12dc0270fce2214627834710f1009e6008ccd19362c6c0138cac80931b8c1f186e303aa07cc02480b504fe224c053c973102a0244312865d1295012630a81d50092224c42f40499e8e464c1d0804914a217ec28685c10a6213ec05341f38c2a011c37183a10c421ec41e788530fb612e438f883504b609c491781f301be46844b9847f87d60de61bc87ed189a462c60543799812462c62541f38e3e185437183cf0fb620d431083a1008e1ec4429825b04e248bc10484b91f760a148ed867d03e625cc06b83eb002225ac57442718d66077a12dc71f0c2a1b8c1e787db0e4a0e840ea835d10bd07ce40a825b0fda2c7c60581f3193d096e64d8c0903e62c6a11dc4dd0b49011e137825904b60de41bf86e307421884125823b08fe464c7a39149008e077c371826f04e609c41bf83a1198e224c3b683eb05f5011e06b83eb05f2011c439cae9118d11fe30a847f04b60de4483922f10bf25cc40a80cf0c4b18140e2850b98161fb4604447f84b60de4483922f04de0dfc37183a103a60fac17c847f10362ba44b9424b8112214c930423b84e6096c37183a10476464c39691490a1609bc37183eb0495142e85e87c50be6480a125c0cf129e015a11dc26f04e60de4310885306aa22fc0ef88930a1608ec2be8973019e092c47e85a58d9e253a125c0cf102a181443989750b4a189211dc6e306f209c4137825b120e22fc31083a110a60d540ef82731126142c30a87db0f1a205c4b98ae90d9e19e412588fd047625d240bc0a3102e23f42db885e8a1718543ed885306aa45842b2850b12e525d665787ed195922fe37183790742214c30a87db0eee09cc12c81d501ae074c0a8856512ea0c543e291d518020d544bb88bf0b1221e41a3834b182122fe5878c3d183e22fc5fd497796c62dd45b588bf15a125d630a87db0eee214c5de89750fda30246258c2f117e2c6a4bacc0b163e313445f8c3092e72e943f68baa917f0ef445f40a5a03a40047b69069046a0b5405249718f5e17cc54c42f78f620bda013c603004d25b62ed80208167478c0b280d7092202ca2bbc42f0d3e15da42fc85f037d25ae93a920b05fd07062eb81c1164925a6240847b0cf245224b3d089039a01ec0584965a1122c9c8424963974e2b3c84f8b8a92c33b4c7d4901c92af238489e80d6925f10a4497412981a206d40b381288c4b2fbc2e18b328a17142c31282378016255c75582371fe9255e1208eb08a17255c4dc899e8477258411d895712c608d474c850b1d49258e74a850b1d1108ee120823b1f9a3f1c2858fc292c33f3c4b089b9046e3ad24b0cffd1fee142c7f9495f8dca102a4a7c00b129e)) (q (ReplayFast.packedGroup 6 0x168e27287e7185e129c5d2459997d21f9c5f045938b8e17d22bbcce51759149693a92e289fb293c0628ad6897317ec449816105c5125631089471ab21fcc66642d985b22be212dc495069646920e0cbe1004232b20dfc7810e19037e3f38b1a804f009c5fc80df0c2e088401385d7037e242c18a85fb008e13f429281c115ca164c5fd41c189c6139454341bf804e142a06fc02717f2009c0df804715122ec427280c503822b9444986e109722fbc4478bfb0b12096c06f44b989ca2d8c253c0c519ca3f8425041c189ca31c441c882301bf33945b1404398121f9c6064027804e088406f804303aa188c2eb85a3167a07140e040df8bae2a82021c5d70bb62c12013c221004e011c32780431542189448585fb179e09442bb8b0523360dac41b86e110f6037c7f8826f0eae12e460c40438442011c32788530c2e19dc3598315121617ec363804309fa03142728b1b0de2096c6728ad080870314128869118e20e6c1b588390dc221a47f882650eae31c441288e9106e21ec41c88bb1046031427284fd19ca166431385930b5630ec25384b900851b1e48585fb0c2e0c5402385458a8a2f5456f85a989ca030c2c9c13312da18742d585a9107220dc45d88c90b251ace110864f0cee011c2fe8029102a1acc0ea80470e1e031427280e31e420c76378831c8d670944272869118e20dac41c86f3104633945d34677903a242c2fd867714ae1a4455845938956164c28b4677808e2a02327c0271942088401386770d6600a432781d516a1193e11080270c9e1acc590867704a20dac370904f09ca31c441c882318ca03a4062859919ca24bc5c346b3804e2ae233bc04717d1193e013864f194119ae3798cce8cbb2fac35d8be48c9f0884013864f008e2fa43fe82510cba0754590465d873618543798cd08c9f009c02387a700522fa22c9c6e10b25189664f87ed1935185663880c9254d17f65f387ed17c117d666687ed19a1009e3f38c9b0442011c2e383a50bea07543f387cd04e2033c5f08b1b004e09442f9908306d517063f387cd04e22e940678be11636170467245f5808e1f9c3e6827117c200a45a645c78fce1f8c66545c19742207a2d2c0c501862b7a2c9c7571fe115de6508853187115162c48bd48a6329546388a7e8a4b149406180c515a9149653c8a4a8a3b227c52d80c9150913f62c48bfb161e2f543488cac89bb12244af44bd89f624e2067c0cf0f71017e018805e81133d1c04440df81be390225cc39712910d9e0d28366894b1a6c49344918792147223fc7b309f9023e122808e864f22748da4249864e09221f8c04707e111a623490f682f319bc0bc4191867e06421bcc5851fd908a607f822886d70e6c40c435d8c12193a189c3b106b90a6e3f98c9a814f42c405386a505350b9630a88d085c70eac37587c685c30d241c783de841b312c1068cac85b331c45e342cb8fe63022010c5d700410a4e63884c317650086064802084df0eac3b387c484b7175c40f8823116e23b425585ab0c4d08864a1889d128e1884110424b8fe61fac666423b8c422274110c6f503cd085606a91ba83a71cdc2864117842a014c027850c81ab011406a4089a3261e1a023c6e3055e011c31092b90dc602241e48221022e25c41258491039a01ec17081d3020d045e04483c90c2a422411d81ff03be053c149816d1856045a11dc089069e24e411d424ba1124ae414981df0bea096c12584d48477022430a908910220c842bd4221808e0224429826e842f1f9c55840478dc60fac1f1862125720e8411087af10e2012c165823b008e13ec2f9859311fa223c8d690bd0f8e096c16c892a808f011c37183eb04420f8c31092b900960b2c438823b05c6085c23b8312842f1b8c1f1804707d6088443886212572012c165823b05c607fc0ef8ba3250a0dac21482e50622085c4ac84d485cb1e4443c82e5120604cc52b41ff90e20f8c44985c103fd0dae37183a1008e0f8c1f5861510e2188495c804b0fb643643c9878d01be1c1c3e2867706271ee44a742e59ee608f47ac42e38f7208da165c04714e50a4e47091f112ad09c655887e7157109be02387a684b71ed496a4221808e2072053c42923e6029a10fc3130d8d029e2148615216224bc7f3895480cb2ad42718aa4808f1b8c157804680931ebc44985fb04b5011e3718047014e067c44a84290c2a188410f88710a1625cc44a80e9033e1c541108049102a13bc415884510ea0a4c10c8c4b10a60192110c19f085221c44b98895039a0e840d283cd020203ec1f582210622214c1bc422188fa2ba4206840f000a09bc39e8212843f486447181d501b2103c86484bd0b6e1bfc38280df0e5a1a9433540a78c4208840ef82710146185437186cf008e21c431081a5079a015c1658953039625941bc8ae912220cc419b800504f209dc1b582c5058e1e6410f90a10e3a239405342cb91c2022423f4271844218840ef86e310a612e43d880a30d9e011c4388621034a087c2d0898712e6264c56d42218dc6011c43881d504420284275804900ad088630a87b11169082e207847c83ef2d343f38b50837f30343f18c0a814f16846d5406599961f8c666404b8f5e0e8413c826f0096413c3e2838b0416081c2a240478dc6029c03280a300e2011c04d920b0a5210a472083eb0396074c1388477042d045e49c857a8097) (q (ReplayFast.packedGroup 6 0x124638580ae87f70afc180413f8f8e42f433e870d0daa04fa1fcc59521cd0e2e81d906508ae3b52156c25707a2220a137c1a3075a08720b2c02105360084582802700420ca41f791b902ca202c1fd86a5034a0e941e787b11b7a4b6c3d087490ea23fc41c582730e19059630f831504de325c0b28c190c020ab21f7c0210c490f361a18543098509be3d883ab19320fec1a7880b0dba1e5438586eb04de1a041b843b387662b9c09a8afe876704c40998c16865300841948ca086bb13bc1bc43298042129a149c1b91065092e54780c11775033e0138c970043188401083dd04960a4c067832b064d033e01380210fe632dc3f985d7169a033c1ae429380421fcc2eb82930652161430087f307ba18841938b1b111e32b46cc882511d2033c31343298b0a180458d8c2f055b033c2744293804e00843f98cb6832b0d240ca402180ca008414982ad05b30cac24a42938042009c156832907661f9c27182d915ee138c2eb871d0c02161431388e711d220942b6829318e216ac4478bbe85b3175c3749209200e0b621d9c3290042175c0138af518b62f0c300858518e22094474862709ca2a4a194c2ad00420194013832909c62bdc2eb8495126617cc6018c5d0c02189c47388e9104a15b42d58c588653008463442ad913a008603281d50042138c0138065055a0ca41d980e30c3e0c54310886b0b36124436f8f1c8373233c8524021804e019415683290766038c30f83150c4247742cd802114ae139486f8f1c804318842cd91dd079a180401084e509220e6c37f40218c02175c5538a7f0a6203240108833106e34a40dc43cd8bae2ab42d48ca48767202c3bb861f062a175c1f886010b0a0ecc271862711ce23b44678823079a295c587881302a20da407483f915a10f36476882311d215b441288e70b562aa45ca80c3241d0ece58d83f10b0a187c18a85d7156216a46564329804e1ba419485d70c7e166406f860118e22094474862709ca09c2194c027055a1ba42eb83f10c020ca427187e70c4e23b44118271175a02442e043298dd20ca21bfc833037220da194c3f10c02175c13884e50c4e239c47488250ada037c26185ab0de5037e06f8b20855b01940ea80650bae009c2c982ad09c61fb419481e90c02161431388e9104a17f46388b1e86531fb427185d70c420fbc30085850c4e23a44758825106216142eb8b1f103a130c79c8c3102561acc4b985c718990ab601382ad03d218042c285d70bfa2c6c638882511d21bd431342ad8dea188401383ef0b0a18042eb862711d620c447488250c42009c03283ef0b0a0e842c9840510161a941e681a50bae15dc40e846312c60dfc12b85c71896053c38d86b302d20d3c1988c1b0243206c574406580ca46e4259846f167201948dc84b308de224c528867d0dc20ec42fd81a30f62175c01386050e421c3436c86d70daa1cf42718c5d0b0a0564313877b11ce23a41d983c32126233c45b87d9071632a43bb80e90aa616bc25580b50a1a048419482ad17e51cf63d88c5b0b0a056430d8fe50fae17441d9877709ee230a390c065237212cc23785d7004e1c8427188930dfa294433e83b10346219c62e81590ef60ecc1e183bf17e630d412b883b0e4e0122390c065237212cc2378c68896701948dc88150dea009c25980168e3b2f04348875e8dff175c31388e9104a1bfc6cb8c710e0b223c5ea46ff8bae189c474882509d231c45db44b382b216142eb84b30ef51bd6272881c8aef209458d84c3185d12ce1e1825fa18a142a10bc2af0a15019625982170aee125412f84e500c9097e01380170dd22d142eb862711ce424c0138b4503ee215489383c3189e010c12f82708aef12cc01380170dd2175c0678576842f12cc01386e9168a175c00b86f509ca085c03246f5892a189c473909303ee21541e182af008515de0fb8159078e1dea259c1f7004e1ba425980270b26138c31f85771999150e09885428aef0bc442083c70bae2c6c2bb8fc90de732b44478c2e8dd3161431f44b3968a18fc0fb85d702b2189c3bd88e906b60f1c4128b21096609c2371c15b0efe42920dcc8c9033a06e236fc0c51a750556423893702a91b1e96d8f528d670e840b48677869e480232ec3a102d20d3c881425982b6056452f42079126068c1cf8b130db212e20b4c7b1074e326412c83d5057e069483b8209040e1c2c0b48d8f11560da22d5c19d09f2365c30e81330b55193e35284628c070f7491c45f58e8a052a2e3c15b0381170659080c3023116ae28a83612575168e07983f700fe05ca2bbc56d104a16142eb84f90266187491884998932145229acc0518690a6e14d8c54838302441a38196804f009c0e085350a8b431465045358382129e3f38c9a841b223c64741c1838213943dc41c18382009c86284948383009c10681d5218a011c0d285d704e2164c25381c1164222142d48cb08383180c3f381c101bd129e1d289710be6123c82781610a6912462eb8545150108360138621041a124430b83d918c21f6c40a87210e4e0c4c0ef449183ee083601390c50c4208340f244678c422f8c32e420d804e09c4023825f008e16642c984e50c0a08346279127108a208c2bb420d89ca011c2eb83c70fce1704106889308ce1b842d1425f8b32164c3d784e52372068c4498a510dc219f4386825f0922168c61984a71759) (ReplayFast.packedGroup 6 0x1f5a0b1c7b30e2d041627e8aec81f315fc65640e58dde328a06bd1fb01123f9a050cefd05aa3c8a032d0f31a75017e28e8aa480af1dfc57940478a3e10d2013c0c30495008601080271162011a010c027059a0abc010402780ae0fbc02b82cd00420eac1948027057e0f642a9878909720592013c0570652009c166802102ca12e429b86c680af035c02b862103ca17dc1d587c70eae0b3401080a11b261bec171888f0f5e124c02b862107960fac0ef92b904da3de407286cf0b42028c4b78065002e017c15f8163044e125c9008efb04e22ba4095821112020de45be405f82ea05347c78f7f1f623e6473f845900bd0196166802107d6188402b81df0756364c13685f70f8e1d8c37d82e3020a0194394864081cb0eac6c982cd0042188402b81df04da3de41f583cb01421bec2fb82e30f8e223c3d7849301ca166c00b80f907ee089c24b90ff0fee1aac24040f9887218840ef92b9050e05d40a68f8f1efe017c07a809b00ee3e1c7d182350ff1017e0d58e7f031209047a781b505ce49ac02f40e5859a03e401040a1911e21ac07280a082772c6c3f68b1e826f312c3f68c4c82430e6c9538e44820b191432385a881fb1224205406581fa040c03240f9912a0a9c0cf40cf888e416202fce7f1e66017c780405780ae15041668021020a0e7c06785930f5e223c19485f70f8e03e448b40cf87ae0694202880b053a033a082c621064e1b7c37140f9891206946e640cf8e4e118a032c1d30e8e0b0202bc0cf00ae01940f4820f0c7d019603280d7859a0084862859280cb0b3401081050bee1ebc30c82cd00420f5c0d2928d09120f9a02bc2cd0042188400c802703ce0f5c09d826d01f2123406b40298c6e39fa010c02900ca08ec09080210786015c0d7859307de05642c28541026e1ddc3e488c309ee18844ba85f12572078a09bc34f057e0f241cf87db01e604e42e2848b026d06be0d7832910e20ad20d7c88f039205940ff820680af00a411d812100ca00841e18855108620c40ac858503de09d40d787a70382015a13ac3ef0a82008413a85f1079e1ec41f786212572186c2448e410e4a1c7c2a187da84eb0f3c1e1897507e61f220f7c121005215040ba823b00ca00841e18855108a21d40ac85850c42223c2cd81ef06521e7c37f8fb304e209441e180ef233a0a3c3e783eb189e0c2c7c741ef839211bc0b24021902a00840e481f68043008459e41e38f62186c26c413785f2001413a918e80cb0484279404780420a6a014c1210052011c24983dd00c9011e014804707da325c2fb81ee808f011c09b41af989e1f8c62640a18b1222143f38cac808f00a411d8121035e011c01383c30c0a078c3d38dc301de119c422825110ea0a5438a819f014213ac20841e3804e18840ef85f9035e0f0c30286ff04e2413c5288dc301de1bec375884510ea467438a8489086208ba0d7c0270c2e152c02383c30c0a20742fe8fd31b8603bc1288e42826f00a40908815004e17dc48581f6815302a40164029847604840148cb70fe63172014c62103c604dc0238be1169a125431083270bf6224c0d78029128106be3108327112617ec0238be1092a2a4c014c02905361bec3ee82e2826f1884193888f0fe62ce462c85d5152a13bc43b85c2818f031c09b81ae8477048411d83dd052601945fc42938a160724021423b85962fca090c1210476010c149802117f10a4e30f854b0a1508ee09082d917e506e63f68c3082430484546823b0372187c09082d90c420594609854b18621aec617423b85b204840ea8c12837304840b4cc330fce30ba0a7c2931b2d048637a823b03aa048430f81650a962072090c23b03aa0ad437a861f0f6206940b28121029e1acc32e812b0a4e1d5c2a583f119960d74657414f83aa059430f854b07e216143008047034a101440587250eee1e8423f8975189a053c0ad81b91059053e62685c71755048637a823b056a07540b2861f0a960fc4023839f034a188435d840510162c6c5d28725029e0e74385834f02d21acc1fb8121092d1c2e2c28c4b0f42056c1a3847f216e25d2293c527123108ee11d86f58dea12540ea80de8e071dfc54846ff90e2166237ac3290b260eac4388d930dc209c4379c36b0b311b7e1d586de8dd31fbc58d46e382ca0cac1944603808a466216cc7f107ba0b6430146df878212521b5c25106d51b7611b873f152d1b2e36585068dab1b6436a423984721b74121823520111b767f7823d1f9508e68148fd904723fea36cc6d9128a0e2a36cc44f08b6117475f46d79daa2e7c2248ec68dab3a14769469f80aa106a313c08102e518960be8f708c2b047c8b245f38d4a197a2a9c5bd0b8a154c4264145802205122e0c7030eca266a1fac3f50266178490645698c0e1b8a28dc39b0c29143e0b0923e87ef0d3c15f8c1b0d92490434f83f682c70eac1ec876702c50f9e2e885690ee9039607286fb0e0224ec41a87630a3503962fb8d4b01ca1d643b3872711b90bde28782f682c71d8c2e0816321fe0f9c11386ea8b8317dc36083e70e1516b645c91c48b571bec380870a8b531c043ac45778b0642da144c88b0b5a0a222a9c6c10fb5045e1d885fb11b2045a2a1cdbd019514ee90191048a630e743ad81b112624ac2271cd310f9e34d2259c3ab0fa112864e884d685af391c250415582aa0b5a253c75b0a75))))) (q (q (q (ReplayFast.packedGroup 6 0xc7618c84451dbd088e0058d8704463a6a18cc307019e116c2218eca819f117c22e80ce86171ec40d943078dae2e7c230844b20a50c163f48b2085eb0a4464342c185822de2173c3a707f50b6618082bf06ad0ab62978614851b151c80d428b88e21b3a0b5c2ad02d60a3414542d7886610b42ce42d58ac2119496642cb869a0d1c61a42c3a026408424e8f12841f083c05c42c1869a0d145ba42bd8d06270a159cb4d0fde2d3a156c16b055a114c21d8eca855b3afc223903085530e4c18342a1985e04d4586429d89f6140c0a5429b8bda1f4a149c7ef19110a463f48c8a85131fa460641c78b060a420c8c60b078e396c0e3411d82ae0474144819085230d2409a8538851f0f0c3e4428797c22fa43f08be68507046484581ac849b139c12642758bd6153c60e42718c8a2f32136c5eb238900a61368029031e0634733426d9cee3e3c0c58f4884cf14740608b0881cb099c37880e484cf19ac64e425d95b21bbc58341ed95ba0c7458141df82b2056c59a41719b0201a46bb40eb8dc216f41b987cb1a0201a46864027855e0c7c08182a1055e03ac1e582a702e2009c0d38373070206a40d2802d02e60b0c8cb92b90e9247ba013c1ed0b9e0dcc0d185c50b7a0e0487f87df03be0234370825d002214946a18319025e1304182809119d2335c1a3802684bb238c13641df834a069c94f81df03db0dcc0d183811991077e0d281df09c607b412e80c114ba299c9368aac84bb068c0d28abd158649b456541ed834a2c8c5a9926d16b1077e0d181a5165a2d7c53b8ad31a322dda0b8c0eb055e0a9c15085cf034e0dcc2e283810b9606a40d283cb02e243fc3ef929f0af601f4016832f04ba0b0c21880a3237e29ec5d684e316ba077c0608a7283bf068c568417191be158415392a281d70abc15382a10b9e069c1c081a5079603ac18f8331066601e40b9856f045d03ae15792b9063e0a9c15082af03be06940d3929f02e2028c0758d7f1a12060c6ec40eb834a069c94f81ed034603a407f82670292015402690db01d629b495187350646274470440eb958a2d9453580eb16f5099e0d281a7253e07b40518739056107b60d28c2f16e62ca41a188d282e310e415782a70542077c2e781a7034617142de81a5050e040c3d2927902e213440a4846508d611b413386e11c7a00bc0f68271174a1cd40c18d7684e306246b141ed9b4a37646c48dd10cd21cd40f6426781160dbc6fe8d1d1719077e2e781a30b8a16f40d282670146077c962927884cf0c7c133426d9a86477c53d42679a860aa453d40f98706001417c40eb8186179427380f8812b025407542658c1205642bc425f81de0f0c8cd8e392339008601082828403008410040bf804202fa128c02109e9092e01084f08483008465f423b868a055c1dc80ef0805088619390810365086e6098c310fde30ba10bca57151a2aa45508ab10a622ada108c48108fa083e2cb83e0840f43140d941fd8dd22c7a0fdc92300aa17620fbc675046107ae3d987b50cbd079603b843683ab131c2ae41c98daa07240ea838b08a6410a0eac45f198107060108c80837321245a741b3836606e43f787e5199906e663487e118dd06ce6658cd10fd231b20b4c60f0ba104ee06286f104d102560108094826f1dbc28341178e062ae2075c021155d02de01080b681bf1d2c28340a581863282042c48924c5010e15780848043088401080a501be010c59980eb02d1037e0218169218a037c05280430476045c43883f1183213942eb85850b85045e06f8043047620ac420882502d2029408b91e908de2baa08bc0431771037e0218a8c814b06e4021c0a50c420704052813701be075416680a50b260ca4438813701be045c02182870b3209c4463834b03f60fac0488e870366035404d80750fee01dc2c6813a836702447ea8e8701aa028c04d80750fee11b421c813b9f823dec7e88157094904de0528593074a0ca4138813b118d010e052859306520e941388043026e037c0d981d583aa07da0d9c0a50b260e94138832910e2166412883951b261b84415884110ca099c0fd88c6827702946c988710dc2166406082d723d104de0528d9310e21b84379411d867e084202bc057162104166d082ec81f342340d940ed80e605ca052c0a50c420c9c076832b03cd03b631081e5014b041405280eb841e1b8a052d0c5020a075409d881d080a1c5428580a5026e03ac2fe820707e103ae1de82bd072e06748f480c104a220cc41c82f510de21a42d887ab0f5a4674148826501d203ac07681eb04360da40fe81510239029608281d50276207440584050d4a214c3c781e907de161430084e909d6029407c80fd09ba1b841b585fc81f320742c2813b0c0213a427782cd029203e2082c10508de46e2082c3cf103a205408283f107de085c31184eb014a186c86287db0a161ddc1e185bb0f9204ec29e8974842f20743028973038a085a082c8150bfa097c40e882b01de0f0c422887523a24672013c027020908461c792de81f31504310859b01f20b34389897502623dd43ad8cca837306e46174207826e04ec2ed8585040d07c60f88c6e840f056c1e641ff89f2129a02bc057164107c62a0853480930eb402441ef89ce07c20e9c5e10565031e2ee80c6839315f436c41c1892a318a0d7c1a7055901260d180488357186c46b41658746) (ReplayFast.packedGroup 6 0x489a22dc439228d115e21c86c4849710e4125411188ae044222cc6b90221115622c811088a71154088445189c20442227c4ed02211136229811088971144088444988ba0442223c5870221111622681108887112c08844418892044221fc447022110f622281108877110c088442d88820442213c43f0221104621e8110881710ec088440988c204421e6c45f02210bd622d811080bf147402f4001888a0002033c06707990b8e17a82e288071cbc04a429b8ad61d5207cc37501f1025614d809487ff12cc04a437f8bba0dfa065c1eb01950fee65087e5193d0a467b882911df90fde33c869e828b00740a2435f80321b4c0f44241831a102211dc44f022106462c58110812731a40498191048208ec5584191a18a3022049c1b318d20d7c0c88ccd1562450c42188050756223c6568569196e024c1fb419186be0eac634819115610d7e6348c2f06be3334862811d18110d7e6178c69077e0d7c8a143f7884e09020c8c3f70481024e1a2824102ae15f42ca81110126064466683f7947208ec60441f5a17a07d43e143f38032413c0f443f1819e05ac2ca8591082d061e0498110830b141439141819f2240940c28eae805306040c3802880bf017c5e943ef8c560752149c1d5086d073e0e782931cba3bd21ecc5ed13321b341ec43ed86922a321ecc3ed14a2224c0eb81db0bda266431487af0d9e165423b801922921b248ea850f24061f5c1f783a701220ae41ec840706ae05d47548eb70a9a39da1f7cb79175a1fa45d2406f80de49c21f6ca511126076c31487af0636223c2cb852d0ec220fc350826b8222096c1ac80a304d50f6614a840704b50f060998c58830300a44798181030a39a21dcc6af0d4605aa0e4c1c90906044206fc4cd03aa148406f43b596721fa45a8439789be044206bc0d70e4647ea1c6c7e919610d8e656813316350ca61948ba4830f05fc0c381831cdd0d8624f8bb4863b158c0b542bd9fd20af420d42f58bda025216dc67f229d00ee21484788003092c10088c1000200ea08bc11715590b2e7548f8b02fa3d6a155c4c302620aaa160cab715721f9454a429585960b02149c10d0216393a135c397225e3a9c223900c812f025c08840cf8902033c088425f85863c3424d8f0e82d711f40b58110849f0ffc08841c38a3e24f20e0c4890c1e1cac489858f09ae040c2b341659126294433e89a107aa17b4308870d02c214dc0b287d70ab24b6a0d6c39305e904be4d383650a3504460888c8b025e0f64628412f990e2a740e081c31912076c57e825f10e22f241cd80c1035a20cc849812e835b06b430e8131049d04be0e081c31912097c0ec8b3b0222322c61084890bda1ebc96982f101d231fc78a812f1705097e0e081db15fa04446458a9d03b22cec3058c7503de2fd41578bc9073609340488b82838704443f08c8a82230704088913302220f6c0e0880b153a070c2f58c8705260f04438832b09660e345e48afd182a0304154813106920d8c1da81ad186e20dc2d5887b05b61f0a0e1ca9d02220f6c0e08c75038632242f68933065612cc5e4839115fa30548688839104a21a444682e106ca09ac64341c38fde321a088c11115fa097c643411183862cec0e081db0222314212fc1c318ea2cec0e08a9d0222030c62886d31912427c41c88230c6a0ee2127cc15111e31e20e1c1c10bd62cec244831d0fea12b41e786d303b643143bb87150d4a2a746448afd17ea0e742f383c301de097c1f68bc9182a0e840e18841108a209443a8d970d320a5463c80b5049e0c8c25f84630dc202345c141c381de0f0c6b681c303d2055c1b0431d98a212240e090c518422fd454e8c8705260fbc59d81c1063a16721f7ca3f0c221ec418d8a5103b90fb626d8833212621fc3de8c3710a631fc6b683b9a18a2fd2088c11115390bd60ad83450aed05ce2db8a9a824b29745378a65038e29a2015c02b1e99020684483370666020409281728523128c24f8f6283cf224c7f891b703cd04461ee8c7505ea2bf40888c87218a0a4217ac3b918ea0fb40888afd0382321c17a8a0305250fb61ec90c519150f663e682f487730ee45fa81c1190e0bd414983d913410ee661b81c104760bd2088c3b90726179406190d110662094849888d17ea03bc1ef8ae302210e668848e6086c3214c61b431d90a608ec61b431988363f5c20c421b873e19da0d8c1b112620e620dcc5e50ada20946cb81330b0613e41b084990ff500866188021185e086c18c81b9151a0c7457587e1186612b438a83cf0c220e7460f8d971072208c41990930bbe43145f783c301de097c40486130bfe070c5dc8633182a093c0a883a110a6165421489510ae50c7610d81db00410c660ec8020860f019c47883cc819f0c1c18c80cf063a3b221f3cccd0996312a133c26717550f5e5a887e1169d099e5ca875b16d505a62f5848902d1017e131826700bd0c2e3d7830a879b1a548e443a795620e9c54a4135826204d458742a1985e04c41504291852231421dec5e915310e9e3f48ab887470e8c1d38f7b030a3a1a1d3c187031e39d21d1cf7f1faa060c7464397a01e40542208eaa871f2a541a28a9087171f1c85e816311350de690187c686df0eb4577436b8fc22ac21aec70113ad0d360a483591ec10d2e3f48bac867f1fbc64f432f9dce1cfc76a4329869a31a2193c6db097d)) (q (ReplayFast.packedGroup 6 0xf348204061817e17ac380863c80a702fc3078775054e163a021c0bf05020b02014c7af0e261ec4133825f1c9900863d787131a1e337c09a8020801f02fc2f781d7075a076c007805300524af40218fdf052e0dbc0688061058a06bc13781b280c302fc90d835102ea191427083b90836165c20f4043817e010c32a4049a4f202fa021c0bf0086076c01483ad001e095c0d1806107a2089c19686291fba445402481b280c3010c01483ad001e068c90d865101e20a62021c1db03460e0c3d8837d013900a605f80290ed2076c0078225115e0d4403f8083003a014c1d681d70346010c35a859704d5010e00c812500860a32014c00f00fe076c112835100ea0a5c15888af01060b2c008809b005210f421f910b1d5d00a605f809b001e01d414b807f03b608941a883ad03ae3f7c0148597019a018204dc0bf001e01d414b807f03b608941a883ad03ae3f7c0148083034605ac1ec806185460882029c0bf001e076c1d681d70bde014c7ef829706de03d4030809b044a01fc1a880290b2a0c64135409b817e0184094921b0c8a1a8c1f84061a502020c0944053817e003c0298011010601fc3b4829d0b221002029c0bf00c2183400781db075a075c0d180d101363f7414f9115017e026c04e8897058e092411385750296014c1d781b2813b095c3ce81b28137095c356921b06160cb2030c00f03b60eb40d18015003a140c09e811f00c202fc30686ad0d5e15ea030d21b061613aa014d2650051010e779821c801f076c007820680733e5c7d084271f55003e007803900c2010c32a80be808702fc06a83ad0b221654021809c80c302fc06a81db06a622bc1d68a3903ae028c04d8077024a165c021c7690cb63f7a007c1db0086003c03080bf034605042cb80cd07b205aa0a0c14104d5018605f800f0072076c1a988af075a28e40eb8061024b00640ba879f0519018605f860d019e479c25e8570801f02fc109803903b60d4c45783ad1472075c13185ef024a1a2432286a10d5610bc00c8175001e165c1bc400f8052003c0c08ae9074613643348f931d6e3ffc0ad8060824b02fc2f79279017e076c1098595003200e4235859706a622bc12b81d71126012413f8279054a2ba40e78124842700e40ed8353115e010c0a08213043e1472109c14106a622bc350851c828302fc1d680cd02820af201cc0bf0aee076c1d681d704263f7c13f8038842702fc2bb81db035e068c12b83d1075a18e40eb838b02821704109825724ca08a21c5c0bf075a17bc0d1838a845308a41d7457783b6081a1cbc549072e2a822b9d0db017d076e0ed80be873f0e7c180456f92ba48fa2b6c9350022442a2b5c76b092915a60c3844f02310f5e1eb8b4c8acf03bc9558d6c816f076c05b4535a2fe1a621cbc3970a6914560d481a70059116e224843b04763ae2216c7e915610ffe070927e87b70f6c1ff43bf877e18ba064caa314b2032454142f18b2a49e20dcc2ed0cb100f62c185e1026613e4303819d02b20f1c1788fc90f921eec42088430ef220942b68831100a187428a81930aa206e4337803d085a116c3ff875c84cb0f1c132455380fa05aa2a7c5e90b2e14bc28f852d17b114de0eb80be8a6314c429b454b8bd6228a2a4c44f08a2326a2a3cc4d186a1fbc625454398b232bc3f78cac8a7b189427745398a7240e475d8443205914e629c8111085a414229ccec708223b4a29bc537207914ae26289050a5514de82a842d1dad10160ad84048a6b326c2288ab08a6314c4205843f1d8114c6819844d1d99149e1e68361124241e216cc2d906b11496738843d1cd51476292851d089a112c7574525a01e3aac22a901e8a3b3a9c1e690108a173eac2268f9a89fb214c62544fb9dc210fc82d44f79b2e20dc46484f303a513d63828bb889e71d5c04a42c38586415c76d842d207d13c6836844d1dcd136e22584551dad0d86226844920890b0e1619035087e3b0a161c44d09b5097e26c8b9a84bb0b0c1b0825e83db07b456f86f104b9118e23187da89df419c82a8e8f1f5913b60c88aa887f70fec62a43c187822bda223c5b50b6e46042b84405888e061c0cb4335a03e403c2139014815f17ac05785ab0b5a1c6a07dc6110f6217ac0d284890ba210144058559099e1a943a787a10c2217ac0eb871b01f604040d583350b2e103479691c5002a1b9406e433587b61674176836703860cd40b544eb84ae0f4420385f489d3133c44c836889cb11b42358ae889c7165461044e1836a00a20c2c0ff02d206142c7448189022de226fcf1d1ca2102478f44dd9e2e3c7c2298f1c89b73b3c2058eda89b32dd43bf8bac89af06d48b244d18da2116a037c69b00dd12760b984008003127400044cb9f561cfc7da44c19dd641bc21f906089733edc39c8faa851b246c14690170a9a409a146c549051912ce008860f016214a42328856895b17ac13a91c508ca3f12253c41902d512962458da10b7d128e2d9859c893f165421491b28933486426a846d10ad125e05184511ca10e162ca8384892b1d242f9448d8d4a200a241c60902b2424c4678ca90aa203a44ed4481975a1f945d5447f996e11645cd447d88c22ac2237cc9b181233345a68b1b013e332a22fc45f1655119e1c9824c88c7193c86c43af875e1c1c688446188b229ca22fc459169910e621c86be84a310e4128445d8872) (ReplayFast.packedGroup 6 0x604051852d0a3e010c004809b030e049429783eb05ce0cd4183844f007e00bc192804705fe0b44617430799f23b6c67b8435060d0cd61cb8fe91db60c1e034803e85cf104c2458397056102b628f813d0ba223dc056427d80d2343a04bc15b0d9e14b40218181001207a4092809704fa056c05182e708fa3a02173c09702b6028c1738d0119ee200421e8cf285cf025c04d851f02b6028c23e8ab11daa340c1978435072d09f60ac8a60812f056c04b425b887e11147d540438a5a04f402181e704fa1f1a021c04304b6068c28f813d03c606ca12dc04303660d9c0ee40b98252118a021c52f0a3e14b40ad813d0172096c1ac835705b2223c5a482e706e60dd41d480e300ce010c19a83fb06ae04a416f830704c10cd62d2849680870d5c160804302520b7c183d2690ba20774264836884b70a2c0ad80a30746096c1cb901f07f23aaa165c18714e50a8e7558ea9087a3aba145c15b0d9d08de1fd84810582114411b41a183420cd20e1c47f02b2117a0d7c54d1d8d06860d0840b089640620d0d011087a403201fc1a1007e14c40d78921181e014410f41af835e061c145813d035e10fc2219067030200fc298852d034224747b8851f1c1e022c0f3809b038617440be8fad0cf2087c247910b091605dc09282cb05810a2e01f8531034206bc82a8449051613ea0e1c0512216303c0e184b4835f3b5c0d7803f0a620684766843b09f6341c04582a300a2303c0e1809b09690a8e10f81af872e3b5a0d0c03f03423b3476b843d1dcd06860d083cd087e417a0d0d06d088a415201fc6cf007e136c2784067830e025a01fc08b0342019c01f822104da12240a0809d0b661574213403f834200fc033ce2d1bd619e4398403f835e00fc81e8067098e3cf40868097812e29ca033c03f035e40f41b081a1209649747ce81410116019c25082a302fa14ac7b242a3835e40f4078836080cf022c183403f828206bc0d0808b007e019c151892120da1124293830781e21572033c08b143215b409e906d0ba2112428f9078807f02e40d781a1098e131418389e7143215b4836864d089241e429692731fde3d1483e900920fe3ddc0339099007d0c1e2dc81af034210c40248e8f030249cc4908f7702fa3ed20d7c1a11d823b9c33c8307082e106c09e8011126a06bc0c0811e860f19e4683808b043e05a4028927b0a3e08820d0c1a11d820c1c77082f51dad0c1e683808b060e158400180f11dae24143a08eef1b364a5a183cd070d62022c24189e71d42341c04580b924e62864748864d1ce604f4296851f0282133477885d11cc600fc262884b060e3bba0d0c3cd07ee025c24c849d13ce124405c9273143204f4296851f1ee205f41e684090842022c7079005001641d427784cd007e1a9c7a0884b20e623c40d044918116124224ec3cd0812108404581810aae12747078168893b49cc20b86450a7912661e6840920cd12467078483884e147c0b44427843e05a4028927b0c9219142e9850687ef0f3481e434d88e60b4a18bc35904b60d347ae843d1eb5062e2928e6c82230444051818b20e2102476e418b85ea112477641118afa04442be82208223028c088818b062d0446088906b089a412421389208223062c08843179dca3b1411d8edc8223112408890408317062c33c83168317120c051818b088610ec76e418b9da2062c0888f6b07ee40da241d05d09063b945269049081641aa241d05d087e41aa22dc445087a39b2229c3590dee0d5a220c13d013a4482217d13104ae2bc2213c13d009110963d785d08847172c2e4842285670acc59c44238a4224a220fc25b06b21472208c70d0e1209cc3ce4401887a3e6a149ce7d1cf2112c740407d80fa0a4a1fcc18708f90f4678c844b1e4d090612082908323093c0c89038875f0f441d74045808a027413791c500e2462433a842503090fc629c845b0a720fc475e840b1d910fc629c843f089a40ba1f7cf0b046a3c421ecc49304010f461ec82f507a10f661ec843b047640c21ecd03b0822414a1e8c3af0882114c81643bd95621fbc55b43b98cfa43021d7c3af207240bc21e9042875f0ebc828842720c90ebe205844b20b102fe2a580be84db09b405f43ada17e02fa178c2f1017d0e8e2a780be871712cc05f4385893a02fa1bcc385017d0dbe24180be86bf126405f4351893e02fa0c2c185017d0cb625680be864f138c05f40af815e02fa07dc0fb017d07060e080be86470fbc05f431987b202fa179d139017d05960b280be8597124405f42c786be02fa0b9c173017d0af618c80be854b456c05f42a3877a02fa0b4c169017d09d613a80be841f083c05f4211842202fa0fdc1fb017d0a7e1fc80be853b176405f429993fe02fa146ca39017d0a062c780be84df3f1405f426b85e602fa12bc323017d09263d280be8453108c05f4009801202fa113cfdf017d089661180be8443308405f421f983a02fa10eca63017d084e3b880be840f1b9c05f41d9a30602fa0ebc6d3017d06be30680be8303164405f415b8b2e02fa0a5c595017d050630780be827b17a405f41298c2202fa092c1d9017d047e31680be81e318ac05f40d58bde02fa068c5ed017d02762f580be813718a405f4083817e1aa42f586f9064e197a03fc5050335011e023882e80eb01d403f8edd08963bb203fc455089a41c203ad04d1d8a))) (q (q (ReplayFast.packedGroup 6 0x3d8a11cc05f15422e340488ed7024a2cf490c80ef1e8101de02f8aa1171a024464d8247065e028c1088e4121d604941f58b3d0472482c0398077099605640f4814b070908e611c873f129d091e123805f154209145c68091055e326c1088e4110c608c4340867f04963b540e4816b07d60e5c84484e4849743ac051824913822a8405b8309024a0fac90c894f05fe042c1d98f2e848f017c5508245171a024464d82111c8202dc123824b04621a0413f8f091ca643ac1f583ee84970cbc8ab8f1f0e7e3caa123caa1012208fc64d87410a6a327a122c05f19360844720872b056908fe02f8aa1016e2c1211ecc9f160a323c6508b3d04ca325a11dc0e3055e45ba11bc13d0086047a10dc25710a646c420c91410639084665087e1193d017e64d833f18a900de01b87e100bd0576136815d0ae5083e33e874924b61c6c3d04203989e1fa461a41b786962de207ac4e7018645fc79c40c997d2030459040bd8dda2c7a04ccb1f0fc22c82047ccb10fc232ba031cc390efe3282026c1231a7e45940268572809f04940ba4037819200dc2d280c1160d00de06485a517a100ce06a90dc80033ebc0188e8308e611b47cf8fa70066000478140339f5e00c490b8e8280630f3401880331f020914027808f1e6a043404c925504a100ce1e680870d62360c6c28033048e08fc7c98f89006e06dc7d3821100c60f6201bc3e505d20d62019c3cd009e115a018c3cd02b600c401b803500663c0c7cf8f811ea2086c343820f08ca000c05e8fa70cc60bbc3478f93048e1af4027c3cd02b61ac407a8f81040600c401b80331e063e7c7a88687041e02f4177804e840703d47c088ff067223ec45983cd01323cd4128810f1e0636fc249824a81eb23e487283cd02b619a401a8203059a03d40878f0322be3d44167928f1f2503d647d88b304a20f32047c2450cd2023c21c8fa70d16133c7de404f82ba3e4c0278fb901ea3efc3428d4e81eb000c3ab87b703ce2eac123823d1d0603d47c442238706057a10dcb7102b6167a0afc3750ca60c020a6c14d02be2d0a102c34918a907861a48aea83bf13741e882f504763c6a059c451049e02ca0e7cae9066e13620e1c2c3181e13040e18445087a3b6a0e1cecf079a415a0d7c1090216043c732418b8b060dfa0c1c183087e0f346fd41839a0610f467a41779aba35e20b7c17d035d059e3d892531b35026e0b3809a82db13e4099861d0bc20782096c17d1ede11547b1411b83be30fc0ab8b40807300e4096811b1f29026e04d8e7a82cf096c7d283cd1f410516265873b1f59050e2e785bd181e30b4490412d8896102c7d2411b880200e205fcf9f09363eba05cc3e304f502ae59b884f0409026e740843d1cf9012e021804b22121e2c04d80b9012e158c2ad8067017e068c06a896f03b604b408d82c108a202ac1fd412d8086012c05f81db12de02e424040bf80ce012c3c580970ac6010c04d816f02ce02fc05d816d2212050c0ee821b0259050e2b1816f02ce02fc05d816d2212046c0a1816d2212113c0ee821b0541050e3c2821b03b902fe93982ad0d6e015439b80d3017d046e76a800b0446090c19082a28177062c05d8f69087e3dba05fc82f017d02ee0c5845b079a3d9a05cc09b10a6025a04dc04b008602ec04d81770171026e04d80f10176012c3c580430ac6156c2b2811b028a050c4b782ad0306049400491b12135060e4b787af03ba0d5c14a81a50396073c21a83ad0f0a0c5a0a2c56500861f54405929103ba0d5c1bb836d044e0e6435b41438086012c3c580f10aca046c05d814323620a720a1c12503960b041ab8295039d046e8848419082e256c00891b10c8a486c092880b06ae08da05dc0430096014493d86491d1644842588441012e159417b80430096442422088ad224212c4903859f03ce025c3c5803f0236157c05d80eb11120b2a08dc38306ea0c041aa82d12506046c0ed8a8d030e008208dc355052a22a46ed40b9853a1062055c30b0109012e88d804a812f010c2ce40818102340c2258cee81030f342268de68097010c0b585630b39010e0ad81810146010c04b8125051605ac1f583e3009601d43138175058a3bea025c0430516056c051809707d614740258181024a060c0bf81c31ce23b54681852302d20e5a03ac2930a1611541e68f968097025c1f5815b0146010c145816b10020dcc1bd83810b96012c0c089e7012e076c09e851d215229ec03a8fe525221c7c84e8dbd092a14fc0a282fb023605c40c180ea80eb097c3cf80748097056c0518097043a1b840258067005d012e09e815b0146025c1458181008605ac4f3888f07d60f8c02580090ec21d9410e87870a42026c18a87af024a0c6c266883f0d5601d412f833313220202025cae914f6012c1e2409782b61b3c021815b014606040b5841f012e147414a82bf01560db41e981dd198e050c967827705f102ae15f89e71df63e0a04bc15b0146010c20f8097111e06ca04bc35702b6028c021841f02d6026c0c090c507aa0b7c130871b0e3e15ac27481dd0346331c0a183a905b202e410480aa808714bc28f852d02b6028c0c080430012026c0928097030e0a2c1f582e706c20c1c192833501d609f447b43619a023b5468181690a910c960ad8181014614bc0218125012e0fac17381870a5a002419a83070dc2087a183c15b012e) (ReplayFast.packedGroup 6 0x12240a084d30502088429990c501f60b72029ccf919ee05a402985590441014e67c8cf709120274029855d0441014e1358edd19f233dc0b485010282122404e88db1cfa00b411784d31d8e01b4453885d00d63a6c03d80450152242404140458d9e05aa01bc22119f233dc0b48489005a027448480370a8215742ac8501045e3b1c0418e9b02ba01ba01bce7d044200dc736809d1212122425d8cf919ee05a40a0859d08ca103c26982811d8e061402282dd00fe05cc0928533003205bc76e404599ee3cb42838edd227615340754037813a242424484bb19f233dc0b48141009a048c18686c303b6052c76380191e5a153476e4031836a0132001c26f091202740a088950866061c227800305da33dc67c8f15023d000e112826f0d4e122404e84bf09762424370878708d207ac0178501010900060a6800102ea1e7c0168faf174a2cac5ba8bad17361ce40aa40018f3e05d40228faf016e0e5c0008fb307d63e4c0c7818d04923a0c9428f5080031e7c0ba80451f5e0e5c05b8141006e000c2738fb9006200047418f3522ae042c781403782ea3ebc64d80f1006e01a2022cab10f3e05d404b80531d06028c6c2805f1f7206f423a80450ae5017e3a08fae80a71e7c7d7805f00a5025e3cf81751f5e2ac4550800300d31d047dc405f8f3e36146c1816907d63e4c0c781891f663d440ad81db0099014e0a08d851b0604442268fb309463e7a001c79f02ea3ebc0298ab101be1cfc8ed800280a71b3c0ba805309ce01a405f850f23b60abc1af40538f3e05d4029805f07ce097c273802d00c6325a02fce83021a043c79a80291e0500de1f58237023e025c181846b006d014e3cf8faf1cfa024412f4037816e05d402f82af00a6038c287821d001600dc2738efe80bf02dc0ba82b506220a0405880e105621ce4273805f047903b64e080ec833f2c7c0998cae813f2c3c5fd8b3f1962027c657417b8e8212e20bbc507084902a602880a88237135c0fd40bf8f3e326c08d83e7017e000a0b9c7b30a0a05a203fc09d00fe078a09bc70f0f5e04dc2e8417199da33dc2258d0081570e4c055416380e2154a0aecedd1cfa0c3c74d413d83fa2bda096c7e9060a045c65841298406312a08bc69303a5042604b83ae814b029464d8ab101862c6a052c0a500ca0e9c49983bd1529029603289150fd2042410380a50609042619f80c303f903f61da8b4c81f322bc1a981a081d7006400481e880df01bc78340e79b32209444683bb05c1037e5588aad022e096439c8fbc81570e74635408d91222cda034c4750145010e08481af1dee043472b402d813a08840218069034a06a40d181a7011a1b8442c826d00a200b416b826f011700a40ee406981160274029878300d20574343817b1a9e2162034c053050209bc034809d05720494014921910b2476c574408b8442010c0348489013a0b5c045826d2192057413f80ab063e1392055c09d091201a4110804305ae022c13690c904fe0574406831f0c85022e021925108ca0b542ce804b22121574321837d07d6114a03bc57308ca0a72034c069211205043df406984de0734140402983b6049411d812503b600a4034808b00e2180c8c4872900ed022e03484cf005212dc8ed816a80fb11ec1f84069805212dc244809d024a076c0a08281095e009c13f91990c060054034808b0cea1cc4266807d02e5022e04e8029096e0a040ed812502821224257802704fe180c8cc801500d219c46f48e41039201f42e483830f5e1ed496b853f073e022c0cf8563010201d4096802081171ebc09281db094a07a40108177011635cc6a487410541022e3d7815907ad01f619184cd00fa037c12480090d9501a613886a10f5e002406f81c88053122409281db028209d415784af024a076c13a82af231201ec03c8071099e00a4055826d044247e403484710d3a4932034c221011609b410e809d0282039c3ea871f091a03ac0b8817d1ace01a46ad40e780a23d1c8c980e7121e095c178927a81cf172c10e857b07e60e041f58d4f008629ec49281cf04ce1db4725402984da05042e483830f620df43da800507d61cb419882210d4a1a748fc80430af62ba407c80288157076c13a826d055e05040b480ad01561d4c05c40ad80a2076c0b980ad0b3a156493d87d5232502ae0b4812503b609d415782dd013a03f4178850680ef0f2c09283a101b244d437282c901fd017e09e8b8d024a0abc02f835f0145017e10e86e1005e03441d083eb07c609cc13c8eb302c63a4c12182350e0e3ba43518ea28017017c1f580770016017c55080b7193604a411f86cf08ee039c0718bcf018202ac09ec091171902ae055873f1ca9039e094800b19360844367814b03d211dc02f87d51c8201dc55082af22922e345fc81250cf6024459e86dd02b203bc07391e51cb104a60058aa11936017c0928211167a39043678245055e45245c6867917f204a439f81c50c1207a4429829f085245841c241299542017c0928b3d19360844094811f048a0abc5fc80ef171a02440058e41229219ec3ea813d10c208fc1f48077193e301c64780b503620a141b88c1881573b5c72880c103d901de2b7800b9936017c10887b11c820f3c11f824504c60abc5c680770e7611643a0808d193e2fe411c827304621a0433f82490016323c1218133036202ac60c900f2486)) (q (ReplayFast.packedGroup 6 0x7c55c403b828208da00fc141001a01fc55081d7156e178c55886ed03b6295c8918715003e085c5468249098620e4403802580fe0e5c55884610e85007e00681db14ae4314544807f15422ac43488a810742075c55b839d0faa007c3cb871b069e0afc556820905f61d5c3b581171551007e0a08a91001a4314544807f15422ac40eb8ab70dda448c3ea86a514e608b410c8347003e00940fb83eb1ff500961f58ff8803f050403f800d14e60d1c8628a890432448c38f81d7156e076c52b839d15422ac437686b108c2092455485a7058e1d040f9803b0cfe4012006ca9507ba0e9c0128aa9077a223c546808514c200341d8828d05322a2408e8a90801b021453083bd004a2aa44478a8d00fe2a8452b8733218a1b84544801f150200341038aad03762a42042c3bd004a2aa4447807f15422ac402e832b1502295c37883ed025d00961de83dd085a2ae4862802514c2017415b402582820ef42168ab901a200941788aad218a2a241db81c70f922a343bb84030fad00961de842d157201fc28490c515120edc1ee82290b3a214c3ee8a91071e009452b832b1126059453086fd023a0b8c5464083880e003a01bc59d09120274034855d1e2a14040e081ab0f4600dc8c4407f805a29ca03eca8d111e2aa2018cab10fc22ada013c14103b6122404e88db01fe009c0b4855d0a020a043918909082a0364082803080f705ac0e4807b1c1638242ae407b80f6157467b84551bbd01ee67c84551bc101e63bb81ce80ef061413740738b0605b2037c1a3063101b604e808480d711e41d7403b829600ea034c09d03c5017e06886c080bb03444994017802e2c4202dc0d10c75016633e841080a7024407a404d84820972020c265007900d63f48544803701cc0dc40158e1e1b84071857d00ca005464d8b1b17c217941cd8c71107220dc41188691192228460490c5199a1ea400d814b02b632dc656816d09f2181c1fe818b008d006e1cb818702310056032870f002a0e5c0c3801b179e2c141cd8283026204cc1068c1880371c3c00a818701c6006c56f80350a1213d409880f4806b2e640598bd4802b019438786e101c615f40a5815b0082139c00a8adf17ae2f542f2816d09f218741fe88371192011a00ac6e10e1e052c0ad804109ce01940718035009a0054232867f028206fa026cb0f0bba139c03286e1095622f4413886d022a04ec07480650e1e03440718141027e0eac3e0814901422baa00ac15b161e052c032870f01a21ebc07184850282348c09b85d1002a141469f8e8b09fe3bf477f87c102fa04fc4718e50806b139c0ad814b0bca0e6c638869110b6146c48f824d106620e441b803506ca094c02e90931176232425484ab07fa19cc2d7804708ba329c448885501ed011e2be81330a2e1d5c04a814909fd01060328bcf160a325c647839b022e17843ab8121012a00241b28c1905523152017c0650afa0e5c0c3802f179e2c141cd86610506323c098888f183100be0c3857d00362b7c2f282ab09ea04cc07a401b8afa061c2d2849301c6139c3788f210e1e0584956802f0ad2207c410882510ca22dc4188c71027612a40cc819703f20ff4127812b161e223c0c08aeb162204241ca840502b2079421b88a115e62afc02c801b114a2b92017c6f109ce0cf42b4881f104a22dc63884a907fa093c587888f03020784575810915ee0d0c74789e700122bcc10783368047081460c401d808e00742498023057600bc6798d0100b61cfc100402380460104023804d02d61034244814109a6027402f80530cae1e0410f81f5005206ca02fc2810e5219440118041008e0134244814109a6027402f853703b60b740bb81b280bf12240a084d3008e033c01182810e521944020804d02d6027402f81b310e20baa02fc12505ba141c8b285d100420e0c002815e80a7008c0208047009a05ac206820b050212240a084d303d60614396404d82d6033c14084890282134c07d804d043e00a404580db05d50136244814109a603ec140871f081a066c79f802d013a1b84017913b01961f540ee8a51132d011e01180410502122434e822108e248fc17940418b3a0882011c01d00460c9c020802f19e61b8421e826d02863402020c32702d21b3c0c14023803a008c11080378912050426980790202040c00885030b9617240a5829d006231248fe80470136070c01f8c490b96172414087150912050426980e903ce046c056808b0f6e02ec14b8c6d18162f9c0bf85128063052c02240238a02140c011814b008a140c28080230296172404e84890b960a040a084d3015224240d5829d061a1b3c39180bb0a52049429b83a7089e0d8a011c28109120504269809d019e01f434e86790152008a00ec01d0441008e32f8781097d007667c8cf702d2007414d8edd024e1224016809d092605042af84230b3a3b6c011862724ba119429b8ed51d760134333868d1cda45ac36881788047049c244814118ee134a00ec489028239f4029801d1dba008c2698ec70a9a006400b8125011600da011c053003a3b74110859d19f233dc0b4802d092611ac2328ed50ae63aec333868d006239b48b5804109a100761108cf919ee05a4029805f0d563cb40918e6d003a0054011874f1cfa122416a80770f421e6c1798ebb058e02bc37283b901ba3b6c29b851102b22cfa02fcf2d0e9e) (q (ReplayFast.packedGroup 6 0x6401d800b195a302408b83b70eae0aa404a8c2e8017001405b8837119202442f281dd0006006401d801f010a020c0058691076e0aa40db805d07b62ee2005c00501a201242be803b17f6035c27c8a3b00ba0ff40718046800b00140ed81b3000f431415c4005800a077400281b3218a04f401d85430022002c07b8007104a02ac6348c09111a0edc19483de8023202c0d2822101f601a41b4874f1d15001e002803b0a8604f40998007132d00160028125000607a401d800d0022026400181e90b060f5c304801300821ddc66881ff073a16046198117189e1d5c09c82fc802300ec0474005800607a401d87d5218a1ddc0928011000a002c0168b2b172a004e0ac86090f920d6c0a74005800607a486287d50eee004401d800500262cfc09980071655004e00181e9007618240ac80bb17f6302c1ce814e802300ec5728b0f051e2afa002cb1b00fe2d32001c04d029600ec00180050d9e122404e814b002215cc009827f0035004e1858029054a192c040807a802312240a582db105e12dc02a801300220084011801c804344242e482230066019c010401d85b6122404e814b0aba019c00e40238296069405792c3004e041a00dc489013a052c2b9801b020a05ac2ae806702e1006e2b98489013a030c0d180d302c63c52002c003009a052c01d83971732019c00280d5034614dc0ed830b0d9e008c1d88a510cfa00bc07e801b02a2055c0948037042a0c8c72f80cb0136009406b8bf2806f03540b580c7037201c433282e480370ec406a814b006e05ac00d8038806f052c2b1821500e900be0a580d50d9e076c0d1885302ca1f7437e82e3016203e425e80de804701340a58003000a1b3c0ed853700762e641cb800b0366150c15988530436093c2a381571f2d0016001804d029600ec5cc8023008a008c0028003009a005401781dd00ba4b0c3d7814b00ce0e5c01d856305ae15842188323046623840ae8128805f01340a580a3009a052c36780050006013400a82af03ae1bf40a5806700762e641cb816b1daa10c404482e31db2052439a83631cd90016026814b00ce000c01d8b99072e002c38786cf014e049400285610faa008c75d824f055e027a011c04d0296028a002c04d0296028c0b54003809a052c01d8003034614dc0ed889300d60acc18588530d9e00dc2a3821b072e055c0a28092800701340788005029600ec001804b00ce014401f822b07fe014c032800b043a016c1d68023005d0196029839700760a4409a8065161e307c04883ad1e2e3c84376888080cb00ec09a824f016640f457586ed075a067a029c03b193632b40598b1a807f0e5c01d803f1d76014c64d824f1959014e39d86cf1da90146026814b00ce0e5c01d834d1246248401f8e6d1daa1cec1b1404b891209b442c826f1e2a014416b851480070014026814b0f621ebc2e687b5061636d415286a700ce1cb4157804b000609b4665865308d24b82025c39701c601946924005809a052c02585c90f621ebc1ba8389070e0014185806b00a600a41cb800b1a4a0a1406c404b809a03c40a5803b009602f4045839700ce01b2045c48904da216406180510e22022a05ec0f10296068c29b806b03aa1e8c29486cf006e129a036c04b00da087402d82b680db01340a5803b00da06cc0ee80fb014d01b609280290f4614a416e821f1ca2051c15e8bed0015012e02580e9009a052c862891700d60774045821d055e009c1eb8065050e0e5c03380bf01ca3c82035c1db112606ca029c09d00da2164014830a809701340a586cf009501360358429070a0134443893f0fed0136110806b00920344214835110fa07dc153806b06a210a41c280bd019e0884014804901a2002c0e5887d01aa00ec029919301ea14a4223808511aa0764217804c819f431442988f4817b10a41c2835103964382035c6cf04420e5c01d804901a20354005806b03922e64890803f09be024405e8b1a80d7088402480d1001603540358433072e00ec16982ed03be02440c88b0e80d7088401d80cf05a601aa01ac0351935035e1448c0881830c1458d40a7827a002c04880db18da03ac665407781d20302030c0610f5e05a406b835d0856141c03b82dc80a718c4053400780a6001a07bc697000d005600a8006805f00bc00340038006001a04fc09f000d03d6237800681df03d40034033828200ca064c0c9000d03ae233800681bf05040b340b38166001a06ec567000d036e29a800681b3169400340cb828204fa063c1410f01010e0218006818b245400340c38282236a060c66d000d02fe0898006817707bc00340b7a1a2001a058c141062502be68a8006815b050405840a9828244ea050c0c1000d026e0778006812f031400340918186001a042c4e7000d020e048800680ff001c0eb90c51996302484f80ef078620cc8498855077e13f40f4407d800e10745f9403d86de2312018c007043a1b841578031007a014c5b1403d826204cc5f7888f17f500c61a08006804b068c041401f800e03d423383c0801b2d346568b1b00823332003c00d003e04940ed808514ae00c4530821d00121b843ab803d155a0de412b807f072e2534550801f15622aa4276824f0266146446288cb119a424c45d8807107a4b9496984a9018e054c0038719004900f600f83c700fe2a842f28fc9007a01f2042c36b003f) (ReplayFast.packedGroup 5 0x703b600040168ad10006001c002800110e200243ab81250076002c59f83f5165d002e0018007000a000401680090eae0344024857d00762e5427c803d03a5000e000802d00062e6a000c005000e087409280d103b6000c024801500022d0c65b80170062325a000c00501a2001c0ed8049043a00540eb8125007600340008b0f167e00c46474001800a001c06881db0092000c10e8015055e1bf4004867d007616740058011001e10ac32f874d0002013c40083c900b1000600280070012087433e80d103b6012400180150dfa00ec2ce82af00160044007842b0cbe1d341718149041e075c044846b024a00343d7908900260534000817b1ae202e2009c3c9067500461d28009043a075c09280d10092167423883e116e23864245838b0a52017c930804307d601e2007c00b000a001c06881db0092000c10e8015055e00240eb8125007605ac87681d109aa02b401482dd11de038400085a30a750006002800703ae04940ed8003000205340318057026600aa005c003000e00140eb803b024a03440ed800d0092087400a859d010e002c000806300ae04cc077400b855e0874004867d074a075c092835f01da017c7a380f30ee5001e01d8003000a0344024859d0afa1ebc00c92c3001614dc4498a510cfa004403780cd001e001c07e860902b238344218831100a004c27c8551084205ac06380870e1a064c0cb812b068a143409480b5004a037406b401380760e34656401181a212243be80a906ba1554030400f8006006400280d1001614dc59c81590c1231a4528875711261b841d892c30f5e31540428011218a003c6378bc501960f1c04b8076802300ec62c85dd18d20214001801917e601f41e180b50f7604ac113400f8a6e0064862800f080e1e7c0ba81f11f5d002e0018019000a0344024803b00162bdc62c8c6909f2178400880c518aa18740398085106e0ff446481d3008e1d5c10980e28023002c57b803b18b21784001801909f2067400280d1009207742ce8493002221c46378bc5065a1ea430380a11c8a1b84039883310720484414886904a60954243808d04d1002e00280d100920774001801900761674005801110e2030419683910dc2006c6568ccd01ce004a00dc391018200ec3f4812d196203245f487570bc2048404a8365055230ca005c00501a2077400180190076002c64d8c8f160a00d43f481ad17f2328461c83b707b602941548c18801700140ee800b0182017486282b680170014068804903ba000c00c857d007602dc1c988371062002c862891702a2065400987e9025a13cc6194013807632b427b8c2e801702441c980050006)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok32976 : (runProg 6 (evenMask 217) (s32976,get4 s32976 0) p32976).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H4_R1_H3_R1_H3_R1_H1_R1_H3_R1.H1 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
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
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z250 := (m.upC 5 0 [4, 7, 21] (by decide))
  have Z251 := (m.upC 5 0 [4, 7, 37] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z257 := (m.upC 5 0 [4, 21, 37] (by decide))
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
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
  have Z303 := (m.upC 6 0 [7, 4, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 2, 22] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z325 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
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
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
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
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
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
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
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
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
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
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1050 := (m.upC 20 0 [21, 28, 4] (by decide))
  have Z1051 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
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
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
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
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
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
  have Z1415 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1427 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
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
  have Z1472 := (m.upC 28 0 [29, 60] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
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
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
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
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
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
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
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
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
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
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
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
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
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
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2020 := (m.upC 38 1 [34, 46, 54] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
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
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2181 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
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
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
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
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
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
  have Z2449 := (m.upC 47 0 [45, 39, 63] (by decide))
  have Z2452 := (m.upC 47 0 [43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
  have Z2494 := (m.upC 48 0 [49, 16] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
  have Z2499 := (m.upC 48 0 [52, 56] (by decide))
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
  have Z2518 := (m.upC 48 1 [56, 32] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2522 := (m.sepC 49 (by decide))
  have Z2523 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2524 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2526 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2527 := (m.upC 49 0 [48, 53, 57] (by decide))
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
  have Z2575 := (m.sepC 50 (by decide))
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2577 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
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
  have Z2628 := (m.sepC 51 (by decide))
  have Z2635 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2640 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2644 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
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
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2737 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2744 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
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
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2829 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2842 := (m.upC 55 0 [54, 53, 63] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2845 := (m.upC 55 0 [54, 51, 63] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2848 := (m.upC 55 0 [54, 63, 39] (by decide))
  have Z2851 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2854 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2857 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2863 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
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
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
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
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3020 := (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))
  have Z3021 := (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))
  have Z3022 := (m.lowC 58 0 [59, 56, 62, 42, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3024 := (m.lowC 58 0 [59, 62, 50, 42, 26] (by decide))
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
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
  have Z3105 := (m.sepC 60 (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3125 := (m.upC 60 0 [52, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3169 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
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
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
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
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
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
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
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
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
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
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3979 := (m.poolC true [7, 13] [32] 0 0 (by decide))
  have Z3983 := (m.poolC true [7, 14] [32] 0 0 (by decide))
  have Z3991 := (m.poolC true [7, 21] [32] 0 0 (by decide))
  have Z4007 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4011 := (m.poolC true [7, 35] [32] 0 0 (by decide))
  have Z4015 := (m.poolC true [7, 37] [32] 0 0 (by decide))
  have Z4023 := (m.poolC true [7, 41] [32] 0 0 (by decide))
  have Z4027 := (m.poolC true [7, 42] [32] 0 0 (by decide))
  have Z4031 := (m.poolC true [7, 47] [32] 0 0 (by decide))
  have Z4035 := (m.poolC true [7, 55] [32] 0 0 (by decide))
  have Z4037 := (m.poolC true [7, 59] [16] 0 0 (by decide))
  have Z4038 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4039 := (m.poolC true [7, 59] [32] 0 0 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4043 := (m.poolC true [7, 61] [32] 0 0 (by decide))
  have Z4047 := (m.poolC true [7, 62] [32] 0 0 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4131 := (m.poolC true [13, 21] [32] 0 0 (by decide))
  have Z4135 := (m.poolC true [13, 22] [32] 0 0 (by decide))
  have Z4139 := (m.poolC true [13, 25] [32] 0 0 (by decide))
  have Z4143 := (m.poolC true [13, 26] [32] 0 0 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4151 := (m.poolC true [13, 35] [32] 0 0 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4163 := (m.poolC true [13, 41] [32] 0 0 (by decide))
  have Z4167 := (m.poolC true [13, 42] [32] 0 0 (by decide))
  have Z4171 := (m.poolC true [13, 47] [32] 0 0 (by decide))
  have Z4174 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4175 := (m.poolC true [13, 55] [32] 0 0 (by decide))
  have Z4179 := (m.poolC true [13, 59] [32] 0 0 (by decide))
  have Z4183 := (m.poolC true [13, 61] [32] 0 0 (by decide))
  have Z4187 := (m.poolC true [13, 62] [32] 0 0 (by decide))
  have Z4203 := (m.poolC true [14, 25] [32] 0 0 (by decide))
  have Z4207 := (m.poolC true [14, 26] [32] 0 0 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4215 := (m.poolC true [14, 35] [32] 0 0 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4235 := (m.poolC true [14, 47] [32] 0 0 (by decide))
  have Z4239 := (m.poolC true [14, 55] [32] 0 0 (by decide))
  have Z4242 := (m.poolC true [14, 59] [16] 1 0 (by decide))
  have Z4243 := (m.poolC true [14, 59] [32] 0 0 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4251 := (m.poolC true [14, 62] [32] 0 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4253 := (m.poolC true [19, 21] [16] 0 0 (by decide))
  have Z4274 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4277 := (m.poolC true [19, 37] [16] 0 0 (by decide))
  have Z4280 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4298 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4302 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4331 := (m.poolC true [21, 35] [32] 0 0 (by decide))
  have Z4347 := (m.poolC true [21, 42] [32] 0 0 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4355 := (m.poolC true [21, 55] [32] 0 0 (by decide))
  have Z4359 := (m.poolC true [21, 59] [32] 0 0 (by decide))
  have Z4379 := (m.poolC true [22, 31] [32] 0 0 (by decide))
  have Z4399 := (m.poolC true [22, 42] [32] 0 0 (by decide))
  have Z4407 := (m.poolC true [22, 55] [32] 0 0 (by decide))
  have Z4410 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4411 := (m.poolC true [22, 59] [32] 0 0 (by decide))
  have Z4415 := (m.poolC true [22, 61] [32] 0 0 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4459 := (m.poolC true [25, 59] [32] 0 0 (by decide))
  have Z4471 := (m.poolC true [26, 31] [32] 0 0 (by decide))
  have Z4491 := (m.poolC true [26, 42] [32] 0 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4503 := (m.poolC true [26, 59] [32] 0 0 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4538 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4539 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4540 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4543 := (m.poolC true [31, 59] [32] 0 0 (by decide))
  have Z4544 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4547 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4551 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4554 := (m.poolC true [35, 37] [16] 1 0 (by decide))
  have Z4555 := (m.poolC true [35, 37] [32] 0 0 (by decide))
  have Z4563 := (m.poolC true [35, 41] [32] 0 0 (by decide))
  have Z4567 := (m.poolC true [35, 42] [32] 0 0 (by decide))
  have Z4575 := (m.poolC true [35, 55] [32] 0 0 (by decide))
  have Z4579 := (m.poolC true [35, 59] [32] 0 0 (by decide))
  have Z4580 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4583 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4587 := (m.poolC true [35, 62] [32] 0 0 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4599 := (m.poolC true [37, 42] [32] 0 0 (by decide))
  have Z4607 := (m.poolC true [37, 55] [32] 0 0 (by decide))
  have Z4608 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4611 := (m.poolC true [37, 59] [32] 0 0 (by decide))
  have Z4612 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4615 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4663 := (m.poolC true [41, 59] [32] 0 0 (by decide))
  have Z4667 := (m.poolC true [41, 61] [32] 0 0 (by decide))
  have Z4671 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4679 := (m.poolC true [42, 55] [32] 0 0 (by decide))
  have Z4683 := (m.poolC true [42, 59] [32] 0 0 (by decide))
  have Z4687 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4691 := (m.poolC true [42, 62] [32] 0 0 (by decide))
  have Z4692 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4695 := (m.poolC true [47, 55] [32] 0 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4697 := (m.poolC true [47, 59] [16] 0 0 (by decide))
  have Z4699 := (m.poolC true [47, 59] [32] 0 0 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4707 := (m.poolC true [47, 62] [32] 0 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4711 := (m.poolC true [55, 59] [32] 0 0 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4715 := (m.poolC true [55, 61] [32] 0 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [55, 62] [16] 1 0 (by decide))
  have Z4719 := (m.poolC true [55, 62] [32] 0 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4723 := (m.poolC true [59, 61] [32] 0 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [59, 62] [16] 1 0 (by decide))
  have Z4727 := (m.poolC true [59, 62] [32] 0 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4731 := (m.poolC true [61, 62] [32] 0 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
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
  have Z5922 := (m.poolC false [39] [12, 60] 0 1 (by decide))
  have Z5935 := (m.poolC false [53] [12, 60] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 10] [12] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 27] [12] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [12] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z5993 := (m.poolC false [3, 34] [12] 0 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [12] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 39] [12] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6001 := (m.poolC false [3, 43] [12] 0 0 (by decide))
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
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 10] [12] 1 0 (by decide))
  have Z6061 := (m.poolC false [5, 33] [12] 0 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6065 := (m.poolC false [5, 34] [12] 0 0 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6073 := (m.poolC false [5, 43] [12] 0 0 (by decide))
  have Z6075 := (m.poolC false [5, 43] [60] 0 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 54] [12] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 58] [12] 1 0 (by decide))
  have Z6126 := (m.poolC false [6, 27] [12] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 39] [60] 0 1 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6152 := (m.poolC false [6, 53] [60] 0 1 (by decide))
  have Z6170 := (m.poolC false [9, 10] [12] 1 0 (by decide))
  have Z6172 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6180 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6190 := (m.poolC false [9, 27] [12] 1 0 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6196 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6204 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6206 := (m.poolC false [9, 43] [12] 1 0 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [9, 53] [12] 1 0 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6218 := (m.poolC false [9, 54] [12] 1 0 (by decide))
  have Z6220 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6222 := (m.poolC false [9, 57] [12] 1 0 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6250 := (m.poolC false [10, 27] [12] 1 0 (by decide))
  have Z6254 := (m.poolC false [10, 33] [12] 1 0 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6262 := (m.poolC false [10, 39] [12] 1 0 (by decide))
  have Z6264 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6266 := (m.poolC false [10, 43] [12] 1 0 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6274 := (m.poolC false [10, 53] [12] 1 0 (by decide))
  have Z6276 := (m.poolC false [10, 53] [60] 0 1 (by decide))
  have Z6278 := (m.poolC false [10, 54] [12] 1 0 (by decide))
  have Z6282 := (m.poolC false [10, 57] [12] 1 0 (by decide))
  have Z6286 := (m.poolC false [10, 58] [12] 1 0 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 39] [12] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 43] [12] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 58] [12] 1 0 (by decide))
  have Z6405 := (m.poolC false [18, 27] [12] 0 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [12] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 34] [12] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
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
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6506 := (m.poolC false [27, 43] [12] 1 0 (by decide))
  have Z6508 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6510 := (m.poolC false [27, 51] [12] 1 0 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [27, 53] [12] 1 0 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [27, 54] [12] 1 0 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6541 := (m.poolC false [33, 43] [12] 0 0 (by decide))
  have Z6544 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 53] [12] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 54] [12] 1 0 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6573 := (m.poolC false [34, 43] [12] 0 0 (by decide))
  have Z6576 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 53] [12] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6604 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [39, 53] [12] 1 0 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6629 := (m.poolC false [43, 51] [12] 0 0 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6633 := (m.poolC false [43, 53] [12] 0 0 (by decide))
  have Z6634 := (m.poolC false [43, 53] [12] 1 0 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [43, 54] [12] 1 0 (by decide))
  have Z6640 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [43, 57] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [43, 58] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [51, 53] [12] 1 0 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [53, 54] [12] 1 0 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6678 := (m.poolC false [53, 57] [12] 1 0 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6681 := (m.poolC false [53, 58] [12] 0 0 (by decide))
  have Z6682 := (m.poolC false [53, 58] [12] 1 0 (by decide))
  have Z6683 := (m.poolC false [53, 58] [60] 0 0 (by decide))
  have Z6684 := (m.poolC false [53, 58] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [54, 57] [12] 1 0 (by decide))
  have Z6694 := (m.poolC false [54, 58] [12] 1 0 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6702 := (m.poolC false [57, 58] [12] 1 0 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6720 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 58] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 10] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 27] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 58] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 10, 58] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 27, 58] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 58] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 43, 58] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 27] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 58] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 10, 58] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 39, 58] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 10, 43] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 10, 58] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 18, 27] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 39, 58] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 10, 58] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 34, 58] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [10, 18, 58] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 27, 58] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [10, 33, 53] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [10, 33, 58] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [10, 34, 58] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [10, 39, 53] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 39, 58] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [10, 43, 58] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [10, 51, 53] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [10, 51, 58] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [10, 54, 58] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [10, 57, 58] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 58] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 58] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 34, 58] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [27, 43, 58] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 58] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 43, 58] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 51, 58] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 43, 58] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [39, 43, 58] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 51, 58] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 53, 58] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [43, 53, 58] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  intro h12 h60 h64 h72 h76 h80 h84 h88 h103 h104 h120 h124
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u16 := (R u80 Z777 80)
  have u24 := (R u88 Z1201 88)
  have u29 := Z1466
  have u93 := Z1467
  have u39 := (R u103 Z1977 103)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u128 := (R u64 Z3264 64)
  have good : Claims4 f s32976 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3327,(R Z7605 u104 104),(R u1 Z3 1)⟩,⟨Z906,(R (R Z4611 u60 60) u124 124),Z906,Z906⟩,⟨Z1733,(R Z5577 u120 120),Z1733,Z1733⟩,⟨(R u45 Z2383 45),Z6588,(R u45 Z2383 45),(R u45 Z2383 45)⟩⟩,⟨⟨(R u65 Z129 65),Z3575,Z7835,(R u65 Z129 65)⟩,⟨Z1138,(R (R (R Z4810 u60 60) u72 72) u124 124),Z1138,Z1138⟩,⟨(R Z1869 u104 104),(R (R Z5780 u60 60) u124 124),(R Z1869 u104 104),(R Z1869 u104 104)⟩,⟨(R u113 Z2555 113),Z6773,(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨(R u103 Z344 103),Z3800,(R u103 Z344 103),(R u103 Z344 103)⟩,⟨Z1358,Z5160,Z1358,Z1358⟩,⟨(R u109 Z2121 109),Z6006,(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨Z2777,Z6925,Z2777,Z2777⟩⟩,⟨⟨(R u12 Z569 12),Z4231,(R u12 Z569 12),(R u12 Z569 12)⟩,⟨(R u93 Z1494 93),(R (R Z5378 u84 84) u120 120),(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨Z2244,Z6282,Z2244,Z2244⟩,⟨(R Z3020 u60 60),Z7318,(R Z3020 u60 60),(R Z3020 u60 60)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3394,(R Z7707 u104 104),(R u65 Z27 65)⟩,⟨Z960,(R (R Z4699 u60 60) u124 124),Z960,Z960⟩,⟨Z1765,Z5636,Z1765,Z1765⟩,⟨Z2435,Z6636,Z2435,Z2435⟩⟩,⟨⟨(R (R Z191 u76 76) u84 84),Z3645,(R (R Z191 u76 76) u84 84),(R (R Z191 u76 76) u84 84)⟩,⟨(R u88 Z1180 88),(R (R (R Z4873 u60 60) u72 72) u124 124),(R u88 Z1180 88),(R u88 Z1180 88)⟩,⟨Z1941,(R (R Z5815 u60 60) u124 124),Z1941,Z1941⟩,⟨(R u113 Z2604 113),Z6813,(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨(R u65 Z440 65),Z3855,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1394,(R (R Z5191 u60 60) u124 124),Z1394,Z1394⟩,⟨Z2165,Z6065,Z2165,Z2165⟩,⟨Z2828,(R Z7011 u104 104),Z2828,Z2828⟩⟩,⟨⟨(R u45 (R u29 Z637 29) 45),(R Z4312 u84 84),(R u45 (R u29 Z637 29) 45),(R u45 (R u29 Z637 29) 45)⟩,⟨(R u93 Z1528 93),(R Z5410 u84 84),(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R (R Z2294 u76 76) u124 124),Z6394,(R (R Z2294 u76 76) u124 124),(R (R Z2294 u76 76) u124 124)⟩,⟨(R Z3049 u124 124),(R Z7362 u104 104),(R Z3049 u124 124),(R Z3049 u124 124)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3462,(R Z7746 u104 104),(R u1 Z44 1)⟩,⟨Z1003,(R (R Z4726 u60 60) u124 124),Z1003,Z1003⟩,⟨Z1822,(R (R Z5695 u60 60) u124 124),Z1822,Z1822⟩,⟨(R u49 Z2503 49),Z6683,(R u49 Z2503 49),(R u49 Z2503 49)⟩⟩,⟨⟨Z261,Z3690,Z261,Z261⟩,⟨(R u93 Z1286 93),(R Z5075 u84 84),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z1975,(R Z5864 u120 120),Z1975,Z1975⟩,⟨(R Z2652 u60 60),Z6843,(R Z2652 u60 60),(R Z2652 u60 60)⟩⟩,⟨⟨Z503,(R Z4011 u72 72),Z503,Z503⟩,⟨Z1415,(R Z5299 u120 120),Z1415,Z1415⟩,⟨Z2189,Z6148,Z2189,Z2189⟩,⟨(R u64 Z2857 64),(R Z7147 u104 104),(R u64 Z2857 64),(R u64 Z2857 64)⟩⟩,⟨⟨Z724,Z4496,Z724,Z724⟩,⟨(R u29 Z1566 29),Z5458,(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R u109 Z2319 109),Z6440,(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z3202,Z7490,Z3202,Z3202⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3512,Z7784,(R u1 Z91 1)⟩,⟨Z1091,(R (R (R Z4781 u60 60) u72 72) u124 124),Z1091,Z1091⟩,⟨Z1838,(R Z5743 u120 120),Z1838,Z1838⟩,⟨Z2522,Z6742,Z2522,Z2522⟩⟩,⟨⟨(R Z296 u72 72),Z3739,(R Z296 u72 72),(R Z296 u72 72)⟩,⟨Z1336,Z5101,Z1336,Z1336⟩,⟨Z2043,Z5966,Z2043,Z2043⟩,⟨Z2734,Z6864,Z2734,Z2734⟩⟩,⟨⟨Z538,Z4143,Z538,Z538⟩,⟨(R u29 Z1472 29),(R Z5335 u84 84),(R u29 Z1472 29),(R u29 Z1472 29)⟩,⟨Z2223,Z6216,Z2223,Z2223⟩,⟨Z2978,Z7242,Z2978,Z2978⟩⟩,⟨⟨(R u80 (R Z826 u76 76) 80),Z4550,(R u80 (R Z826 u76 76) 80),(R u80 (R Z826 u76 76) 80)⟩,⟨(R u88 Z1637 88),(R (R (R Z5503 u60 60) u120 120) u124 124),(R u88 Z1637 88),(R u88 Z1637 88)⟩,⟨(R u45 Z2336 45),(R Z6540 u104 104),(R u45 Z2336 45),(R u45 Z2336 45)⟩,⟨(R u64 Z3266 64),(R Z7539 u104 104),(R u64 Z3266 64),(R u64 Z3266 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3337,Z7618,(R u1 Z11 1)⟩,⟨Z927,(R (R Z4663 u60 60) u124 124),Z927,Z927⟩,⟨Z1737,(R (R (R Z5581 u60 60) u120 120) u124 124),Z1737,Z1737⟩,⟨(R u45 Z2395 45),(R Z6606 u104 104),(R u45 Z2395 45),(R u45 Z2395 45)⟩⟩,⟨⟨(R u12 Z146 12),Z3613,(R u12 Z146 12),(R u12 Z146 12)⟩,⟨Z1160,(R (R (R Z4823 u60 60) u72 72) u124 124),Z1160,Z1160⟩,⟨(R u109 (R u103 Z1899 103) 109),(R (R Z5786 u60 60) u124 124),(R u109 (R u103 Z1899 103) 109),(R u109 (R u103 Z1899 103) 109)⟩,⟨Z2575,Z6796,Z2575,Z2575⟩⟩,⟨⟨Z354,Z3823,Z354,Z354⟩,⟨Z1368,Z5164,Z1368,Z1368⟩,⟨Z2136,Z6014,Z2136,Z2136⟩,⟨(R Z2781 u120 120),Z6953,(R Z2781 u120 120),(R Z2781 u120 120)⟩⟩,⟨⟨(R u12 Z579 12),(R (R Z4243 u60 60) u124 124),(R u12 Z579 12),(R u12 Z579 12)⟩,⟨(R u93 Z1498 93),(R Z5383 u84 84),(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u12 Z2255 12),Z6358,(R u12 Z2255 12),(R u12 Z2255 12)⟩,⟨(R Z3024 u60 60),Z7330,(R Z3024 u60 60),(R Z3024 u60 60)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3401,Z7718,(R u65 Z31 65)⟩,⟨Z981,Z4708,Z981,Z981⟩,⟨(R u103 Z1796 103),(R (R Z5644 u60 60) u124 124),(R u103 Z1796 103),(R u103 Z1796 103)⟩,⟨(R u80 Z2468 80),Z6648,(R u80 Z2468 80),(R u80 Z2468 80)⟩⟩,⟨⟨(R u65 Z221 65),Z3652,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1193,(R (R (R Z4886 u60 60) u72 72) u124 124),Z1193,Z1193⟩,⟨Z1947,Z5842,Z1947,Z1947⟩,⟨(R u113 Z2614 113),Z6830,(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨Z455,Z3866,Z455,Z455⟩,⟨Z1401,(R (R Z5204 u84 84) u120 120),Z1401,Z1401⟩,⟨Z2174,Z6075,Z2174,Z2174⟩,⟨(R u103 Z2832 103),Z7017,(R u103 Z2832 103),(R u103 Z2832 103)⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),(R Z4355 u120 120),(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u93 Z1532 93),(R (R Z5414 u84 84) u120 120),(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u45 Z2302 45),Z6412,(R u45 Z2302 45),(R u45 Z2302 45)⟩,⟨(R u45 (R u29 Z3121 29) 45),(R Z7370 u104 104),(R u45 (R u29 Z3121 29) 45),(R u45 (R u29 Z3121 29) 45)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3467,Z7752,(R u65 Z64 65)⟩,⟨(R Z1010 u24 24),Z4732,(R Z1010 u24 24),(R Z1010 u24 24)⟩,⟨Z1826,Z5701,Z1826,Z1826⟩,⟨(R u113 Z2508 113),Z6696,(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨Z267,Z3710,Z267,Z267⟩,⟨(R u93 Z1299 93),(R Z5081 u84 84),(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨(R u103 Z2019 103),Z5868,(R u103 Z2019 103),(R u103 Z2019 103)⟩,⟨(R (R (R Z2676 u84 84) u120 120) u124 124),Z6849,(R (R (R Z2676 u84 84) u120 120) u124 124),(R (R (R Z2676 u84 84) u120 120) u124 124)⟩⟩,⟨⟨(R Z508 u76 76),(R Z4031 u72 72),(R Z508 u76 76),(R Z508 u76 76)⟩,⟨(R u12 Z1425 12),(R (R Z5304 u60 60) u124 124),(R u12 Z1425 12),(R u12 Z1425 12)⟩,⟨Z2198,Z6172,Z2198,Z2198⟩,⟨(R u113 Z2921 113),Z7177,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R Z748 u16 16),Z4519,(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R u93 Z1580 93),(R (R Z5470 u60 60) u124 124),(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u109 Z2323 109),Z6500,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨(R Z3208 u128 128),Z7495,(R Z3208 u128 128),(R Z3208 u128 128)⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3531,(R Z7800 u104 104),(R u1 Z101 1)⟩,⟨(R Z1118 u24 24),(R (R Z4788 u72 72) u84 84),(R Z1118 u24 24),(R Z1118 u24 24)⟩,⟨Z1848,(R (R (R Z5747 u60 60) u120 120) u124 124),Z1848,Z1848⟩,⟨(R u49 Z2526 49),Z6753,(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨Z300,Z3759,Z300,Z300⟩,⟨Z1344,Z5122,Z1344,Z1344⟩,⟨Z2047,Z5986,Z2047,Z2047⟩,⟨Z2743,Z6870,Z2743,Z2743⟩⟩,⟨⟨Z555,Z4163,Z555,Z555⟩,⟨(R u29 Z1477 29),(R Z5347 u84 84),(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨Z2230,Z6224,Z2230,Z2230⟩,⟨Z2991,Z7259,Z2991,Z2991⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z4555,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u88 (R u80 Z1646 80) 88),(R (R Z5507 u60 60) u124 124),(R u88 (R u80 Z1646 80) 88),(R u88 (R u80 Z1646 80) 88)⟩,⟨(R u109 Z2356 109),Z6550,(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨(R u64 Z3273 64),(R Z7543 u104 104),(R u64 Z3273 64),(R u64 Z3273 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3357,Z7691,(R u65 Z19 65)⟩,⟨(R Z932 u84 84),(R (R Z4683 u60 60) u124 124),(R Z932 u84 84),(R Z932 u84 84)⟩,⟨Z1755,(R (R Z5595 u60 60) u124 124),Z1755,Z1755⟩,⟨(R u109 Z2411 109),(R Z6616 u104 104),(R u109 Z2411 109),(R u109 Z2411 109)⟩⟩,⟨⟨(R u12 Z158 12),Z3632,(R u12 Z158 12),(R u12 Z158 12)⟩,⟨(R Z1170 u24 24),(R (R (R Z4846 u60 60) u72 72) u124 124),(R Z1170 u24 24),(R Z1170 u24 24)⟩,⟨(R u109 (R u103 Z1912 103) 109),Z5800,(R u109 (R u103 Z1912 103) 109),(R u109 (R u103 Z1912 103) 109)⟩,⟨(R u49 Z2579 49),Z6801,(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨(R (R Z374 u16 16) u24 24),Z3842,(R (R Z374 u16 16) u24 24),(R (R Z374 u16 16) u24 24)⟩,⟨Z1381,(R (R Z5180 u60 60) u124 124),Z1381,Z1381⟩,⟨Z2156,Z6022,Z2156,Z2156⟩,⟨Z2785,Z6986,Z2785,Z2785⟩⟩,⟨⟨(R (R u12 Z586 12) u16 16),(R Z4253 u84 84),(R (R u12 Z586 12) u16 16),(R (R u12 Z586 12) u16 16)⟩,⟨(R u29 Z1502 29),(R Z5389 u84 84),(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨Z2269,Z6368,Z2269,Z2269⟩,⟨Z3041,Z7347,Z3041,Z3041⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3434,Z7735,(R u1 Z36 1)⟩,⟨(R Z986 u84 84),(R Z4715 u120 120),(R Z986 u84 84),(R Z986 u84 84)⟩,⟨(R u103 Z1808 103),(R (R Z5650 u60 60) u124 124),(R u103 Z1808 103),(R u103 Z1808 103)⟩,⟨(R u49 Z2492 49),Z6664,(R u49 Z2492 49),(R u49 Z2492 49)⟩⟩,⟨⟨(R u65 Z233 65),Z3660,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R u88 (R (R Z1248 u72 72) u84 84) 88),(R (R (R (R Z4898 u60 60) u72 72) u120 120) u124 124),(R u88 (R (R Z1248 u72 72) u84 84) 88),(R u88 (R (R Z1248 u72 72) u84 84) 88)⟩,⟨Z1957,(R (R Z5851 u60 60) u124 124),Z1957,Z1957⟩,⟨Z2628,Z6834,Z2628,Z2628⟩⟩,⟨⟨(R u12 Z471 12),Z3878,(R u12 Z471 12),(R u12 Z471 12)⟩,⟨Z1407,Z5229,Z1407,Z1407⟩,⟨Z2178,Z6086,Z2178,Z2178⟩,⟨(R u64 Z2842 64),Z7057,(R u64 Z2842 64),(R u64 Z2842 64)⟩⟩,⟨⟨(R Z694 u16 16),(R Z4407 u120 120),(R Z694 u16 16),(R Z694 u16 16)⟩,⟨(R u93 Z1536 93),(R (R Z5428 u60 60) u124 124),(R u93 Z1536 93),(R u93 Z1536 93)⟩,⟨(R u45 Z2307 45),Z6422,(R u45 Z2307 45),(R u45 Z2307 45)⟩,⟨(R u109 (R u93 Z3147 93) 109),Z7377,(R u109 (R u93 Z3147 93) 109),(R u109 (R u93 Z3147 93) 109)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3496,(R Z7769 u104 104),(R u65 Z68 65)⟩,⟨(R u29 Z1044 29),(R Z4758 u72 72),(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z1830,(R (R Z5714 u60 60) u124 124),Z1830,Z1830⟩,⟨(R u113 Z2512 113),(R Z6723 u104 104),(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨Z281,Z3718,Z281,Z281⟩,⟨Z1322,(R (R (R Z5085 u60 60) u84 84) u124 124),Z1322,Z1322⟩,⟨(R (R u103 Z2024 103) u104 104),(R (R Z5872 u60 60) u124 124),(R (R u103 Z2024 103) u104 104),(R (R u103 Z2024 103) u104 104)⟩,⟨(R (R (R Z2680 u84 84) u120 120) u124 124),Z6854,(R (R (R Z2680 u84 84) u120 120) u124 124),(R (R (R Z2680 u84 84) u120 120) u124 124)⟩⟩,⟨⟨Z512,(R (R (R Z4039 u60 60) u72 72) u124 124),Z512,Z512⟩,⟨(R (R Z1460 u76 76) u84 84),(R (R Z5311 u60 60) u124 124),(R (R Z1460 u76 76) u84 84),(R (R Z1460 u76 76) u84 84)⟩,⟨Z2211,Z6190,Z2211,Z2211⟩,⟨(R u113 Z2934 113),Z7186,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨Z767,(R Z4538 u120 120),Z767,Z767⟩,⟨(R u93 Z1590 93),Z5479,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u109 Z2328 109),Z6510,(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨Z3228,Z7513,Z3228,Z3228⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3538,(R Z7806 u104 104),(R u65 Z115 65)⟩,⟨(R u88 Z1124 88),(R (R (R Z4795 u72 72) u84 84) u120 120),(R u88 Z1124 88),(R u88 Z1124 88)⟩,⟨Z1858,Z5754,Z1858,Z1858⟩,⟨(R u49 Z2531 49),Z6758,(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨(R Z322 u39 39),Z3765,(R Z322 u39 39),(R Z322 u39 39)⟩,⟨Z1348,(R Z5134 u120 120),Z1348,Z1348⟩,⟨(R Z2051 u39 39),Z5993,(R Z2051 u39 39),(R Z2051 u39 39)⟩,⟨Z2750,Z6875,Z2750,Z2750⟩⟩,⟨⟨(R Z559 u76 76),(R Z4175 u120 120),(R Z559 u76 76),(R Z559 u76 76)⟩,⟨(R u93 Z1486 93),(R Z5358 u84 84),(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨Z2236,(R Z6262 u104 104),Z2236,Z2236⟩,⟨(R Z2995 u124 124),(R Z7267 u104 104),(R Z2995 u124 124),(R Z2995 u124 124)⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R (R Z4579 u60 60) u124 124),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5536,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u109 Z2360 109),Z6560,(R u109 Z2360 109),(R u109 Z2360 109)⟩,⟨(R u64 Z3280 64),Z7559,(R u64 Z3280 64),(R u64 Z3280 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3382,Z7699,(R u65 Z23 65)⟩,⟨Z941,(R Z4694 u120 120),Z941,Z941⟩,⟨Z1760,(R (R Z5622 u60 60) u124 124),Z1760,Z1760⟩,⟨(R u109 Z2421 109),Z6630,(R u109 Z2421 109),(R u109 Z2421 109)⟩⟩,⟨⟨Z164,Z3639,Z164,Z164⟩,⟨(R u88 Z1175 88),(R Z4862 u72 72),(R u88 Z1175 88),(R u88 Z1175 88)⟩,⟨Z1931,(R (R Z5808 u60 60) u124 124),Z1931,Z1931⟩,⟨(R u49 Z2590 49),Z6808,(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨(R (R Z379 u16 16) u24 24),Z3848,(R (R Z379 u16 16) u24 24),(R (R Z379 u16 16) u24 24)⟩,⟨Z1390,Z5186,Z1390,Z1390⟩,⟨Z2160,Z6038,Z2160,Z2160⟩,⟨Z2796,Z6994,Z2796,Z2796⟩⟩,⟨⟨(R (R u12 Z591 12) u16 16),(R Z4280 u84 84),(R (R u12 Z591 12) u16 16),(R (R u12 Z591 12) u16 16)⟩,⟨(R u29 Z1507 29),(R Z5403 u84 84),(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R Z2290 u76 76),Z6378,(R Z2290 u76 76),(R Z2290 u76 76)⟩,⟨Z3045,Z7355,Z3045,Z3045⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3455,(R Z7741 u104 104),(R u1 Z40 1)⟩,⟨Z993,(R Z4720 u120 120),Z993,Z993⟩,⟨Z1818,(R (R Z5677 u60 60) u124 124),Z1818,Z1818⟩,⟨(R u49 Z2497 49),Z6678,(R u49 Z2497 49),(R u49 Z2497 49)⟩⟩,⟨⟨Z251,Z3674,Z251,Z251⟩,⟨(R (R u88 (R (R Z1252 u72 72) u84 84) 88) u120 120),(R (R (R Z4902 u60 60) u72 72) u124 124),(R (R u88 (R (R Z1252 u72 72) u84 84) 88) u120 120),(R (R u88 (R (R Z1252 u72 72) u84 84) 88) u120 120)⟩,⟨(R Z1971 u104 104),(R Z5859 u120 120),(R Z1971 u104 104),(R Z1971 u104 104)⟩,⟨Z2647,Z6839,Z2647,Z2647⟩⟩,⟨⟨Z478,(R Z3979 u72 72),Z478,Z478⟩,⟨Z1411,(R (R Z5265 u60 60) u124 124),Z1411,Z1411⟩,⟨Z2183,Z6132,Z2183,Z2183⟩,⟨(R u64 Z2848 64),Z7096,(R u64 Z2848 64),(R u64 Z2848 64)⟩⟩,⟨⟨(R u80 Z711 80),(R Z4454 u120 120),(R u80 Z711 80),(R u80 Z711 80)⟩,⟨(R u29 Z1556 29),(R (R Z5440 u60 60) u124 124),(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u109 Z2315 109),Z6430,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨(R u64 Z3172 64),Z7386,(R u64 Z3172 64),(R u64 Z3172 64)⟩⟩⟩,⟨⟨⟨Z87,Z3503,Z7776,Z87⟩,⟨(R u93 Z1076 93),(R Z4766 u72 72),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1834,(R (R Z5735 u60 60) u124 124),Z1834,Z1834⟩,⟨(R u113 Z2516 113),Z6732,(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨Z292,Z3729,Z292,Z292⟩,⟨Z1329,Z5093,Z1329,Z1329⟩,⟨(R (R u103 Z2028 103) u104 104),Z5956,(R (R u103 Z2028 103) u104 104),(R (R u103 Z2028 103) u104 104)⟩,⟨(R u113 Z2714 113),(R Z6859 u104 104),(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨(R u12 Z519 12),Z4123,(R u12 Z519 12),(R u12 Z519 12)⟩,⟨(R (R (R Z1465 u76 76) u84 84) u124 124),(R Z5321 u84 84),(R (R (R Z1465 u76 76) u84 84) u124 124),(R (R (R Z1465 u76 76) u84 84) u124 124)⟩,⟨Z2218,Z6206,Z2218,Z2218⟩,⟨Z2952,Z7220,Z2952,Z2952⟩⟩,⟨⟨(R u80 Z813 80),(R (R Z4543 u60 60) u124 124),(R u80 Z813 80),(R u80 Z813 80)⟩,⟨(R u93 Z1594 93),(R Z5499 u120 120),(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R u45 Z2332 45),Z6518,(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨(R Z3259 u128 128),Z7517,(R Z3259 u128 128),(R Z3259 u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3563,Z7818,(R u65 Z125 65)⟩,⟨(R u88 Z1134 88),(R Z4799 u72 72),(R u88 Z1134 88),(R u88 Z1134 88)⟩,⟨(R Z1865 u104 104),(R (R Z5771 u60 60) u124 124),(R Z1865 u104 104),(R Z1865 u104 104)⟩,⟨(R u113 Z2551 113),Z6769,(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨Z340,Z3794,Z340,Z340⟩,⟨Z1354,Z5147,Z1354,Z1354⟩,⟨(R u45 Z2084 45),(R Z6000 u104 104),(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨Z2757,Z6901,Z2757,Z2757⟩⟩,⟨⟨(R Z563 u76 76),Z4203,(R Z563 u76 76),(R Z563 u76 76)⟩,⟨(R u93 Z1490 93),(R (R (R Z5370 u60 60) u84 84) u124 124),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨Z2240,Z6272,Z2240,Z2240⟩,⟨Z3011,Z7285,Z3011,Z3011⟩⟩,⟨⟨Z883,Z4595,Z883,Z883⟩,⟨(R u113 (R u65 Z1704 65) 113),(R (R Z5556 u60 60) u124 124),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u109 Z2364 109),Z6576,(R u109 Z2364 109),(R u109 Z2364 109)⟩,⟨Z3320,Z7582,Z3320,Z3320⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3328,(R Z7606 u104 104),(R u1 Z4 1)⟩,⟨Z907,(R (R Z4612 u60 60) u124 124),Z907,Z907⟩,⟨Z1734,(R (R Z5578 u60 60) u124 124),Z1734,Z1734⟩,⟨(R u45 Z2385 45),Z6592,(R u45 Z2385 45),(R u45 Z2385 45)⟩⟩,⟨⟨(R u65 Z130 65),Z3589,Z7844,(R u65 Z130 65)⟩,⟨Z1140,(R Z4811 u72 72),Z1140,Z1140⟩,⟨(R Z1870 u104 104),Z5781,(R Z1870 u104 104),(R Z1870 u104 104)⟩,⟨(R u113 Z2556 113),Z6777,(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨(R u103 Z345 103),Z3811,(R u103 Z345 103),(R u103 Z345 103)⟩,⟨Z1359,(R Z5161 u120 120),Z1359,Z1359⟩,⟨(R u109 Z2122 109),Z6008,(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨Z2778,Z6930,Z2778,Z2778⟩⟩,⟨⟨(R u12 Z573 12),Z4235,(R u12 Z573 12),(R u12 Z573 12)⟩,⟨(R u93 Z1495 93),(R (R (R Z5379 u60 60) u84 84) u124 124),(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u12 Z2246 12),Z6286,(R u12 Z2246 12),(R u12 Z2246 12)⟩,⟨(R Z3021 u60 60),Z7321,(R Z3021 u60 60),(R Z3021 u60 60)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3395,(R Z7709 u104 104),(R u65 Z28 65)⟩,⟨Z962,(R (R Z4700 u60 60) u124 124),Z962,Z962⟩,⟨(R Z1788 u39 39),Z5637,(R Z1788 u39 39),(R Z1788 u39 39)⟩,⟨(R u64 Z2449 64),Z6638,(R u64 Z2449 64),(R u64 Z2449 64)⟩⟩,⟨⟨(R (R (R Z192 u72 72) u76 76) u84 84),Z3647,(R (R (R Z192 u72 72) u76 76) u84 84),(R (R (R Z192 u72 72) u76 76) u84 84)⟩,⟨(R u88 Z1181 88),(R Z4874 u72 72),(R u88 Z1181 88),(R u88 Z1181 88)⟩,⟨Z1943,Z5816,Z1943,Z1943⟩,⟨(R u113 Z2605 113),Z6814,(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨(R u65 Z441 65),Z3856,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1395,(R Z5193 u84 84),Z1395,Z1395⟩,⟨Z2166,(R Z6070 u104 104),Z2166,Z2166⟩,⟨(R u103 Z2829 103),(R Z7013 u104 104),(R u103 Z2829 103),(R u103 Z2829 103)⟩⟩,⟨⟨(R u109 (R u93 Z654 93) 109),Z4331,(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨(R u93 Z1529 93),(R Z5411 u84 84),(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨(R u45 Z2297 45),Z6405,(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨(R Z3050 u124 124),Z7363,(R Z3050 u124 124),(R Z3050 u124 124)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3463,Z7748,(R u1 Z45 1)⟩,⟨Z1004,(R (R Z4727 u60 60) u124 124),Z1004,Z1004⟩,⟨Z1823,(R Z5698 u120 120),Z1823,Z1823⟩,⟨(R u49 Z2505 49),Z6684,(R u49 Z2505 49),(R u49 Z2505 49)⟩⟩,⟨⟨Z262,Z3691,Z262,Z262⟩,⟨(R u93 Z1287 93),(R Z5076 u84 84),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R Z1976 u104 104),(R Z5865 u120 120),(R Z1976 u104 104),(R Z1976 u104 104)⟩,⟨(R Z2653 u60 60),Z6845,(R Z2653 u60 60),(R Z2653 u60 60)⟩⟩,⟨⟨Z504,(R Z4015 u72 72),Z504,Z504⟩,⟨(R u12 Z1416 12),(R (R Z5300 u60 60) u124 124),(R u12 Z1416 12),(R u12 Z1416 12)⟩,⟨Z2193,Z6150,Z2193,Z2193⟩,⟨(R Z2863 u24 24),(R Z7150 u104 104),(R Z2863 u24 24),(R Z2863 u24 24)⟩⟩,⟨⟨(R Z745 u16 16),(R (R Z4502 u60 60) u124 124),(R Z745 u16 16),(R Z745 u16 16)⟩,⟨(R u29 Z1567 29),(R Z5460 u120 120),(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u109 Z2320 109),Z6442,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨(R Z3205 u128 128),Z7491,(R Z3205 u128 128),(R Z3205 u128 128)⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3527,Z7789,(R u1 Z92 1)⟩,⟨Z1095,(R Z4782 u72 72),Z1095,Z1095⟩,⟨Z1840,(R (R Z5744 u60 60) u124 124),Z1840,Z1840⟩,⟨(R u49 Z2523 49),Z6743,(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨(R Z297 u72 72),Z3741,(R Z297 u72 72),(R Z297 u72 72)⟩,⟨Z1341,Z5110,Z1341,Z1341⟩,⟨Z2044,Z5974,Z2044,Z2044⟩,⟨Z2736,Z6865,Z2736,Z2736⟩⟩,⟨⟨Z550,Z4147,Z550,Z550⟩,⟨(R u29 Z1473 29),(R (R (R Z5337 u60 60) u84 84) u124 124),(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨Z2224,Z6218,Z2224,Z2224⟩,⟨Z2979,(R Z7249 u104 104),Z2979,Z2979⟩⟩,⟨⟨(R u80 (R Z827 u72 72) 80),Z4551,(R u80 (R Z827 u72 72) 80),(R u80 (R Z827 u72 72) 80)⟩,⟨(R u88 (R u80 Z1640 80) 88),(R Z5504 u120 120),(R u88 (R u80 Z1640 80) 88),(R u88 (R u80 Z1640 80) 88)⟩,⟨(R u45 Z2337 45),Z6541,(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨(R u64 Z3267 64),(R Z7540 u104 104),(R u64 Z3267 64),(R u64 Z3267 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3351,Z7625,(R u1 Z12 1)⟩,⟨Z928,Z4667,Z928,Z928⟩,⟨Z1749,(R (R Z5584 u60 60) u124 124),Z1749,Z1749⟩,⟨(R u45 Z2398 45),(R Z6608 u104 104),(R u45 Z2398 45),(R u45 Z2398 45)⟩⟩,⟨⟨(R u12 Z149 12),Z3614,(R u12 Z149 12),(R u12 Z149 12)⟩,⟨Z1165,(R Z4831 u72 72),Z1165,Z1165⟩,⟨(R u109 Z1905 109),(R (R Z5787 u60 60) u124 124),(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨(R u49 Z2576 49),(R Z6798 u104 104),(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨Z357,Z3824,Z357,Z357⟩,⟨Z1369,Z5173,Z1369,Z1369⟩,⟨Z2150,Z6016,Z2150,Z2150⟩,⟨(R Z2782 u120 120),Z6965,(R Z2782 u120 120),(R Z2782 u120 120)⟩⟩,⟨⟨(R u12 Z580 12),Z4247,(R u12 Z580 12),(R u12 Z580 12)⟩,⟨(R u93 Z1499 93),(R (R Z5386 u84 84) u120 120),(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u12 Z2257 12),Z6360,(R u12 Z2257 12),(R u12 Z2257 12)⟩,⟨Z3025,Z7344,Z3025,Z3025⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3427,Z7725,(R u65 Z32 65)⟩,⟨(R Z983 u84 84),(R (R (R Z4710 u60 60) u120 120) u124 124),(R Z983 u84 84),(R Z983 u84 84)⟩,⟨(R u103 Z1797 103),Z5645,(R u103 Z1797 103),(R u103 Z1797 103)⟩,⟨(R u80 Z2474 80),Z6654,(R u80 Z2474 80),(R u80 Z2474 80)⟩⟩,⟨⟨(R u65 Z226 65),Z3653,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1194,(R Z4888 u72 72),Z1194,Z1194⟩,⟨Z1948,(R (R Z5844 u60 60) u124 124),Z1948,Z1948⟩,⟨(R u113 Z2615 113),(R Z6831 u104 104),(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨Z459,Z3868,Z459,Z459⟩,⟨Z1402,(R (R (R Z5205 u60 60) u84 84) u124 124),Z1402,Z1402⟩,⟨Z2175,Z6080,Z2175,Z2175⟩,⟨(R u103 Z2833 103),Z7022,(R u103 Z2833 103),(R u103 Z2833 103)⟩⟩,⟨⟨Z671,(R (R Z4359 u60 60) u124 124),Z671,Z671⟩,⟨(R u93 Z1533 93),(R (R (R Z5415 u60 60) u84 84) u124 124),(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u45 Z2303 45),Z6414,(R u45 Z2303 45),(R u45 Z2303 45)⟩,⟨(R u45 (R u29 Z3124 29) 45),(R Z7371 u104 104),(R u45 (R u29 Z3124 29) 45),(R u45 (R u29 Z3124 29) 45)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3488,Z7754,(R u65 Z65 65)⟩,⟨(R Z1014 u24 24),(R Z4754 u72 72),(R Z1014 u24 24),(R Z1014 u24 24)⟩,⟨Z1827,(R (R (R Z5702 u60 60) u120 120) u124 124),Z1827,Z1827⟩,⟨(R u113 Z2509 113),Z6702,(R u113 Z2509 113),(R u113 Z2509 113)⟩⟩,⟨⟨Z268,Z3712,Z268,Z268⟩,⟨Z1304,(R Z5082 u84 84),Z1304,Z1304⟩,⟨(R u103 Z2020 103),(R (R (R Z5869 u60 60) u120 120) u124 124),(R u103 Z2020 103),(R u103 Z2020 103)⟩,⟨(R (R Z2677 u84 84) u120 120),Z6850,(R (R Z2677 u84 84) u120 120),(R (R Z2677 u84 84) u120 120)⟩⟩,⟨⟨(R Z509 u76 76),(R (R Z4035 u72 72) u120 120),(R Z509 u76 76),(R Z509 u76 76)⟩,⟨(R u12 Z1427 12),Z5306,(R u12 Z1427 12),(R u12 Z1427 12)⟩,⟨Z2199,Z6178,Z2199,Z2199⟩,⟨(R u113 Z2927 113),Z7178,(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨(R u80 Z755 80),Z4527,(R u80 Z755 80),(R u80 Z755 80)⟩,⟨(R u93 Z1581 93),Z5474,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u109 Z2324 109),(R Z6504 u104 104),(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z3209,Z7496,Z3209,Z3209⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3533,(R Z7801 u104 104),(R u1 Z102 1)⟩,⟨(R Z1119 u24 24),(R (R Z4789 u72 72) u84 84),(R Z1119 u24 24),(R Z1119 u24 24)⟩,⟨Z1852,(R Z5748 u120 120),Z1852,Z1852⟩,⟨(R u49 Z2527 49),Z6755,(R u49 Z2527 49),(R u49 Z2527 49)⟩⟩,⟨⟨Z303,Z3760,Z303,Z303⟩,⟨Z1345,(R (R Z5124 u60 60) u124 124),Z1345,Z1345⟩,⟨Z2048,Z5988,Z2048,Z2048⟩,⟨Z2744,Z6871,Z2744,Z2744⟩⟩,⟨⟨Z556,Z4167,Z556,Z556⟩,⟨(R u29 Z1483 29),(R (R (R Z5349 u60 60) u84 84) u124 124),(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨Z2231,Z6250,Z2231,Z2231⟩,⟨Z2992,Z7263,Z2992,Z2992⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z4563,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u88 (R u80 Z1649 80) 88),Z5508,(R u88 (R u80 Z1649 80) 88),(R u88 (R u80 Z1649 80) 88)⟩,⟨(R u109 Z2357 109),Z6552,(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨(R u64 Z3274 64),(R Z7544 u104 104),(R u64 Z3274 64),(R u64 Z3274 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3359,Z7692,(R u65 Z20 65)⟩,⟨(R Z933 u84 84),Z4687,(R Z933 u84 84),(R Z933 u84 84)⟩,⟨Z1756,(R (R Z5605 u60 60) u124 124),Z1756,Z1756⟩,⟨(R u109 Z2412 109),(R Z6620 u104 104),(R u109 Z2412 109),(R u109 Z2412 109)⟩⟩,⟨⟨(R u12 Z159 12),Z3633,(R u12 Z159 12),(R u12 Z159 12)⟩,⟨(R Z1171 u24 24),(R (R Z4855 u72 72) u120 120),(R Z1171 u24 24),(R Z1171 u24 24)⟩,⟨Z1924,Z5802,Z1924,Z1924⟩,⟨(R u49 Z2587 49),Z6802,(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨(R Z375 u16 16),Z3843,(R Z375 u16 16),(R Z375 u16 16)⟩,⟨Z1383,(R Z5183 u120 120),Z1383,Z1383⟩,⟨Z2157,Z6024,Z2157,Z2157⟩,⟨(R Z2786 u120 120),Z6987,(R Z2786 u120 120),(R Z2786 u120 120)⟩⟩,⟨⟨(R (R u12 Z587 12) u16 16),(R Z4274 u84 84),(R (R u12 Z587 12) u16 16),(R (R u12 Z587 12) u16 16)⟩,⟨(R u29 Z1503 29),(R (R Z5399 u84 84) u120 120),(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨Z2270,(R Z6370 u104 104),Z2270,Z2270⟩,⟨Z3042,Z7351,Z3042,Z3042⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3451,Z7736,(R u1 Z37 1)⟩,⟨Z988,(R Z4716 u120 120),Z988,Z988⟩,⟨(R u103 Z1809 103),(R (R Z5651 u60 60) u124 124),(R u103 Z1809 103),(R u103 Z1809 103)⟩,⟨(R u49 Z2493 49),Z6668,(R u49 Z2493 49),(R u49 Z2493 49)⟩⟩,⟨⟨Z244,Z3661,Z244,Z244⟩,⟨(R (R u88 (R Z1249 u84 84) 88) u120 120),(R (R Z4899 u72 72) u120 120),(R (R u88 (R Z1249 u84 84) 88) u120 120),(R (R u88 (R Z1249 u84 84) 88) u120 120)⟩,⟨Z1967,(R Z5853 u120 120),Z1967,Z1967⟩,⟨Z2635,Z6835,Z2635,Z2635⟩⟩,⟨⟨(R u12 Z472 12),Z3879,(R u12 Z472 12),(R u12 Z472 12)⟩,⟨Z1408,(R (R Z5244 u60 60) u124 124),Z1408,Z1408⟩,⟨Z2180,Z6092,Z2180,Z2180⟩,⟨Z2843,Z7061,Z2843,Z2843⟩⟩,⟨⟨(R Z695 u16 16),(R (R Z4410 u60 60) u124 124),(R Z695 u16 16),(R Z695 u16 16)⟩,⟨Z1553,Z5432,Z1553,Z1553⟩,⟨(R u45 Z2312 45),Z6424,(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨(R u109 (R u93 Z3150 93) 109),Z7381,(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3498,(R Z7770 u104 104),(R u65 Z69 65)⟩,⟨(R u29 Z1050 29),(R Z4761 u72 72),(R u29 Z1050 29),(R u29 Z1050 29)⟩,⟨Z1831,(R Z5721 u120 120),Z1831,Z1831⟩,⟨(R u113 Z2513 113),Z6725,(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨Z282,Z3719,Z282,Z282⟩,⟨Z1323,(R Z5087 u84 84),Z1323,Z1323⟩,⟨(R (R u103 Z2025 103) u104 104),(R Z5922 u104 104),(R (R u103 Z2025 103) u104 104),(R (R u103 Z2025 103) u104 104)⟩,⟨(R u49 Z2682 49),(R Z6856 u104 104),(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨(R u12 Z513 12),(R (R (R Z4040 u60 60) u72 72) u124 124),(R u12 Z513 12),(R u12 Z513 12)⟩,⟨(R (R Z1462 u76 76) u124 124),(R Z5315 u84 84),(R (R Z1462 u76 76) u124 124),(R (R Z1462 u76 76) u124 124)⟩,⟨Z2212,Z6192,Z2212,Z2212⟩,⟨(R u113 Z2939 113),Z7204,(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩,⟨⟨Z776,(R Z4539 u120 120),Z776,Z776⟩,⟨(R u93 Z1591 93),Z5480,(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨Z2329,Z6512,Z2329,Z2329⟩,⟨Z3229,(R Z7514 u104 104),Z3229,Z3229⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3539,(R Z7808 u104 104),(R u65 Z116 65)⟩,⟨(R u88 Z1125 88),(R (R (R (R Z4796 u60 60) u72 72) u84 84) u124 124),(R u88 Z1125 88),(R u88 Z1125 88)⟩,⟨Z1859,(R Z5757 u120 120),Z1859,Z1859⟩,⟨(R u49 Z2532 49),Z6759,(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨(R Z323 u39 39),Z3767,(R Z323 u39 39),(R Z323 u39 39)⟩,⟨Z1349,(R (R Z5135 u60 60) u124 124),Z1349,Z1349⟩,⟨(R Z2053 u39 39),Z5994,(R Z2053 u39 39),(R Z2053 u39 39)⟩,⟨Z2754,Z6876,Z2754,Z2754⟩⟩,⟨⟨(R Z560 u76 76),(R (R Z4179 u60 60) u124 124),(R Z560 u76 76),(R Z560 u76 76)⟩,⟨(R u93 Z1487 93),(R (R Z5359 u84 84) u120 120),(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨Z2237,(R Z6264 u104 104),Z2237,Z2237⟩,⟨(R Z2996 u124 124),Z7272,(R Z2996 u124 124),(R Z2996 u124 124)⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R (R Z4580 u60 60) u124 124),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R (R Z5539 u60 60) u124 124),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u109 Z2361 109),Z6564,(R u109 Z2361 109),(R u109 Z2361 109)⟩,⟨(R u64 Z3284 64),Z7578,(R u64 Z3284 64),(R u64 Z3284 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3385,Z7703,(R u65 Z24 65)⟩,⟨Z954,(R Z4695 u120 120),Z954,Z954⟩,⟨Z1761,Z5633,Z1761,Z1761⟩,⟨(R u109 (R u103 Z2422 103) 109),Z6632,(R u109 (R u103 Z2422 103) 109),(R u109 (R u103 Z2422 103) 109)⟩⟩,⟨⟨(R (R (R Z188 u72 72) u76 76) u84 84),Z3641,(R (R (R Z188 u72 72) u76 76) u84 84),(R (R (R Z188 u72 72) u76 76) u84 84)⟩,⟨(R u88 Z1177 88),(R (R Z4864 u72 72) u120 120),(R u88 Z1177 88),(R u88 Z1177 88)⟩,⟨Z1936,(R (R (R Z5811 u60 60) u120 120) u124 124),Z1936,Z1936⟩,⟨(R u49 Z2591 49),(R Z6810 u104 104),(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨(R u1 Z408 1),Z3850,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1391,(R (R (R Z5187 u60 60) u120 120) u124 124),Z1391,Z1391⟩,⟨Z2161,Z6061,Z2161,Z2161⟩,⟨(R Z2810 u39 39),Z6995,(R Z2810 u39 39),(R Z2810 u39 39)⟩⟩,⟨⟨Z618,(R Z4296 u84 84),Z618,Z618⟩,⟨(R u29 Z1508 29),(R (R (R Z5405 u60 60) u84 84) u124 124),(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R (R Z2291 u76 76) u124 124),Z6382,(R (R Z2291 u76 76) u124 124),(R (R Z2291 u76 76) u124 124)⟩,⟨(R Z3046 u124 124),Z7356,(R Z3046 u124 124),(R Z3046 u124 124)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3456,(R Z7742 u104 104),(R u1 Z41 1)⟩,⟨Z997,(R (R Z4722 u60 60) u124 124),Z997,Z997⟩,⟨Z1819,(R Z5689 u120 120),Z1819,Z1819⟩,⟨(R u49 Z2499 49),Z6680,(R u49 Z2499 49),(R u49 Z2499 49)⟩⟩,⟨⟨Z256,Z3675,Z256,Z256⟩,⟨(R (R u88 (R (R Z1253 u72 72) u84 84) 88) u120 120),(R Z4903 u72 72),(R (R u88 (R (R Z1253 u72 72) u84 84) 88) u120 120),(R (R u88 (R (R Z1253 u72 72) u84 84) 88) u120 120)⟩,⟨(R Z1972 u104 104),(R (R Z5860 u60 60) u124 124),(R Z1972 u104 104),(R Z1972 u104 104)⟩,⟨(R Z2649 u60 60),(R Z6840 u104 104),(R Z2649 u60 60),(R Z2649 u60 60)⟩⟩,⟨⟨Z491,(R Z3983 u72 72),Z491,Z491⟩,⟨Z1412,(R (R Z5274 u60 60) u124 124),Z1412,Z1412⟩,⟨Z2184,(R Z6138 u104 104),Z2184,Z2184⟩,⟨(R u64 Z2851 64),(R Z7120 u104 104),(R u64 Z2851 64),(R u64 Z2851 64)⟩⟩,⟨⟨(R u80 Z713 80),(R (R Z4459 u60 60) u124 124),(R u80 Z713 80),(R u80 Z713 80)⟩,⟨(R u29 Z1557 29),Z5445,(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R u109 Z2316 109),Z6432,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z3176,Z7390,Z3176,Z3176⟩⟩⟩,⟨⟨⟨Z88,Z3505,Z7777,Z88⟩,⟨(R u93 Z1077 93),(R Z4767 u72 72),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1835,(R Z5739 u120 120),Z1835,Z1835⟩,⟨(R u113 Z2517 113),Z6734,(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨Z293,Z3733,Z293,Z293⟩,⟨Z1330,Z5097,Z1330,Z1330⟩,⟨(R u103 Z2029 103),Z5958,(R u103 Z2029 103),(R u103 Z2029 103)⟩,⟨(R u113 Z2719 113),(R Z6860 u104 104),(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨(R u12 Z522 12),Z4131,(R u12 Z522 12),(R u12 Z522 12)⟩,⟨(R u29 Z1468 29),(R Z5322 u84 84),(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨Z2219,Z6210,Z2219,Z2219⟩,⟨Z2965,Z7239,Z2965,Z2965⟩⟩,⟨⟨(R u80 Z819 80),(R (R Z4544 u60 60) u124 124),(R u80 Z819 80),(R u80 Z819 80)⟩,⟨(R u93 Z1595 93),(R (R Z5500 u60 60) u124 124),(R u93 Z1595 93),(R u93 Z1595 93)⟩,⟨(R u45 Z2333 45),Z6524,(R u45 Z2333 45),(R u45 Z2333 45)⟩,⟨(R Z3260 u128 128),Z7519,(R Z3260 u128 128),(R Z3260 u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3566,Z7825,(R u65 Z126 65)⟩,⟨(R u88 Z1135 88),(R Z4803 u72 72),(R u88 Z1135 88),(R u88 Z1135 88)⟩,⟨(R Z1866 u104 104),Z5772,(R Z1866 u104 104),(R Z1866 u104 104)⟩,⟨(R u113 Z2552 113),Z6770,(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨(R u103 Z341 103),Z3795,(R u103 Z341 103),(R u103 Z341 103)⟩,⟨Z1355,(R Z5153 u120 120),Z1355,Z1355⟩,⟨(R u109 Z2110 109),Z6001,(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨Z2768,Z6906,Z2768,Z2768⟩⟩,⟨⟨Z564,Z4207,Z564,Z564⟩,⟨(R u93 Z1491 93),(R Z5373 u84 84),(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨Z2241,Z6274,Z2241,Z2241⟩,⟨Z3012,Z7309,Z3012,Z3012⟩⟩,⟨⟨Z894,Z4599,Z894,Z894⟩,⟨(R u113 (R u65 Z1705 65) 113),(R (R Z5569 u60 60) u124 124),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u109 Z2365 109),Z6580,(R u109 Z2365 109),(R u109 Z2365 109)⟩,⟨Z3321,Z7583,Z3321,Z3321⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3333,(R Z7607 u104 104),(R u1 Z6 1)⟩,⟨Z908,Z4615,Z908,Z908⟩,⟨Z1735,Z5579,Z1735,Z1735⟩,⟨(R u45 Z2386 45),Z6596,(R u45 Z2386 45),(R u45 Z2386 45)⟩⟩,⟨⟨Z139,Z3594,Z7846,Z139⟩,⟨Z1146,(R Z4812 u72 72),Z1146,Z1146⟩,⟨Z1871,Z5782,Z1871,Z1871⟩,⟨(R u113 Z2557 113),Z6793,(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨(R u103 Z346 103),Z3813,(R u103 Z346 103),(R u103 Z346 103)⟩,⟨Z1360,(R (R Z5162 u60 60) u124 124),Z1360,Z1360⟩,⟨(R u109 Z2128 109),Z6010,(R u109 Z2128 109),(R u109 Z2128 109)⟩,⟨Z2779,Z6948,Z2779,Z2779⟩⟩,⟨⟨(R u12 Z574 12),(R Z4239 u120 120),(R u12 Z574 12),(R u12 Z574 12)⟩,⟨(R u93 Z1496 93),(R Z5380 u84 84),(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u12 Z2249 12),Z6288,(R u12 Z2249 12),(R u12 Z2249 12)⟩,⟨(R Z3022 u60 60),(R Z7324 u104 104),(R Z3022 u60 60),(R Z3022 u60 60)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3397,Z7712,(R u65 Z29 65)⟩,⟨Z979,Z4704,Z979,Z979⟩,⟨Z1789,(R (R Z5640 u60 60) u124 124),Z1789,Z1789⟩,⟨(R u64 Z2452 64),Z6640,(R u64 Z2452 64),(R u64 Z2452 64)⟩⟩,⟨⟨(R (R (R Z193 u72 72) u76 76) u84 84),Z3649,(R (R (R Z193 u72 72) u76 76) u84 84),(R (R (R Z193 u72 72) u76 76) u84 84)⟩,⟨(R u88 Z1182 88),(R Z4875 u72 72),(R u88 Z1182 88),(R u88 Z1182 88)⟩,⟨Z1945,(R Z5839 u120 120),Z1945,Z1945⟩,⟨(R u113 Z2612 113),Z6815,(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨(R u65 Z446 65),Z3857,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1396,(R Z5199 u84 84),Z1396,Z1396⟩,⟨Z2171,(R Z6072 u104 104),Z2171,Z2171⟩,⟨(R u103 Z2830 103),(R Z7014 u104 104),(R u103 Z2830 103),(R u103 Z2830 103)⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),Z4347,(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u93 Z1530 93),(R (R (R (R Z5412 u60 60) u84 84) u120 120) u124 124),(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨(R u45 Z2298 45),Z6406,(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨Z3105,Z7364,Z3105,Z3105⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3464,Z7749,(R u65 Z62 65)⟩,⟨Z1005,(R (R Z4728 u60 60) u124 124),Z1005,Z1005⟩,⟨Z1824,(R (R Z5699 u60 60) u124 124),Z1824,Z1824⟩,⟨(R u113 Z2506 113),Z6690,(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨Z263,Z3707,Z263,Z263⟩,⟨(R u93 Z1292 93),(R Z5078 u84 84),(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨(R u103 Z2015 103),(R (R Z5866 u60 60) u124 124),(R u103 Z2015 103),(R u103 Z2015 103)⟩,⟨(R Z2654 u60 60),Z6846,(R Z2654 u60 60),(R Z2654 u60 60)⟩⟩,⟨⟨(R Z506 u76 76),(R Z4023 u72 72),(R Z506 u76 76),(R Z506 u76 76)⟩,⟨(R u12 Z1419 12),Z5302,(R u12 Z1419 12),(R u12 Z1419 12)⟩,⟨Z2196,Z6152,Z2196,Z2196⟩,⟨Z2893,Z7158,Z2893,Z2893⟩⟩,⟨⟨(R Z746 u16 16),(R (R Z4503 u60 60) u124 124),(R Z746 u16 16),(R Z746 u16 16)⟩,⟨(R u29 Z1568 29),(R (R Z5461 u60 60) u124 124),(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R u109 Z2321 109),Z6444,(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨(R Z3206 u128 128),(R Z7493 u104 104),(R Z3206 u128 128),(R Z3206 u128 128)⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3528,(R Z7797 u104 104),(R u1 Z99 1)⟩,⟨(R Z1116 u24 24),(R (R Z4786 u72 72) u84 84),(R Z1116 u24 24),(R Z1116 u24 24)⟩,⟨Z1846,Z5745,Z1846,Z1846⟩,⟨(R u49 Z2524 49),Z6746,(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨Z298,Z3756,Z298,Z298⟩,⟨Z1342,(R (R Z5112 u60 60) u124 124),Z1342,Z1342⟩,⟨Z2045,Z5978,Z2045,Z2045⟩,⟨Z2737,Z6867,Z2737,Z2737⟩⟩,⟨⟨Z551,Z4151,Z551,Z551⟩,⟨(R u29 Z1474 29),(R Z5342 u84 84),(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨Z2225,Z6220,Z2225,Z2225⟩,⟨Z2989,Z7252,Z2989,Z2989⟩⟩,⟨⟨(R u80 (R (R Z828 u72 72) u76 76) 80),Z4552,(R u80 (R (R Z828 u72 72) u76 76) 80),(R u80 (R (R Z828 u72 72) u76 76) 80)⟩,⟨(R u88 Z1643 88),(R Z5505 u120 120),(R u88 Z1643 88),(R u88 Z1643 88)⟩,⟨(R u45 Z2338 45),Z6544,(R u45 Z2338 45),(R u45 Z2338 45)⟩,⟨(R u64 Z3268 64),(R Z7541 u104 104),(R u64 Z3268 64),(R u64 Z3268 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3352,Z7688,(R u1 Z14 1)⟩,⟨(R Z930 u84 84),Z4671,(R Z930 u84 84),(R Z930 u84 84)⟩,⟨Z1750,(R (R Z5585 u60 60) u124 124),Z1750,Z1750⟩,⟨(R u109 Z2409 109),(R Z6610 u104 104),(R u109 Z2409 109),(R u109 Z2409 109)⟩⟩,⟨⟨(R u12 Z152 12),Z3615,(R u12 Z152 12),(R u12 Z152 12)⟩,⟨Z1167,(R (R (R Z4835 u60 60) u72 72) u124 124),Z1167,Z1167⟩,⟨(R u109 Z1906 109),Z5788,(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨(R u49 Z2577 49),Z6799,(R u49 Z2577 49),(R u49 Z2577 49)⟩⟩,⟨⟨Z360,Z3829,Z360,Z360⟩,⟨Z1370,(R Z5174 u120 120),Z1370,Z1370⟩,⟨Z2151,Z6018,Z2151,Z2151⟩,⟨(R Z2783 u120 120),Z6982,(R Z2783 u120 120),(R Z2783 u120 120)⟩⟩,⟨⟨(R u12 Z581 12),Z4251,(R u12 Z581 12),(R u12 Z581 12)⟩,⟨Z1500,(R (R (R Z5387 u60 60) u84 84) u124 124),Z1500,Z1500⟩,⟨(R u12 Z2260 12),Z6362,(R u12 Z2260 12),(R u12 Z2260 12)⟩,⟨Z3037,(R Z7345 u104 104),Z3037,Z3037⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3432,(R Z7733 u104 104),(R u65 Z34 65)⟩,⟨(R Z984 u84 84),(R (R (R Z4711 u60 60) u120 120) u124 124),(R Z984 u84 84),(R Z984 u84 84)⟩,⟨(R u103 Z1798 103),Z5646,(R u103 Z1798 103),(R u103 Z1798 103)⟩,⟨(R (R Z2482 u104 104) u128 128),Z6656,(R (R Z2482 u104 104) u128 128),(R (R Z2482 u104 104) u128 128)⟩⟩,⟨⟨(R u65 Z227 65),Z3654,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1200,(R (R (R Z4891 u60 60) u72 72) u124 124),Z1200,Z1200⟩,⟨Z1950,(R (R (R Z5847 u60 60) u120 120) u124 124),Z1950,Z1950⟩,⟨(R u113 Z2616 113),Z6832,(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨(R u12 Z463 12),Z3874,(R u12 Z463 12),(R u12 Z463 12)⟩,⟨Z1404,(R Z5207 u84 84),Z1404,Z1404⟩,⟨Z2176,Z6082,Z2176,Z2176⟩,⟨(R Z2835 u120 120),Z7029,(R Z2835 u120 120),(R Z2835 u120 120)⟩⟩,⟨⟨(R Z692 u16 16),Z4379,(R Z692 u16 16),(R Z692 u16 16)⟩,⟨(R u93 Z1534 93),(R (R (R Z5416 u60 60) u84 84) u124 124),(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R u45 Z2304 45),Z6416,(R u45 Z2304 45),(R u45 Z2304 45)⟩,⟨(R u45 (R u29 Z3125 29) 45),(R Z7372 u104 104),(R u45 (R u29 Z3125 29) 45),(R u45 (R u29 Z3125 29) 45)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3489,Z7757,(R u65 Z66 65)⟩,⟨(R Z1015 u24 24),(R Z4755 u72 72),(R Z1015 u24 24),(R Z1015 u24 24)⟩,⟨Z1828,(R (R Z5705 u60 60) u124 124),Z1828,Z1828⟩,⟨(R u113 Z2510 113),Z6704,(R u113 Z2510 113),(R u113 Z2510 113)⟩⟩,⟨⟨Z269,Z3715,Z269,Z269⟩,⟨Z1307,(R Z5083 u84 84),Z1307,Z1307⟩,⟨(R u103 Z2021 103),(R (R (R Z5870 u60 60) u120 120) u124 124),(R u103 Z2021 103),(R u103 Z2021 103)⟩,⟨(R (R Z2678 u84 84) u124 124),Z6851,(R (R Z2678 u84 84) u124 124),(R (R Z2678 u84 84) u124 124)⟩⟩,⟨⟨Z510,(R (R (R Z4037 u60 60) u72 72) u124 124),Z510,Z510⟩,⟨(R u12 Z1430 12),(R (R (R Z5307 u60 60) u120 120) u124 124),(R u12 Z1430 12),(R u12 Z1430 12)⟩,⟨Z2209,Z6180,Z2209,Z2209⟩,⟨(R u113 Z2928 113),(R Z7180 u104 104),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R u80 Z756 80),Z4531,(R u80 Z756 80),(R u80 Z756 80)⟩,⟨(R u93 Z1582 93),Z5476,(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u109 Z2325 109),Z6506,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3211,Z7498,Z3211,Z3211⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3534,(R Z7803 u104 104),(R u1 Z103 1)⟩,⟨(R Z1121 u24 24),(R (R Z4790 u72 72) u84 84),(R Z1121 u24 24),(R Z1121 u24 24)⟩,⟨Z1853,(R (R Z5750 u60 60) u124 124),Z1853,Z1853⟩,⟨(R u49 Z2528 49),(R Z6756 u104 104),(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨Z306,Z3761,Z306,Z306⟩,⟨Z1346,Z5129,Z1346,Z1346⟩,⟨Z2049,Z5990,Z2049,Z2049⟩,⟨Z2748,Z6872,Z2748,Z2748⟩⟩,⟨⟨Z557,Z4171,Z557,Z557⟩,⟨(R u93 Z1484 93),(R Z5353 u84 84),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨Z2233,Z6254,Z2233,Z2233⟩,⟨(R Z2993 u124 124),(R Z7265 u104 104),(R Z2993 u124 124),(R Z2993 u124 124)⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),Z4567,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5516,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u109 Z2358 109),Z6554,(R u109 Z2358 109),(R u109 Z2358 109)⟩,⟨(R u64 Z3278 64),Z7546,(R u64 Z3278 64),(R u64 Z3278 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3373,(R Z7697 u104 104),(R u65 Z21 65)⟩,⟨Z934,Z4691,Z934,Z934⟩,⟨Z1757,(R (R Z5614 u60 60) u124 124),Z1757,Z1757⟩,⟨(R u109 (R u103 Z2419 103) 109),(R Z6624 u104 104),(R u109 (R u103 Z2419 103) 109),(R u109 (R u103 Z2419 103) 109)⟩⟩,⟨⟨Z160,Z3635,Z160,Z160⟩,⟨(R Z1172 u24 24),(R (R (R Z4856 u60 60) u72 72) u124 124),(R Z1172 u24 24),(R Z1172 u24 24)⟩,⟨Z1925,(R Z5803 u120 120),Z1925,Z1925⟩,⟨(R u49 Z2588 49),Z6803,(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨(R (R Z377 u16 16) u24 24),Z3845,(R (R Z377 u16 16) u24 24),(R (R Z377 u16 16) u24 24)⟩,⟨Z1388,(R (R Z5184 u60 60) u124 124),Z1388,Z1388⟩,⟨Z2158,Z6030,Z2158,Z2158⟩,⟨Z2787,Z6988,Z2787,Z2787⟩⟩,⟨⟨(R (R u12 Z588 12) u16 16),(R Z4276 u84 84),(R (R u12 Z588 12) u16 16),(R (R u12 Z588 12) u16 16)⟩,⟨(R u29 Z1505 29),(R (R (R Z5400 u60 60) u84 84) u124 124),(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨Z2273,(R Z6372 u104 104),Z2273,Z2273⟩,⟨Z3043,Z7353,Z3043,Z3043⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3452,Z7738,(R u1 Z38 1)⟩,⟨Z991,(R Z4718 u120 120),Z991,Z991⟩,⟨(R u103 Z1810 103),(R (R Z5660 u60 60) u124 124),(R u103 Z1810 103),(R u103 Z1810 103)⟩,⟨(R u49 Z2494 49),Z6674,(R u49 Z2494 49),(R u49 Z2494 49)⟩⟩,⟨⟨Z247,Z3671,Z247,Z247⟩,⟨(R (R u88 (R (R Z1250 u72 72) u84 84) 88) u120 120),(R (R Z4900 u72 72) u120 120),(R (R u88 (R (R Z1250 u72 72) u84 84) 88) u120 120),(R (R u88 (R (R Z1250 u72 72) u84 84) 88) u120 120)⟩,⟨Z1968,(R (R Z5854 u60 60) u124 124),Z1968,Z1968⟩,⟨Z2640,Z6836,Z2640,Z2640⟩⟩,⟨⟨(R u12 Z475 12),Z3881,(R u12 Z475 12),(R u12 Z475 12)⟩,⟨Z1409,(R Z5254 u120 120),Z1409,Z1409⟩,⟨Z2181,Z6094,Z2181,Z2181⟩,⟨(R u64 Z2845 64),Z7066,(R u64 Z2845 64),(R u64 Z2845 64)⟩⟩,⟨⟨(R u80 Z708 80),(R (R Z4411 u60 60) u124 124),(R u80 Z708 80),(R u80 Z708 80)⟩,⟨(R u29 Z1554 29),Z5438,(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u109 Z2313 109),Z6426,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨(R u109 (R u93 Z3151 93) 109),Z7383,(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3500,(R Z7771 u104 104),(R u65 Z70 65)⟩,⟨(R u29 Z1051 29),(R (R Z4764 u72 72) u120 120),(R u29 Z1051 29),(R u29 Z1051 29)⟩,⟨Z1832,(R (R Z5722 u60 60) u124 124),Z1832,Z1832⟩,⟨(R u113 Z2514 113),Z6726,(R u113 Z2514 113),(R u113 Z2514 113)⟩⟩,⟨⟨Z290,Z3721,Z290,Z290⟩,⟨Z1327,Z5088,Z1327,Z1327⟩,⟨(R (R u103 Z2026 103) u104 104),Z5935,(R (R u103 Z2026 103) u104 104),(R (R u103 Z2026 103) u104 104)⟩,⟨(R u113 Z2708 113),(R Z6857 u104 104),(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨(R u12 Z517 12),(R Z4043 u72 72),(R u12 Z517 12),(R u12 Z517 12)⟩,⟨(R (R (R Z1463 u76 76) u84 84) u124 124),(R Z5317 u84 84),(R (R (R Z1463 u76 76) u84 84) u124 124),(R (R (R Z1463 u76 76) u84 84) u124 124)⟩,⟨Z2215,Z6196,Z2215,Z2215⟩,⟨Z2942,(R Z7207 u104 104),Z2942,Z2942⟩⟩,⟨⟨(R u80 Z806 80),(R Z4540 u120 120),(R u80 Z806 80),(R u80 Z806 80)⟩,⟨(R u93 Z1592 93),(R (R Z5491 u60 60) u124 124),(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R u45 Z2330 45),Z6514,(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨Z3237,Z7515,Z3237,Z3237⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3540,(R Z7809 u104 104),(R u65 Z117 65)⟩,⟨(R u88 Z1132 88),(R (R Z4797 u72 72) u84 84),(R u88 Z1132 88),(R u88 Z1132 88)⟩,⟨Z1860,(R (R Z5758 u60 60) u124 124),Z1860,Z1860⟩,⟨(R u113 Z2549 113),Z6765,(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨(R Z325 u39 39),Z3773,(R Z325 u39 39),(R Z325 u39 39)⟩,⟨Z1350,(R Z5144 u120 120),Z1350,Z1350⟩,⟨(R Z2055 u39 39),Z5996,(R Z2055 u39 39),(R Z2055 u39 39)⟩,⟨Z2755,Z6890,Z2755,Z2755⟩⟩,⟨⟨(R Z561 u76 76),Z4183,(R Z561 u76 76),(R Z561 u76 76)⟩,⟨(R u93 Z1488 93),(R (R (R Z5360 u60 60) u84 84) u124 124),(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨Z2238,Z6266,Z2238,Z2238⟩,⟨(R Z2998 u124 124),Z7275,(R Z2998 u124 124),(R Z2998 u124 124)⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z4583,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R (R Z5548 u60 60) u124 124),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u109 Z2362 109),(R Z6572 u104 104),(R u109 Z2362 109),(R u109 Z2362 109)⟩,⟨Z3318,(R Z7580 u104 104),Z3318,Z3318⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3392,(R Z7705 u104 104),(R u65 Z25 65)⟩,⟨Z957,(R Z4696 u120 120),Z957,Z957⟩,⟨Z1762,(R Z5634 u120 120),Z1762,Z1762⟩,⟨(R u109 (R u103 Z2423 103) 109),Z6633,(R u109 (R u103 Z2423 103) 109),(R u109 (R u103 Z2423 103) 109)⟩⟩,⟨⟨(R (R Z189 u72 72) u76 76),Z3642,(R (R Z189 u72 72) u76 76),(R (R Z189 u72 72) u76 76)⟩,⟨(R u88 Z1178 88),(R (R (R Z4865 u60 60) u72 72) u124 124),(R u88 Z1178 88),(R u88 Z1178 88)⟩,⟨Z1937,(R Z5813 u120 120),Z1937,Z1937⟩,⟨(R u113 Z2602 113),Z6811,(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨Z429,Z3852,Z429,Z429⟩,⟨Z1392,(R Z5188 u120 120),Z1392,Z1392⟩,⟨Z2162,Z6062,Z2162,Z2162⟩,⟨(R Z2813 u39 39),(R Z7009 u104 104),(R Z2813 u39 39),(R Z2813 u39 39)⟩⟩,⟨⟨(R u45 (R u29 Z628 29) 45),(R (R Z4298 u84 84) u120 120),(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨(R u29 Z1510 29),(R (R Z5408 u84 84) u120 120),(R u29 Z1510 29),(R u29 Z1510 29)⟩,⟨(R (R Z2292 u76 76) u124 124),Z6386,(R (R Z2292 u76 76) u124 124),(R (R Z2292 u76 76) u124 124)⟩,⟨(R Z3047 u124 124),Z7357,(R Z3047 u124 124),(R Z3047 u124 124)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3458,(R Z7743 u104 104),(R u1 Z42 1)⟩,⟨Z998,(R (R Z4723 u60 60) u124 124),Z998,Z998⟩,⟨Z1820,(R (R Z5690 u60 60) u124 124),Z1820,Z1820⟩,⟨(R u49 Z2500 49),Z6681,(R u49 Z2500 49),(R u49 Z2500 49)⟩⟩,⟨⟨Z257,Z3679,Z257,Z257⟩,⟨(R u29 Z1255 29),(R Z5057 u84 84),(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨(R Z1973 u104 104),(R (R Z5861 u60 60) u124 124),(R Z1973 u104 104),(R Z1973 u104 104)⟩,⟨(R Z2650 u60 60),Z6841,(R Z2650 u60 60),(R Z2650 u60 60)⟩⟩,⟨⟨Z492,(R Z3991 u72 72),Z492,Z492⟩,⟨Z1413,(R (R Z5282 u60 60) u124 124),Z1413,Z1413⟩,⟨Z2185,(R Z6140 u104 104),Z2185,Z2185⟩,⟨Z2852,Z7132,Z2852,Z2852⟩⟩,⟨⟨Z715,Z4471,Z715,Z715⟩,⟨(R u29 Z1564 29),Z5449,(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u109 Z2317 109),Z6434,(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨Z3183,Z7393,Z3183,Z3183⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3506,Z7780,(R u1 Z89 1)⟩,⟨(R u93 Z1082 93),(R (R Z4768 u72 72) u84 84),(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1836,(R (R Z5740 u60 60) u124 124),Z1836,Z1836⟩,⟨(R u113 Z2518 113),Z6737,(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨(R Z294 u72 72),Z3735,(R Z294 u72 72),(R Z294 u72 72)⟩,⟨Z1333,(R Z5098 u120 120),Z1333,Z1333⟩,⟨Z2041,Z5962,Z2041,Z2041⟩,⟨(R u113 Z2720 113),(R Z6861 u104 104),(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨Z528,Z4135,Z528,Z528⟩,⟨(R u29 Z1469 29),(R (R (R Z5324 u60 60) u84 84) u124 124),(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨Z2220,Z6212,Z2220,Z2220⟩,⟨(R Z2968 u60 60),(R Z7240 u104 104),(R Z2968 u60 60),(R Z2968 u60 60)⟩⟩,⟨⟨(R u80 (R (R Z824 u72 72) u76 76) 80),Z4547,(R u80 (R (R Z824 u72 72) u76 76) 80),(R u80 (R (R Z824 u72 72) u76 76) 80)⟩,⟨Z1606,Z5501,Z1606,Z1606⟩,⟨(R u45 Z2334 45),Z6536,(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨(R Z3261 u128 128),(R Z7523 u104 104),(R Z3261 u128 128),(R Z3261 u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3568,Z7833,(R u65 Z127 65)⟩,⟨(R u88 Z1136 88),(R Z4804 u72 72),(R u88 Z1136 88),(R u88 Z1136 88)⟩,⟨(R Z1867 u104 104),Z5773,(R Z1867 u104 104),(R Z1867 u104 104)⟩,⟨(R u113 Z2553 113),(R Z6771 u104 104),(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨(R u103 Z342 103),Z3797,(R u103 Z342 103),(R u103 Z342 103)⟩,⟨Z1356,(R (R Z5154 u60 60) u124 124),Z1356,Z1356⟩,⟨(R u109 Z2115 109),Z6002,(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨Z2769,(R Z6909 u104 104),Z2769,Z2769⟩⟩,⟨⟨(R u12 Z567 12),Z4211,(R u12 Z567 12),(R u12 Z567 12)⟩,⟨(R u93 Z1492 93),(R Z5375 u84 84),(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨Z2242,Z6276,Z2242,Z2242⟩,⟨Z3015,(R Z7312 u104 104),Z3015,Z3015⟩⟩,⟨⟨Z900,(R Z4607 u120 120),Z900,Z900⟩,⟨Z1712,(R Z5573 u120 120),Z1712,Z1712⟩,⟨Z2381,Z6582,Z2381,Z2381⟩,⟨Z3325,Z7585,Z3325,Z3325⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3335,Z7612,(R u1 Z7 1)⟩,⟨Z926,Z4651,Z926,Z926⟩,⟨Z1736,Z5580,Z1736,Z1736⟩,⟨(R u45 Z2394 45),(R Z6604 u104 104),(R u45 Z2394 45),(R u45 Z2394 45)⟩⟩,⟨⟨Z141,Z3595,Z141,Z141⟩,⟨Z1148,(R (R Z4822 u72 72) u120 120),Z1148,Z1148⟩,⟨(R Z1894 u39 39),(R (R (R Z5783 u60 60) u120 120) u124 124),(R Z1894 u39 39),(R Z1894 u39 39)⟩,⟨(R u113 Z2558 113),Z6795,(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨(R Z347 u72 72),Z3818,(R Z347 u72 72),(R Z347 u72 72)⟩,⟨Z1362,Z5163,Z1362,Z1362⟩,⟨Z2133,Z6012,Z2133,Z2133⟩,⟨Z2780,(R Z6951 u104 104),Z2780,Z2780⟩⟩,⟨⟨(R u12 Z575 12),(R (R Z4242 u60 60) u124 124),(R u12 Z575 12),(R u12 Z575 12)⟩,⟨(R u93 Z1497 93),(R Z5381 u84 84),(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u12 Z2251 12),Z6350,(R u12 Z2251 12),(R u12 Z2251 12)⟩,⟨(R Z3023 u60 60),Z7325,(R Z3023 u60 60),(R Z3023 u60 60)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3399,Z7716,(R u65 Z30 65)⟩,⟨Z980,Z4707,Z980,Z980⟩,⟨(R Z1791 u39 39),(R Z5643 u120 120),(R Z1791 u39 39),(R Z1791 u39 39)⟩,⟨(R Z2457 u16 16),Z6644,(R Z2457 u16 16),(R Z2457 u16 16)⟩⟩,⟨⟨(R u1 Z195 1),Z3651,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R u88 Z1184 88),(R (R Z4885 u72 72) u120 120),(R u88 Z1184 88),(R u88 Z1184 88)⟩,⟨Z1946,(R (R Z5840 u60 60) u124 124),Z1946,Z1946⟩,⟨(R u113 Z2613 113),Z6829,(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨(R u65 Z447 65),Z3861,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1400,(R Z5203 u84 84),Z1400,Z1400⟩,⟨Z2172,Z6073,Z2172,Z2172⟩,⟨Z2831,Z7016,Z2831,Z2831⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),(R Z4354 u120 120),(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u93 Z1531 93),(R (R Z5413 u84 84) u120 120),(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u45 Z2299 45),Z6408,(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨(R u45 (R u29 Z3115 29) 45),Z7368,(R u45 (R u29 Z3115 29) 45),(R u45 (R u29 Z3115 29) 45)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3465,Z7750,(R u65 Z63 65)⟩,⟨Z1009,Z4731,Z1009,Z1009⟩,⟨Z1825,Z5700,Z1825,Z1825⟩,⟨(R u113 Z2507 113),Z6694,(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨Z265,Z3708,Z265,Z265⟩,⟨(R u93 Z1293 93),(R Z5079 u84 84),(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨(R u103 Z2016 103),(R (R Z5867 u60 60) u124 124),(R u103 Z2016 103),(R u103 Z2016 103)⟩,⟨(R (R Z2675 u120 120) u124 124),(R Z6848 u104 104),(R (R Z2675 u120 120) u124 124),(R (R Z2675 u120 120) u124 124)⟩⟩,⟨⟨(R Z507 u76 76),(R Z4027 u72 72),(R Z507 u76 76),(R Z507 u76 76)⟩,⟨(R u12 Z1421 12),(R Z5303 u120 120),(R u12 Z1421 12),(R u12 Z1421 12)⟩,⟨Z2197,Z6170,Z2197,Z2197⟩,⟨(R u49 Z2895 49),Z7165,(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨(R Z747 u16 16),Z4515,(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R u29 Z1569 29),Z5463,(R u29 Z1569 29),(R u29 Z1569 29)⟩,⟨(R u109 Z2322 109),Z6496,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨(R Z3207 u128 128),Z7494,(R Z3207 u128 128),(R Z3207 u128 128)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3530,(R Z7798 u104 104),(R u1 Z100 1)⟩,⟨(R Z1117 u24 24),(R (R Z4787 u72 72) u84 84),(R Z1117 u24 24),(R Z1117 u24 24)⟩,⟨Z1847,Z5746,Z1847,Z1847⟩,⟨(R u49 Z2525 49),Z6748,(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨(R Z299 u72 72),Z3758,(R Z299 u72 72),(R Z299 u72 72)⟩,⟨Z1343,Z5118,Z1343,Z1343⟩,⟨Z2046,Z5980,Z2046,Z2046⟩,⟨Z2742,Z6869,Z2742,Z2742⟩⟩,⟨⟨Z554,Z4155,Z554,Z554⟩,⟨(R u29 Z1476 29),(R Z5345 u84 84),(R u29 Z1476 29),(R u29 Z1476 29)⟩,⟨Z2229,Z6222,Z2229,Z2229⟩,⟨Z2990,(R Z7257 u104 104),Z2990,Z2990⟩⟩,⟨⟨(R u80 (R (R Z829 u72 72) u76 76) 80),Z4554,(R u80 (R (R Z829 u72 72) u76 76) 80),(R u80 (R (R Z829 u72 72) u76 76) 80)⟩,⟨(R u80 Z1644 80),(R (R Z5506 u60 60) u124 124),(R u80 Z1644 80),(R u80 Z1644 80)⟩,⟨(R u45 Z2339 45),Z6548,(R u45 Z2339 45),(R u45 Z2339 45)⟩,⟨(R u64 Z3272 64),(R Z7542 u104 104),(R u64 Z3272 64),(R u64 Z3272 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3353,(R Z7689 u104 104),(R u1 Z18 1)⟩,⟨(R Z931 u84 84),(R Z4679 u120 120),(R Z931 u84 84),(R Z931 u84 84)⟩,⟨Z1751,Z5593,Z1751,Z1751⟩,⟨(R u109 (R u103 Z2410 103) 109),(R Z6612 u104 104),(R u109 (R u103 Z2410 103) 109),(R u109 (R u103 Z2410 103) 109)⟩⟩,⟨⟨(R u12 Z155 12),Z3620,(R u12 Z155 12),(R u12 Z155 12)⟩,⟨(R Z1169 u24 24),(R Z4840 u72 72),(R Z1169 u24 24),(R Z1169 u24 24)⟩,⟨(R u109 (R u103 Z1911 103) 109),(R (R Z5799 u60 60) u124 124),(R u109 (R u103 Z1911 103) 109),(R u109 (R u103 Z1911 103) 109)⟩,⟨(R u49 Z2578 49),Z6800,(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨Z366,Z3830,Z366,Z366⟩,⟨Z1380,(R (R Z5175 u60 60) u124 124),Z1380,Z1380⟩,⟨Z2152,Z6020,Z2152,Z2152⟩,⟨(R Z2784 u120 120),(R Z6984 u104 104),(R Z2784 u120 120),(R Z2784 u120 120)⟩⟩,⟨⟨(R u12 Z585 12),Z4252,(R u12 Z585 12),(R u12 Z585 12)⟩,⟨(R u29 Z1501 29),(R Z5388 u84 84),(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R Z2263 u60 60),Z6366,(R Z2263 u60 60),(R Z2263 u60 60)⟩,⟨Z3038,Z7346,Z3038,Z3038⟩⟩⟩,⟨⟨⟨Z35,Z3433,Z7734,Z35⟩,⟨(R Z985 u84 84),(R (R (R Z4712 u60 60) u120 120) u124 124),(R Z985 u84 84),(R Z985 u84 84)⟩,⟨Z1799,(R (R (R Z5647 u60 60) u120 120) u124 124),Z1799,Z1799⟩,⟨(R u49 Z2490 49),Z6660,(R u49 Z2490 49),(R u49 Z2490 49)⟩⟩,⟨⟨(R u65 Z232 65),Z3656,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R u88 Z1229 88),(R (R (R Z4895 u60 60) u72 72) u124 124),(R u88 Z1229 88),(R u88 Z1229 88)⟩,⟨Z1956,(R (R Z5850 u60 60) u124 124),Z1956,Z1956⟩,⟨(R u113 Z2617 113),Z6833,(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨Z465,Z3875,Z465,Z465⟩,⟨Z1406,(R (R Z5219 u60 60) u124 124),Z1406,Z1406⟩,⟨Z2177,Z6084,Z2177,Z2177⟩,⟨Z2841,Z7047,Z2841,Z2841⟩⟩,⟨⟨(R Z693 u16 16),Z4399,(R Z693 u16 16),(R Z693 u16 16)⟩,⟨(R u93 Z1535 93),(R Z5417 u84 84),(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u45 Z2306 45),(R Z6420 u104 104),(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨(R u109 (R u93 Z3141 93) 109),(R Z7375 u104 104),(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3495,Z7761,(R u65 Z67 65)⟩,⟨Z1042,(R Z4756 u72 72),Z1042,Z1042⟩,⟨Z1829,(R (R Z5706 u60 60) u124 124),Z1829,Z1829⟩,⟨(R u113 Z2511 113),Z6720,(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨Z272,Z3716,Z272,Z272⟩,⟨Z1321,(R (R Z5084 u84 84) u120 120),Z1321,Z1321⟩,⟨(R u103 Z2022 103),(R Z5871 u120 120),(R u103 Z2022 103),(R u103 Z2022 103)⟩,⟨(R (R (R Z2679 u84 84) u120 120) u124 124),Z6853,(R (R (R Z2679 u84 84) u120 120) u124 124),(R (R (R Z2679 u84 84) u120 120) u124 124)⟩⟩,⟨⟨(R Z511 u76 76),(R (R (R Z4038 u60 60) u72 72) u124 124),(R Z511 u76 76),(R Z511 u76 76)⟩,⟨Z1440,(R (R Z5310 u60 60) u124 124),Z1440,Z1440⟩,⟨Z2210,Z6182,Z2210,Z2210⟩,⟨(R u113 Z2933 113),Z7181,(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨(R u80 Z757 80),Z4535,(R u80 Z757 80),(R u80 Z757 80)⟩,⟨(R u93 Z1583 93),(R (R Z5478 u60 60) u124 124),(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨(R u109 Z2326 109),Z6508,(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨(R u64 Z3216 64),Z7512,(R u64 Z3216 64),(R u64 Z3216 64)⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3536,(R Z7805 u104 104),(R u1 Z104 1)⟩,⟨(R u88 Z1122 88),(R (R Z4792 u72 72) u84 84),(R u88 Z1122 88),(R u88 Z1122 88)⟩,⟨Z1854,(R (R Z5751 u60 60) u124 124),Z1854,Z1854⟩,⟨(R u49 Z2530 49),Z6757,(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨Z308,Z3763,Z308,Z308⟩,⟨Z1347,Z5133,Z1347,Z1347⟩,⟨Z2050,Z5992,Z2050,Z2050⟩,⟨Z2749,Z6874,Z2749,Z2749⟩⟩,⟨⟨Z558,(R Z4174 u120 120),Z558,Z558⟩,⟨(R u93 Z1485 93),(R Z5354 u84 84),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨Z2235,Z6256,Z2235,Z2235⟩,⟨(R Z2994 u124 124),(R Z7266 u104 104),(R Z2994 u124 124),(R Z2994 u124 124)⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R Z4575 u120 120),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R (R Z5518 u60 60) u124 124),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u109 Z2359 109),Z6556,(R u109 Z2359 109),(R u109 Z2359 109)⟩,⟨(R u64 Z3279 64),Z7552,(R u64 Z3279 64),(R u64 Z3279 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3375,Z7698,(R u65 Z22 65)⟩,⟨Z936,Z4692,Z936,Z936⟩,⟨Z1759,Z5618,Z1759,Z1759⟩,⟨(R u109 Z2420 109),Z6629,(R u109 Z2420 109),(R u109 Z2420 109)⟩⟩,⟨⟨(R u12 Z161 12),Z3637,(R u12 Z161 12),(R u12 Z161 12)⟩,⟨(R Z1173 u24 24),(R Z4859 u72 72),(R Z1173 u24 24),(R Z1173 u24 24)⟩,⟨Z1930,(R (R Z5804 u60 60) u124 124),Z1930,Z1930⟩,⟨(R u49 Z2589 49),Z6807,(R u49 Z2589 49),(R u49 Z2589 49)⟩⟩,⟨⟨(R (R Z378 u16 16) u24 24),Z3847,(R (R Z378 u16 16) u24 24),(R (R Z378 u16 16) u24 24)⟩,⟨Z1389,Z5185,Z1389,Z1389⟩,⟨Z2159,Z6036,Z2159,Z2159⟩,⟨Z2791,(R Z6993 u104 104),Z2791,Z2791⟩⟩,⟨⟨(R (R u12 Z590 12) u16 16),(R Z4277 u84 84),(R (R u12 Z590 12) u16 16),(R (R u12 Z590 12) u16 16)⟩,⟨(R u29 Z1506 29),(R Z5401 u84 84),(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨Z2279,Z6374,Z2279,Z2279⟩,⟨Z3044,(R Z7354 u104 104),Z3044,Z3044⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3454,Z7739,(R u1 Z39 1)⟩,⟨Z992,(R Z4719 u120 120),Z992,Z992⟩,⟨Z1815,(R (R Z5669 u60 60) u124 124),Z1815,Z1815⟩,⟨(R u49 Z2496 49),Z6676,(R u49 Z2496 49),(R u49 Z2496 49)⟩⟩,⟨⟨Z250,Z3672,Z250,Z250⟩,⟨(R (R u88 (R Z1251 u72 72) 88) u120 120),(R (R (R Z4901 u60 60) u72 72) u124 124),(R (R u88 (R Z1251 u72 72) 88) u120 120),(R (R u88 (R Z1251 u72 72) 88) u120 120)⟩,⟨Z1969,(R (R (R Z5857 u60 60) u120 120) u124 124),Z1969,Z1969⟩,⟨Z2644,Z6837,Z2644,Z2644⟩⟩,⟨⟨Z477,Z3885,Z477,Z477⟩,⟨Z1410,(R (R Z5255 u60 60) u124 124),Z1410,Z1410⟩,⟨Z2182,Z6126,Z2182,Z2182⟩,⟨Z2846,(R Z7087 u104 104),Z2846,Z2846⟩⟩,⟨⟨(R u80 Z709 80),Z4415,(R u80 Z709 80),(R u80 Z709 80)⟩,⟨(R u29 Z1555 29),(R Z5439 u120 120),(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u109 Z2314 109),Z6428,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨(R u64 Z3169 64),Z7384,(R u64 Z3169 64),(R u64 Z3169 64)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3501,(R Z7773 u104 104),(R u65 Z71 65)⟩,⟨(R u93 Z1070 93),(R (R (R Z4765 u60 60) u72 72) u124 124),(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1833,Z5732,Z1833,Z1833⟩,⟨(R u113 Z2515 113),Z6729,(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨Z291,Z3724,Z291,Z291⟩,⟨Z1328,Z5090,Z1328,Z1328⟩,⟨(R (R u103 Z2027 103) u104 104),Z5954,(R (R u103 Z2027 103) u104 104),(R (R u103 Z2027 103) u104 104)⟩,⟨(R u113 Z2713 113),(R Z6858 u104 104),(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨(R u12 Z518 12),(R Z4047 u72 72),(R u12 Z518 12),(R u12 Z518 12)⟩,⟨(R (R (R Z1464 u76 76) u84 84) u124 124),(R Z5318 u84 84),(R (R (R Z1464 u76 76) u84 84) u124 124),(R (R (R Z1464 u76 76) u84 84) u124 124)⟩,⟨Z2217,(R Z6204 u104 104),Z2217,Z2217⟩,⟨Z2946,Z7216,Z2946,Z2946⟩⟩,⟨⟨(R u80 Z807 80),(R (R Z4542 u60 60) u124 124),(R u80 Z807 80),(R u80 Z807 80)⟩,⟨(R u93 Z1593 93),(R (R Z5496 u60 60) u124 124),(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u45 Z2331 45),Z6516,(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨(R Z3258 u128 128),Z7516,(R Z3258 u128 128),(R Z3258 u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3542,(R Z7810 u104 104),(R u65 Z118 65)⟩,⟨(R u88 Z1133 88),(R (R Z4798 u72 72) u84 84),(R u88 Z1133 88),(R u88 Z1133 88)⟩,⟨Z1864,(R Z5770 u120 120),Z1864,Z1864⟩,⟨(R u113 Z2550 113),Z6768,(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨(R Z326 u39 39),Z3793,(R Z326 u39 39),(R Z326 u39 39)⟩,⟨Z1353,(R (R Z5145 u60 60) u124 124),Z1353,Z1353⟩,⟨Z2083,(R Z5998 u104 104),Z2083,Z2083⟩,⟨Z2756,Z6899,Z2756,Z2756⟩⟩,⟨⟨(R Z562 u76 76),Z4187,(R Z562 u76 76),(R Z562 u76 76)⟩,⟨(R u93 Z1489 93),(R Z5362 u84 84),(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨Z2239,Z6270,Z2239,Z2239⟩,⟨Z2999,Z7278,Z2999,Z2999⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z4587,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z5555 u120 120),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u109 Z2363 109),Z6573,(R u109 Z2363 109),(R u109 Z2363 109)⟩,⟨Z3319,Z7581,Z3319,Z3319⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3393,(R Z7706 u104 104),(R u65 Z26 65)⟩,⟨Z959,(R (R Z4697 u60 60) u124 124),Z959,Z959⟩,⟨Z1763,(R (R Z5635 u60 60) u124 124),Z1763,Z1763⟩,⟨(R u109 Z2424 109),Z6634,(R u109 Z2424 109),(R u109 Z2424 109)⟩⟩,⟨⟨(R (R Z190 u72 72) u84 84),Z3644,(R (R Z190 u72 72) u84 84),(R (R Z190 u72 72) u84 84)⟩,⟨(R u88 Z1179 88),(R (R Z4872 u72 72) u120 120),(R u88 Z1179 88),(R u88 Z1179 88)⟩,⟨Z1940,(R (R Z5814 u60 60) u124 124),Z1940,Z1940⟩,⟨(R u113 Z2603 113),Z6812,(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨(R u65 Z434 65),Z3854,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1393,(R (R Z5190 u60 60) u124 124),Z1393,Z1393⟩,⟨Z2164,Z6064,Z2164,Z2164⟩,⟨(R u103 Z2827 103),(R Z7010 u104 104),(R u103 Z2827 103),(R u103 Z2827 103)⟩⟩,⟨⟨(R u45 (R u29 Z634 29) 45),(R (R (R Z4302 u60 60) u84 84) u124 124),(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨(R u93 Z1527 93),(R (R (R Z5409 u60 60) u84 84) u124 124),(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R (R Z2293 u76 76) u124 124),Z6392,(R (R Z2293 u76 76) u124 124),(R (R Z2293 u76 76) u124 124)⟩,⟨(R Z3048 u124 124),Z7360,(R Z3048 u124 124),(R Z3048 u124 124)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3460,(R Z7745 u104 104),(R u1 Z43 1)⟩,⟨Z999,(R (R Z4724 u60 60) u124 124),Z999,Z999⟩,⟨Z1821,(R Z5694 u120 120),Z1821,Z1821⟩,⟨(R u49 Z2502 49),Z6682,(R u49 Z2502 49),(R u49 Z2502 49)⟩⟩,⟨⟨Z259,Z3689,Z259,Z259⟩,⟨(R u93 Z1281 93),(R (R Z5070 u60 60) u124 124),(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨(R Z1974 u104 104),(R (R (R Z5863 u60 60) u120 120) u124 124),(R Z1974 u104 104),(R Z1974 u104 104)⟩,⟨Z2651,Z6842,Z2651,Z2651⟩⟩,⟨⟨Z502,(R Z4007 u72 72),Z502,Z502⟩,⟨Z1414,(R (R Z5295 u60 60) u124 124),Z1414,Z1414⟩,⟨Z2187,Z6146,Z2187,Z2187⟩,⟨(R u64 Z2854 64),(R Z7145 u104 104),(R u64 Z2854 64),(R u64 Z2854 64)⟩⟩,⟨⟨Z722,Z4491,Z722,Z722⟩,⟨(R u29 Z1565 29),Z5457,(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u109 Z2318 109),Z6436,(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨Z3201,Z7395,Z3201,Z3201⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3510,Z7782,(R u1 Z90 1)⟩,⟨(R u93 Z1083 93),(R Z4772 u72 72),(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z1837,Z5742,Z1837,Z1837⟩,⟨(R u113 Z2521 113),(R Z6740 u104 104),(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨(R Z295 u72 72),Z3737,(R Z295 u72 72),(R Z295 u72 72)⟩,⟨Z1335,(R (R Z5099 u60 60) u124 124),Z1335,Z1335⟩,⟨Z2042,Z5964,Z2042,Z2042⟩,⟨Z2731,Z6863,Z2731,Z2731⟩⟩,⟨⟨Z531,Z4139,Z531,Z531⟩,⟨(R u29 Z1470 29),(R Z5326 u84 84),(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨Z2222,Z6214,Z2222,Z2222⟩,⟨(R Z2970 u60 60),Z7241,(R Z2970 u60 60),(R Z2970 u60 60)⟩⟩,⟨⟨(R u80 (R (R Z825 u72 72) u76 76) 80),Z4548,(R u80 (R (R Z825 u72 72) u76 76) 80),(R u80 (R (R Z825 u72 72) u76 76) 80)⟩,⟨(R (R Z1627 u16 16) u24 24),Z5502,(R (R Z1627 u16 16) u24 24),(R (R Z1627 u16 16) u24 24)⟩,⟨(R u45 Z2335 45),(R Z6538 u104 104),(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨Z3263,(R Z7531 u104 104),Z3263,Z3263⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3572,Z7834,(R u65 Z128 65)⟩,⟨(R u88 Z1137 88),(R (R Z4809 u72 72) u120 120),(R u88 Z1137 88),(R u88 Z1137 88)⟩,⟨Z1868,(R (R Z5776 u60 60) u124 124),Z1868,Z1868⟩,⟨(R u113 Z2554 113),Z6772,(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨Z343,Z3799,Z343,Z343⟩,⟨Z1357,Z5158,Z1357,Z1357⟩,⟨(R u109 Z2116 109),Z6004,(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨Z2770,(R Z6924 u104 104),Z2770,Z2770⟩⟩,⟨⟨(R u12 Z568 12),Z4215,(R u12 Z568 12),(R u12 Z568 12)⟩,⟨(R u93 Z1493 93),(R Z5377 u84 84),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨Z2243,Z6278,Z2243,Z2243⟩,⟨Z3018,Z7313,Z3018,Z3018⟩⟩,⟨⟨Z901,(R Z4608 u120 120),Z901,Z901⟩,⟨Z1723,(R (R Z5574 u60 60) u124 124),Z1723,Z1723⟩,⟨Z2382,Z6584,Z2382,Z2382⟩,⟨Z3326,Z7586,Z3326,Z3326⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p32976 ok32976)
