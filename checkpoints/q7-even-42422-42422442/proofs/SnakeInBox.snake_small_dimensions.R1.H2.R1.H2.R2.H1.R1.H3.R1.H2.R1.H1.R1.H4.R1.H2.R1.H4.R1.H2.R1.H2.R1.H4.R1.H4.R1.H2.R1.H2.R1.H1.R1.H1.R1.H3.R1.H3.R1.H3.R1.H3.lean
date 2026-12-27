import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1_H3_R1_H3_R1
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
private def s19913 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3539325) (lf 57349) (lf 57349)) (node (lf 88858040197222780681601030) (lf 698136016963354636) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (lf 97926681115943859833552900) (lf 15369543845)) (node (node (lf 92919001325701) (lf 109956397858883) (lf 92919001325701) (lf 92919001325701)) (node (lf 15906218125) (lf 8560181037701221892104) (lf 15906218125) (lf 15906218125)) (lf 7315497029) (lf 16040943791)) (node (node (lf 46731190542357) (lf 10469900316) (lf 46731190542357) (lf 46731190542357)) (node (lf 31339772796967) (lf 130851950936086) (lf 31339772796967) (lf 31339772796967)) (lf 48934106488855) (lf 3219847)) (node (node (lf 48932092846101) (lf 12080234548) (lf 48932092846101) (lf 48932092846101)) (node (lf 1466539) (lf 135255768875116) (lf 1466539) (lf 1466539)) (lf 15101304989) (lf 3440961))) (node (node (node (lf 1089541) (lf 954852741669879836) (lf 1089541) (lf 1089541)) (node (lf 57728185999399) (lf 13288824902) (lf 57728185999399) (lf 57728185999399)) (lf 963880284776317062) (lf 16040911047)) (node (node (lf 11476787339) (lf 14228414548) (lf 11476787339) (lf 11476787339)) (node (lf 16040583343) (lf 8781388846397831544844) (lf 16040583343) (lf 16040583343)) (lf 5302181903) (lf 16309182643)) (node (node (lf 99516071190661) (lf 9298167906335885885470) (lf 99516071190661) (lf 99516071190661)) (node (lf 135802102669479) (lf 108862657576996) (lf 135802102669479) (lf 135802102669479)) (lf 1777753) (lf 3162391)) (node (node (lf 972861642219094152) (lf 105560633098304) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 16980123837) (lf 7969822192339821985828) (lf 16980123837) (lf 16980123837)) (lf 8657838169) (lf 3244363))) (node (node (node (lf 11074117765) (lf 864783498371137576) (lf 11074117765) (lf 11074117765)) (node (lf 11342749833) (lf 972885282054144068) (lf 11342749833) (lf 11342749833)) (lf 7047028805) (lf 1049465172316979368)) (node (node (lf 918828892453707914) (lf 6715371531134182948888) (lf 918828892453707914) (lf 918828892453707914)) (node (lf 12148170899) (lf 7231862345302922264590) (lf 12148170899) (lf 12148170899)) (lf 12396716473472877428808) (lf 1684411689229664342)) (node (node (lf 47830836371463) (lf 9298077839840896450600) (lf 47830836371463) (lf 47830836371463)) (node (lf 31339638497305) (lf 135251071254566) (lf 31339638497305) (lf 31339638497305)) (lf 119311441666201) (lf 3178789)) (node (node (lf 990878240020267148) (lf 1008918474234003532) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 12819292335) (lf 9445624768634053771300) (lf 12819292335) (lf 12819292335)) (lf 1990885) (lf 3391835))) (node (node (node (lf 11208302727) (lf 12080930868) (lf 11208302727) (lf 11208302727)) (node (lf 15771984011) (lf 118756383326216) (lf 15771984011) (lf 15771984011)) (lf 119310502109321) (lf 110016824881924623630630988)) (node (node (lf 783713206178758790) (lf 7527028272577902870556) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 134702322573477) (lf 135249863294996) (lf 134702322573477) (lf 134702322573477)) (lf 102762974726248130400632852) (lf 140753999085790)) (node (node (lf 118209782210711) (lf 1008900882047959084) (lf 118209782210711) (lf 118209782210711)) (node (lf 864792845361676440) (lf 134153572876356) (lf 864792845361676440) (lf 864792845361676440)) (lf 1826971) (lf 3457327)) (node (node (lf 417827) (lf 1135030259722092640) (lf 417827) (lf 417827)) (node (lf 17248559293) (lf 8707908129171172032550) (lf 17248559293) (lf 17248559293)) (lf 7047258149) (lf 3244399)))) (node (node (node (node (lf 1138821) (lf 819744752580083736) (lf 1138821) (lf 1138821)) (node (lf 100617059377319) (lf 10403037198) (lf 100617059377319) (lf 100617059377319)) (lf 7822338331541218279556) (lf 7047274567)) (node (node (lf 756688309476966532) (lf 112163273179212) (lf 756688309476966532) (lf 756688309476966532)) (node (lf 25841409253391) (lf 6051207673089068548108) (lf 25841409253391) (lf 25841409253391)) (lf 130305886871749) (lf 7584211049)) (node (node (lf 83418980840616371656237074) (lf 783713204097630238) (lf 83418980840616371656237074) (lf 83418980840616371656237074)) (node (lf 65424767508503) (lf 7231862349700968775702) (lf 65424767508503) (lf 65424767508503)) (lf 103367511432038939215151126) (lf 3350935)) (node (node (lf 10330573028832560971784) (lf 105565330604086) (lf 10330573028832560971784) (lf 10330573028832560971784)) (node (lf 4362575917) (lf 135256305746036) (lf 4362575917) (lf 4362575917)) (lf 16980353229) (lf 3178821))) (node (node (node (lf 4630585349) (lf 774708756708950046) (lf 4630585349) (lf 4630585349)) (node (lf 57727112224777) (lf 16509747227) (lf 57727112224777) (lf 57727112224777)) (lf 1646665) (lf 15503777959)) (node (node (lf 3020136461) (lf 14362632278) (lf 3020136461) (lf 3020136461)) (node (lf 11745468585) (lf 6051207674188580175886) (lf 11745468585) (lf 11745468585)) (lf 7583948877) (lf 68727329169461)) (node (node (lf 117110136348821) (lf 8264952085320225423400) (lf 117110136348821) (lf 117110136348821)) (node (lf 135801968320663) (lf 130852890460196) (lf 135801968320663) (lf 135801968320663)) (lf 48934106505241) (lf 3375389)) (node (node (lf 237595) (lf 123158187999296) (lf 237595) (lf 237595)) (node (lf 12684992669) (lf 9002839860469435924516) (lf 12684992669) (lf 12684992669)) (lf 1153045214564942040) (lf 3424597))) (node (node (node (lf 13221798021) (lf 819749701120606252) (lf 13221798021) (lf 13221798021)) (node (lf 128104447385737) (lf 1044953871208480856) (lf 128104447385737) (lf 128104447385737)) (lf 57729259970569) (lf 1925227)) (node (node (lf 3154370575) (lf 94568200896536) (lf 3154370575) (lf 3154370575)) (node (lf 8929043885775664726162) (lf 8781388847497343172622) (lf 8929043885775664726162) (lf 8929043885775664726162)) (lf 16309199059) (lf 16577650871)) (node (node (lf 87421443301523) (lf 116559507521576) (lf 87421443301523) (lf 87421443301523)) (node (lf 106115288719541) (lf 118759604551736) (lf 106115288719541) (lf 106115288719541)) (lf 1008925627905638552) (lf 3309861)) (node (node (lf 10551816850382935736334) (lf 14227767374) (lf 10551816850382935736334) (lf 10551816850382935736334)) (node (lf 1564847) (lf 8781695104366632828964) (lf 1564847) (lf 1564847)) (lf 1990887) (lf 3514795))) (node (node (node (lf 13355835527) (lf 100066497790006) (lf 13355835527) (lf 13355835527)) (node (lf 59927477723173) (lf 135249057988616) (lf 59927477723173) (lf 59927477723173)) (lf 972888033719779464) (lf 139104127639757)) (node (node (lf 106505) (lf 98966515908636) (lf 106505) (lf 106505)) (node (lf 134702591025317) (lf 7305649324896429572116) (lf 134702591025317) (lf 134702591025317)) (lf 134704738771093) (lf 135255903944894)) (node (node (lf 7896026202252887867526) (lf 95665028448302) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 516147) (lf 129755660517446) (lf 516147) (lf 516147)) (lf 999920077649821850) (lf 3359031)) (node (node (lf 1466531) (lf 698136016694919176) (lf 1466531) (lf 1466531)) (node (lf 581699) (lf 8560262128882793775160) (lf 581699) (lf 581699)) (lf 7852564549) (lf 3277173)))) (node (node (node (node (lf 1204359) (lf 10201096216) (lf 1204359) (lf 1204359)) (node (lf 8486285992611741450374) (lf 10403086356) (lf 8486285992611741450374) (lf 8486285992611741450374)) (lf 1630279) (lf 7986798663)) (node (node (lf 900812294652502150) (lf 117653516173379) (lf 900812294652502150) (lf 900812294652502150)) (node (lf 11142328850567594852366) (lf 127552744914956) (lf 11142328850567594852366) (lf 11142328850567594852366)) (lf 121509793800333) (lf 8657969257)) (node (node (lf 99516071190675) (lf 98966650126366) (lf 99516071190675) (lf 99516071190675)) (node (lf 93694038668630720082395158) (lf 8707601875600417259542) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (lf 135804250415303) (lf 3178761)) (node (node (lf 101715094462601) (lf 12214452278) (lf 101715094462601) (lf 101715094462601)) (node (lf 4094074909) (lf 7305658340891777351716) (lf 4094074909) (lf 4094074909)) (lf 6376054815) (lf 3293509))) (node (node (node (lf 2483200005) (lf 918821190502998046) (lf 2483200005) (lf 2483200005)) (node (lf 92919941079177) (lf 747687708499165220) (lf 92919941079177) (lf 92919941079177)) (lf 40136939708425) (lf 13282160193960349040680)) (node (node (lf 112710479093899) (lf 15033172035) (lf 112710479093899) (lf 112710479093899)) (node (lf 105564794618024) (lf 118756785979406) (lf 105564794618024) (lf 105564794618024)) (lf 925775) (lf 139104664330421)) (node (node (lf 7822230218758660702340) (lf 7896026211044618059816) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 9076626847213796245654) (lf 101166210285606) (lf 9076626847213796245654) (lf 9076626847213796245654)) (lf 103971162662587912732344344) (lf 3490077)) (node (node (lf 1302683) (lf 1008916274136858696) (lf 1302683) (lf 1302683)) (node (lf 4362592311) (lf 8560172045895129923620) (lf 4362592311) (lf 4362592311)) (lf 843877) (lf 3424599))) (node (node (node (lf 1543626759) (lf 810743601377476654) (lf 1543626759) (lf 1543626759)) (node (lf 128105521160329) (lf 7305577260705321746440) (lf 128105521160329) (lf 128105521160329)) (lf 57730333745161) (lf 16040943819)) (node (node (lf 43433863667727) (lf 109961363914776) (lf 43433863667727) (lf 43433863667727)) (node (lf 31339638464533) (lf 90169885884436) (lf 31339638464533) (lf 31339638464533)) (lf 8929188018558074372242) (lf 114852675792889672658419772)) (node (node (lf 100615985504407) (lf 138549740404776) (lf 100615985504407) (lf 100615985504407)) (node (lf 106115288703145) (lf 134152767569976) (lf 106115288703145) (lf 106115288703145)) (lf 1007711) (lf 3227943)) (node (node (lf 122606218043535) (lf 917582) (lf 122606218043535) (lf 122606218043535)) (node (lf 11806492703664705601592) (lf 9076861023945032040484) (lf 11806492703664705601592) (lf 11806492703664705601592)) (lf 1925315) (lf 3211625))) (node (node (node (lf 1122313) (lf 105564055650368) (lf 1122313) (lf 1122313)) (node (lf 11068532865973856059404) (lf 8560027915313891016712) (lf 11068532865973856059404) (lf 11068532865973856059404)) (lf 1663051) (lf 1135037413930598572)) (node (node (lf 82814444134824463330082835) (lf 105563585773596) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 134702322458773) (lf 7305658332095684329492) (lf 134702322458773) (lf 134702322458773)) (lf 8117540287063797563540) (lf 17249050849)) (node (node (lf 13745439023113) (lf 11677859886) (lf 13745439023113) (lf 13745439023113)) (node (lf 94905178124558540946620442) (lf 129756868477016) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (lf 8389369941) (lf 3211577)) (node (node (lf 88255274414891845003001860) (lf 738675560167014408) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 1630403) (lf 8560262136579375169606) (lf 1630403) (lf 1630403)) (lf 16443580645) (lf 3187075)))) (node (node (node (node (lf 1335435) (lf 783715955829489692) (lf 1335435) (lf 1335435)) (node (lf 31338833174565) (lf 11006861348) (lf 31338833174565) (lf 31338833174565)) (lf 98531217821732469624815622) (lf 16577798375)) (node (node (lf 2885804043) (lf 1335374) (lf 2885804043) (lf 2885804043)) (node (lf 12819226791) (lf 6125057699778824273932) (lf 12819226791) (lf 12819226791)) (lf 1062962225558880396) (lf 7718199347)) (node (node (lf 117110136283283) (lf 86868935426078) (lf 117110136283283) (lf 117110136283283)) (node (lf 105015777091751) (lf 9445471638550141501462) (lf 105015777091751) (lf 105015777091751)) (lf 8191327264458147414166) (lf 3408145)) (node (node (lf 119307280490633) (lf 138550679928886) (lf 119307280490633) (lf 119307280490633)) (node (lf 8389107741) (lf 9002758795676143108132) (lf 8389107741) (lf 8389107741)) (lf 15101321375) (lf 3227975))) (node (node (node (lf 10000343173) (lf 10940039198) (lf 10000343173) (lf 10000343173)) (node (lf 15637749927) (lf 828753601303609382) (lf 15637749927) (lf 15637749927)) (lf 57730333745223) (lf 13282160193960214593576)) (node (node (lf 112711552966797) (lf 16912769148) (lf 112711552966797) (lf 112711552966797)) (node (lf 12886311080) (lf 135249460641806) (lf 12886311080) (lf 12886311080)) (lf 925773) (lf 1103514964915290292)) (node (node (lf 30238650343447) (lf 109962437656616) (lf 30238650343447) (lf 30238650343447)) (node (lf 35737953558581) (lf 127554489745446) (lf 35737953558581) (lf 35737953558581)) (lf 123709622509781) (lf 3440927)) (node (node (lf 10478164998020038606860) (lf 1008918473160114252) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 4228309023) (lf 7969885242734605287460) (lf 4228309023) (lf 4228309023)) (lf 942187) (lf 3277145))) (node (node (node (lf 4764917767) (lf 11678277678) (lf 4764917767) (lf 4764917767)) (node (lf 11745468587) (lf 91268592222216) (lf 11745468587) (lf 11745468587)) (lf 128107668906183) (lf 68727060930637)) (node (node (lf 86871016292486) (lf 123155503644696) (lf 86871016292486) (lf 86871016292486)) (node (lf 93091568025198314593337364) (lf 118757188632596) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (lf 48933972254741) (lf 1153060609204125884)) (node (node (lf 118209782161559) (lf 112161729380396) (lf 118209782161559) (lf 118209782161559)) (node (lf 7084382990303170461848) (lf 118760409858116) (lf 7084382990303170461848) (lf 7084382990303170461848)) (lf 1810635) (lf 3309867)) (node (node (lf 999903581552459918) (lf 14227996756) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 1441222253865304120) (lf 8707691956389057855526) (lf 1441222253865304120) (lf 1441222253865304120)) (lf 1876069) (lf 3342697))) (node (node (node (lf 79791760605869319544422404) (lf 12886237248) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 12684992677) (lf 8560117987306438590472) (lf 12684992677) (lf 12684992677)) (lf 13758980235) (lf 1135037413527748780)) (node (node (lf 14161436819) (lf 85769423798300) (lf 14161436819) (lf 14161436819)) (node (lf 9002839869819446395028) (lf 90170020102166) (lf 9002839869819446395028) (lf 9002839869819446395028)) (lf 1761367) (lf 141304157438144)) (node (node (lf 48929945346057) (lf 105565196386356) (lf 48929945346057) (lf 48929945346057)) (node (lf 1548443) (lf 129757942218856) (lf 1548443) (lf 1548443)) (lf 8389369885) (lf 3522875)) (node (node (lf 8412490009117514285188) (lf 972862740790706184) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 97926681115943860034904130) (lf 9076843038133824847960) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (lf 15906676933) (lf 3416479))))) (node (node (node (node (node (lf 155653) (lf 3383707) (lf 155653) (lf 155653)) (node (lf 88859811084653856798556166) (lf 10403020812) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (lf 117111747322053) (lf 1892455)) (node (node (lf 110511187370117) (lf 13423108168) (lf 110511187370117) (lf 110511187370117)) (node (lf 130303739076749) (lf 8560262102494514708488) (lf 130303739076749) (lf 130303739076749)) (lf 5167947789) (lf 131407344877742)) (node (node (lf 46732801155093) (lf 138548935098396) (lf 46732801155093) (lf 46732801155093)) (node (lf 34638441930791) (lf 135249997512726) (lf 34638441930791) (lf 34638441930791)) (lf 65426915254295) (lf 3227907)) (node (node (lf 48932092846089) (lf 123157382692916) (lf 48932092846089) (lf 48932092846089)) (node (lf 1400987) (lf 140753327095916) (lf 1400987) (lf 1400987)) (lf 14832804045) (lf 3506497))) (node (node (node (lf 872488965) (lf 10940022812) (lf 872488965) (lf 872488965)) (node (lf 57727112241161) (lf 14496784472) (lf 57727112241161) (lf 57727112241161)) (lf 1035937878814244998) (lf 16040911015)) (node (node (lf 13624270987) (lf 14227767363) (lf 13624270987) (lf 13624270987)) (node (lf 16040452239) (lf 9003074034455920082956) (lf 16040452239) (lf 16040452239)) (lf 7449731087) (lf 1108019665060905138)) (node (node (lf 117110136316053) (lf 10604118046) (lf 117110136316053) (lf 117110136316053)) (node (lf 135802102669463) (lf 118758262374436) (lf 135802102669463) (lf 135802102669463)) (lf 53332287348821) (lf 3277079)) (node (node (lf 972878684850667668) (lf 12885540928) (lf 972878684850667668) (lf 972878684850667668)) (node (lf 12685058221) (lf 8560118002699601379364) (lf 12685058221) (lf 12685058221)) (lf 141302345490649) (lf 3244369))) (node (node (node (lf 13221601413) (lf 900812295390167080) (lf 13221601413) (lf 13221601413)) (node (lf 15637749925) (lf 1044942876092203076) (lf 15637749925) (lf 15637749925)) (lf 4899512329) (lf 1049465172316979368)) (node (node (lf 918828892453707908) (lf 756688305516773400) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 16308936883) (lf 7305649321597894688782) (lf 16308936883) (lf 16308936883)) (lf 5839167571) (lf 16577880279)) (node (node (lf 47832447049751) (lf 963862685006020648) (lf 47832447049751) (lf 47832447049751)) (node (lf 35737953443865) (lf 140748629475366) (lf 35737953443865) (lf 35737953443865)) (lf 123709622493385) (lf 3195173)) (node (node (lf 990895282651873428) (lf 9298167931624653324364) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 12819292319) (lf 8560262117887677497380) (lf 12819292319) (lf 12819292319)) (lf 1876163) (lf 3440987))) (node (node (node (lf 13355786375) (lf 12080144436) (lf 13355786375) (lf 13355786375)) (node (lf 8633859947400709554314) (lf 127552476479496) (lf 8633859947400709554314) (lf 8633859947400709554314)) (lf 128106595131529) (lf 110016382146554406048989228)) (node (node (lf 1006739465) (lf 94568469331996) (lf 1006739465) (lf 1006739465)) (node (lf 103916265447589) (lf 140747421515796) (lf 103916265447589) (lf 103916265447589)) (lf 121510599237829) (lf 140753999085758)) (node (node (lf 6715326495144419672198) (lf 9298167914032467279916) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 516157) (lf 135253084520516) (lf 516157) (lf 516157)) (lf 1728715) (lf 3506479)) (node (node (lf 1351843) (lf 138553498501216) (lf 1351843) (lf 1351843)) (node (lf 17248559289) (lf 8781695105466144456742) (lf 17248559289) (lf 17248559289)) (lf 7852630117) (lf 3285391)))) (node (node (node (node (lf 1204357) (lf 864780748853870616) (lf 1204357) (lf 1204357)) (node (lf 100617059360903) (lf 738675560569667598) (lf 100617059360903) (lf 100617059360903)) (lf 8412634141899923931268) (lf 7047274535)) (node (node (lf 900803497552822404) (lf 13691543628) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 61027123585063) (lf 90169349013516) (lf 61027123585063) (lf 61027123585063)) (lf 112713566560397) (lf 70926084186217)) (node (node (lf 83418980840614172431630340) (lf 95668115193886) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 30239992635415) (lf 7305649325995941199894) (lf 30239992635415) (lf 30239992635415)) (lf 103367511405016791359471638) (lf 3449251)) (node (node (lf 84122774184073) (lf 109963377180726) (lf 84122774184073) (lf 84122774184073)) (node (lf 4362575901) (lf 140753998184566) (lf 4362575901) (lf 4362575901)) (lf 14832738461) (lf 3195205))) (node (node (node (lf 1409392645) (lf 819744752982736926) (lf 1409392645) (lf 1409392645)) (node (lf 57728185999369) (lf 16510050422) (lf 57728185999369) (lf 57728185999369)) (lf 4899528773) (lf 1908841)) (node (node (lf 5167620109) (lf 14362001475) (lf 5167620109) (lf 5167620109)) (node (lf 12953444525) (lf 90169483231246) (lf 12953444525) (lf 12953444525)) (lf 647245) (lf 13724936101522781798452)) (node (node (lf 6641530511650192507012) (lf 98967321215016) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 7010591510958326464662) (lf 134151425392676) (lf 7010591510958326464662) (lf 7010591510958326464662)) (lf 53332287332377) (lf 3391773)) (node (node (lf 253979) (lf 12885819456) (lf 253979) (lf 253979)) (node (lf 16980091053) (lf 9076626836764408348708) (lf 16980091053) (lf 16980091053)) (lf 140752589668572) (lf 3539285))) (node (node (node (lf 1543577607) (lf 864785697394393132) (lf 1543577607) (lf 1543577607)) (node (lf 12416524425) (lf 76974940848136) (lf 12416524425) (lf 12416524425)) (lf 7047159881) (lf 7449976939)) (node (node (lf 5301854223) (lf 7896026202248525037592) (lf 5301854223) (lf 5301854223)) (node (lf 1482805) (lf 9002749776382260445198) (lf 1482805) (lf 1482805)) (lf 14295916691) (lf 1112522164304265398)) (node (node (lf 100615582834835) (lf 8265105207707556298792) (lf 100615582834835) (lf 100615582834835)) (node (lf 101717107974313) (lf 127555697705016) (lf 101717107974313) (lf 101717107974313)) (lf 977398781112287384) (lf 3326245)) (node (node (lf 10551960982613777399830) (lf 14362001486) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 1564831) (lf 9076843009546522525732) (lf 1564831) (lf 1564831)) (lf 1892547) (lf 3162467))) (node (node (node (lf 11208417415) (lf 12215148598) (lf 11208417415) (lf 11208417415)) (node (lf 59926403915789) (lf 140746616209416) (lf 59926403915789) (lf 59926403915789)) (lf 1044945627757707400) (lf 139104127639725)) (node (node (lf 149534520999944) (lf 100066027552796) (lf 149534520999944) (lf 149534520999944)) (node (lf 134702591025301) (lf 8560027921910960783380) (lf 134702591025301) (lf 134702591025301)) (lf 134705007206549) (lf 2105473)) (node (node (lf 7896026205551489900678) (lf 11677581358) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 516139) (lf 134153707094086) (lf 516139) (lf 516139)) (lf 1810525) (lf 3408183)) (node (node (lf 1351717) (lf 698139315229851656) (lf 1351717) (lf 1351717)) (node (lf 614467) (lf 8707908139066776682552) (lf 614467) (lf 614467)) (lf 7852564517) (lf 3252619)))) (node (node (node (node (lf 1335431) (lf 1134996726496591896) (lf 1335431) (lf 1335431)) (node (lf 8486322021408760414342) (lf 10403102742) (lf 8486322021408760414342) (lf 8486322021408760414342)) (lf 47834058006599) (lf 7986798631)) (node (node (lf 900812294652502148) (lf 10939662414) (lf 900812294652502148) (lf 900812294652502148)) (node (lf 11745452199) (lf 129751768203276) (lf 11745452199) (lf 11745452199)) (lf 130305886822541) (lf 1990771)) (node (node (lf 117108257235091) (lf 100066161770526) (lf 117108257235091) (lf 117108257235091)) (node (lf 93696104730989123407855638) (lf 8781388851895389683734) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (lf 119311441649815) (lf 3211529)) (node (node (lf 119307280507017) (lf 116560447045686) (lf 119307280507017) (lf 119307280507017)) (node (lf 8389107765) (lf 7969741127546529169444) (lf 8389107765) (lf 8389107765)) (lf 6375989279) (lf 3342661))) (node (node (node (lf 4630683653) (lf 89620801503262) (lf 4630683653) (lf 4630683653)) (node (lf 128104447402149) (lf 828752501791981604) (lf 128104447402149) (lf 128104447402149)) (lf 5973286983) (lf 108807456308923179341512744)) (node (node (lf 112711552835723) (lf 15033983072) (lf 112711552835723) (lf 112711552835723)) (node (lf 11678351528) (lf 129751902421006) (lf 11678351528) (lf 11678351528)) (lf 630857) (lf 1135041812513980628)) (node (node (lf 7822230220957683957892) (lf 8265006128515753967656) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 9076653869361651826838) (lf 107763280150566) (lf 9076653869361651826838) (lf 9076653869361651826838)) (lf 12691760790363645214744) (lf 3522845)) (node (node (lf 1269907) (lf 13422411848) (lf 1269907) (lf 1269907)) (node (lf 4362592303) (lf 8781532974780047196196) (lf 4362592303) (lf 4362592303)) (lf 876645) (lf 3539287))) (node (node (node (lf 2617368583) (lf 864786796906020910) (lf 2617368583) (lf 2617368583)) (node (lf 8560118005452542083208) (lf 8559955857719852957704) (lf 8560118005452542083208) (lf 8560118005452542083208)) (lf 119310502125765) (lf 1071986469458493610)) (node (node (lf 96217938911371) (lf 112160387203096) (lf 96217938911371) (lf 96217938911371)) (node (lf 64325255864357) (lf 101165002326036) (lf 64325255864357) (lf 64325255864357)) (lf 1744981) (lf 114852675792889672658288700)) (node (node (lf 118208171548823) (lf 100067101294636) (lf 118208171548823) (lf 118208171548823)) (node (lf 106115288703129) (lf 135252279214136) (lf 106115288703129) (lf 106115288703129)) (lf 104576584825608356753915930) (lf 3260711)) (node (node (lf 855771350710796430) (lf 16912449614) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 11806492703664705601592) (lf 9445795905419894161444) (lf 11806492703664705601592) (lf 11806492703664705601592)) (lf 1925283) (lf 3228009))) (node (node (node (lf 2751668233) (lf 954868679756505152) (lf 2751668233) (lf 2751668233)) (node (lf 11068532865973856010252) (lf 6789149491433807593480) (lf 11068532865973856010252) (lf 11068532865973856010252)) (lf 5302231115) (lf 1067481769849749676)) (node (node (lf 10134659219) (lf 918820091125661724) (lf 10134659219) (lf 10134659219)) (node (lf 6936804533563976614036) (lf 9002839851673342902292) (lf 6936804533563976614036) (lf 6936804533563976614036)) (lf 9003002018649834406036) (lf 17249050817)) (node (node (lf 31337759301653) (lf 138550143057966) (lf 31337759301653) (lf 31337759301653)) (node (lf 1564861) (lf 130856380121176) (lf 1564861) (lf 1564861)) (lf 6241820701) (lf 3277113)) (node (node (lf 99517413531813) (lf 747682759421771784) (lf 99517413531813) (lf 99517413531813)) (node (lf 1663171) (lf 8707836089169320017990) (lf 1663171) (lf 1663171)) (lf 15638241477) (lf 3219847)))) (node (node (node (node (lf 1597579) (lf 810737553593761820) (lf 1597579) (lf 1597579)) (node (lf 22542605918217) (lf 11141341222) (lf 22542605918217) (lf 22542605918217)) (lf 98531217821735768159698950) (lf 15638257863)) (node (node (lf 5033287691) (lf 639043) (lf 5033287691) (lf 5033287691)) (node (lf 11745419407) (lf 7231862344203410636812) (lf 11745419407) (lf 11745419407)) (lf 1062970472097464460) (lf 16577896691)) (node (node (lf 86321931657349) (lf 10603839518) (lf 86321931657349) (lf 86321931657349)) (node (lf 105015777091735) (lf 91270471270436) (lf 105015777091735) (lf 105015777091735)) (lf 9076798002144061571222) (lf 3522835)) (node (node (lf 119309428007061) (lf 8265060184905422045248) (lf 119309428007061) (lf 119309428007061)) (node (lf 12953559221) (lf 9445480653445977653284) (lf 12953559221) (lf 12953559221)) (lf 1827031) (lf 3260743))) (node (node (node (lf 11074084997) (lf 10603749406) (lf 11074084997) (lf 11074084997)) (node (lf 101716168335497) (lf 1044926383417786406) (lf 101716168335497) (lf 101716168335497)) (lf 48933166964745) (lf 128108474212521)) (node (node (lf 774704907278172292) (lf 16912449603) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 3691421747) (lf 140747018862606) (lf 3691421747) (lf 3691421747)) (lf 794697) (lf 9298262528114529304756)) (node (node (lf 47830836387863) (lf 918826688195428392) (lf 47830836387863) (lf 47830836387863)) (node (lf 31339772813337) (lf 129753513033766) (lf 31339772813337) (lf 31339772813337)) (lf 119311441764505) (lf 3473695)) (node (node (lf 103914386137229) (lf 13690847308) (lf 103914386137229) (lf 103914386137229)) (node (lf 4228243487) (lf 8560181053094384680996) (lf 4228243487) (lf 4228243487)) (lf 106994141370981130044981282) (lf 3293529))) (node (node (node (lf 4765048839) (lf 819754099167117364) (lf 4765048839) (lf 4765048839)) (node (lf 11611234443) (lf 101164197019656) (lf 11611234443) (lf 11611234443)) (lf 119310502125705) (lf 68727060930605)) (node (node (lf 95667109314694) (lf 10201464856) (lf 95667109314694) (lf 95667109314694)) (node (lf 101716973740197) (lf 127553281785876) (lf 101716973740197) (lf 101716973740197)) (lf 64327403610133) (lf 1153060608667254972)) (node (node (lf 100615985488019) (lf 94565516820524) (lf 100615985488019) (lf 100615985488019)) (node (lf 864792845495992488) (lf 127556503011396) (lf 864792845495992488) (lf 864792845495992488)) (lf 1810587) (lf 3391789)) (node (node (lf 303139) (lf 123159664394326) (lf 303139) (lf 303139)) (node (lf 12953575609) (lf 7305793449980110340134) (lf 12953575609) (lf 12953575609)) (lf 7315726437) (lf 3195245))) (node (node (node (lf 92919001325703) (lf 12885450816) (lf 92919001325703) (lf 92919001325703)) (node (lf 11611185293) (lf 7969876220142187741192) (lf 11611185293) (lf 11611185293)) (lf 15772246155) (lf 1957999)) (node (node (lf 7748434236364146507923) (lf 10469621788) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 9002857884217955877012) (lf 108861718052886) (lf 9002857884217955877012) (lf 9002857884217955877012)) (lf 48934106587159) (lf 3162371)) (node (node (lf 48932092846103) (lf 7822338320538517733428) (lf 48932092846103) (lf 48932092846103)) (node (lf 1564851) (lf 135255500439656) (lf 1564851) (lf 1564851)) (lf 15101305045) (lf 3350935)) (node (node (lf 8412526037914533249156) (lf 1044920334828765192) (lf 8412526037914533249156) (lf 8412526037914533249156)) (lf 97926090784102505085681668) (lf 15906676901) (lf 3441021))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 734172511369134104) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 88859811120682653817520134) (lf 828747552983023628) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (lf 112713432342661) (lf 7449944167)) (node (node (lf 110512261111941) (lf 954875276826345539) (lf 110512261111941) (lf 110512261111941)) (node (lf 8707709974640019669132) (lf 9003056017858387312648) (lf 8707709974640019669132) (lf 8707709974640019669132)) (lf 7315496973) (lf 62129856946281)) (node (node (lf 46732801187861) (lf 92369580261406) (lf 46732801187861) (lf 46732801187861)) (node (lf 31339772698647) (lf 6125057705276382412822) (lf 31339772698647) (lf 31339772698647)) (lf 65426780905495) (lf 3260675)) (node (node (lf 10330573028832560988180) (lf 12080513076) (lf 10330573028832560988180) (lf 10330573028832560988180)) (node (lf 855787295240175770) (lf 135255903092846) (lf 855787295240175770) (lf 855787295240175770)) (lf 16980353237) (lf 3522881))) (node (node (node (lf 1409359877) (lf 10469531676) (lf 1409359877) (lf 1409359877)) (node (lf 31338833158153) (lf 15570526312) (lf 31338833158153) (lf 31338833158153)) (lf 8486466154191170060422) (lf 16577781959)) (node (node (lf 7453250302387237781643) (lf 1135023665269669972) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 131403384938639) (lf 6051198666989325418510) (lf 131403384938639) (lf 131403384938639)) (lf 61028197523471) (lf 2007157)) (node (node (lf 99516339626117) (lf 138549069316126) (lf 99516339626117) (lf 99516339626117)) (node (lf 135801968418983) (lf 127554355527716) (lf 135801968418983) (lf 135801968418983)) (lf 48934106603545) (lf 3326231)) (node (node (lf 972878684850667656) (lf 1135012667535769664) (lf 972878684850667656) (lf 972878684850667656)) (node (lf 12685058205) (lf 8707691955289546227748) (lf 12685058205) (lf 12685058205)) (lf 1153045214564942040) (lf 3375445))) (node (node (node (lf 11074183301) (lf 900812289283219496) (lf 11074183301) (lf 11074183301)) (node (lf 101716168319113) (lf 972886381565771846) (lf 101716168319113) (lf 101716168319113)) (lf 57730333745221) (lf 128108541313192)) (node (node (lf 1171471) (lf 92369177608216) (lf 1171471) (lf 1171471)) (node (lf 12282388627) (lf 7969732108252646506510) (lf 12282388627) (lf 12282388627)) (lf 5704933395) (lf 16577880247)) (node (node (lf 84023517546404981246148614) (lf 1008898681950814248) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 11511025036863824265240) (lf 107764488110136) (lf 11511025036863824265240) (lf 11511025036863824265240)) (lf 123709622493337) (lf 3227941)) (node (node (lf 990895282651873420) (lf 13691125836) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 1564855) (lf 9076770951952484466724) (lf 1564855) (lf 1564855)) (lf 1876131) (lf 3539291))) (node (node (node (lf 10134610055) (lf 864791194952532022) (lf 10134610055) (lf 10134610055)) (node (lf 1417261) (lf 129751499767816) (lf 1417261) (lf 1417261)) (lf 128107668906121) (lf 110016824881924623630434348)) (node (node (lf 122893) (lf 95667980976156) (lf 122893) (lf 122893)) (node (lf 103916265447573) (lf 6789140490831622602772) (lf 103916265447573) (lf 103916265447573)) (lf 134704738771141) (lf 140753998954686)) (node (node (lf 7895918115861830975622) (lf 11543642156) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 499763) (lf 118760544075846) (lf 499763) (lf 499763)) (lf 1728667) (lf 3277107)) (node (node (lf 1368227) (lf 16912449648) (lf 1368227) (lf 1368227)) (node (lf 1153027620231151800) (lf 7305793459875714990136) (lf 1153027620231151800) (lf 1153027620231151800)) (lf 7315693637) (lf 3482023)))) (node (node (node (node (lf 1335429) (lf 954852741401444376) (lf 1335429) (lf 1335429)) (node (lf 6715398561535624495238) (lf 828747553117241358) (lf 6715398561535624495238) (lf 6715398561535624495238)) (lf 8412670170696942895236) (lf 7449927751)) (node (node (lf 900812293645844612) (lf 13690830915) (lf 900812293645844612) (lf 900812293645844612)) (node (lf 61026049777679) (lf 108861046964236) (lf 61026049777679) (lf 61026049777679)) (lf 130305886871693) (lf 7584194665)) (node (node (lf 83418980840616371656237060) (lf 810734799580200990) (lf 83418980840616371656237060) (lf 83418980840616371656237060)) (node (lf 34638307581975) (lf 7969732112650693017622) (lf 34638307581975) (lf 34638307581975)) (lf 119311441748167) (lf 3514795)) (node (node (lf 101715094462613) (lf 918834384776822838) (lf 101715094462613) (lf 101715094462613)) (node (lf 8389140541) (lf 6789149506826970382372) (lf 8389140541) (lf 8389140541)) (lf 16980353181) (lf 3227973))) (node (node (node (lf 2483134469) (lf 864780749256523806) (lf 2483134469) (lf 2483134469)) (node (lf 11342766245) (lf 16509788278) (lf 11342766245) (lf 11342766245)) (lf 48933166964805) (lf 62129453998121)) (node (node (lf 5167751181) (lf 1135024762163740739) (lf 5167751181) (lf 5167751181)) (node (lf 12953444521) (lf 107761669537806) (lf 12953444521) (lf 12953444521)) (lf 647241) (lf 13724904574675183108148)) (node (node (lf 7822122132367603810436) (lf 7379517376979811090472) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 9076653869361651925158) (lf 135250937036836) (lf 9076653869361651925158) (lf 9076653869361651925158)) (lf 53332287234073) (lf 3440925)) (node (node (lf 221203) (lf 138551351017536) (lf 221203) (lf 221203)) (node (lf 16980091037) (lf 7305793448880598712356) (lf 16980091037) (lf 16980091037)) (lf 140752589668568) (lf 3359063))) (node (node (node (lf 2617319431) (lf 11544059948) (lf 2617319431) (lf 2617319431)) (node (lf 15637881001) (lf 78074452492296) (lf 15637881001) (lf 15637881001)) (lf 5973286921) (lf 7315742763)) (node (node (lf 5301985295) (lf 100065759117336) (lf 5301985295) (lf 5301985295)) (node (lf 64324987412517) (lf 9003074035555431710734) (lf 64324987412517) (lf 64324987412517)) (lf 16309215443) (lf 1024123)) (node (node (lf 118207768879251) (lf 123156577386536) (lf 118207768879251) (lf 118207768879251)) (node (lf 101717107974297) (lf 129754720993336) (lf 101717107974297) (lf 101717107974297)) (lf 778333) (lf 3162407)) (node (node (lf 10551960982613777399822) (lf 15033172046) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 1581121) (lf 8781713118765142343716) (lf 1581121) (lf 1581121)) (lf 1892515) (lf 3195235))) (node (node (node (lf 13355901063) (lf 1135007172595253302) (lf 13355901063) (lf 13355901063)) (node (lf 11068532865973856059428) (lf 6125057697579801018376) (lf 11068532865973856059428) (lf 11068532865973856059428)) (lf 1044953874296258696) (lf 139104127393965)) (node (node (lf 1204243) (lf 7527136358968959959068) (lf 1204243) (lf 1204243)) (node (lf 103915996881045) (lf 8707601874500905631764) (lf 103915996881045) (lf 103915996881045)) (lf 134704470204565) (lf 70926889525345)) (node (node (lf 7896026205551422750854) (lf 116559910174766) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 1007679) (lf 135253218738246) (lf 1007679) (lf 1007679)) (lf 6510321693) (lf 3424567)) (node (node (lf 29140078370853) (lf 698140414741495816) (lf 29140078370853) (lf 29140078370853)) (node (lf 680003) (lf 9002902928456405270596) (lf 680003) (lf 680003)) (lf 6778560549) (lf 3309943)))) (node (node (node (node (lf 1597575) (lf 1134990677303123992) (lf 1597575) (lf 1597575)) (node (lf 8486322024707295297670) (lf 11006148635) (lf 8486322024707295297670) (lf 8486322024707295297670)) (lf 98530627489893313900199942) (lf 6912794663)) (node (node (lf 1138699) (lf 7516831811) (lf 1138699) (lf 1138699)) (node (lf 11745452175) (lf 135249326424076) (lf 11745452175) (lf 11745452175)) (lf 1062970472097464516) (lf 7986913395)) (node (node (lf 99516339626131) (lf 105563719991326) (lf 99516339626131) (lf 99516339626131)) (node (lf 101717107957927) (lf 9002749780780306956310) (lf 101717107957927) (lf 101717107957927)) (lf 135804116066455) (lf 3293449)) (node (node (lf 119309428007063) (lf 117659958689846) (lf 119309428007063) (lf 119309428007063)) (node (lf 4094009373) (lf 8560036937906308562980) (lf 4094009373) (lf 4094009373)) (lf 15101321431) (lf 3162439))) (node (node (node (lf 4630814725) (lf 954849988058832926) (lf 4630814725) (lf 4630814725)) (node (lf 12416524455) (lf 882795697320525860) (lf 12416524455) (lf 12416524455)) (lf 7047028807) (lf 13282128667113555558440)) (node (node (lf 95118293049477) (lf 1335408) (lf 95118293049477) (lf 95118293049477)) (node (lf 12886327468) (lf 130851414065166) (lf 12886327468) (lf 12886327468)) (lf 7584096333) (lf 1135041812513980596)) (node (node (lf 7822230220957885309060) (lf 105564391079976) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 9076653868811560468630) (lf 108862791794726) (lf 9076653868811560468630) (lf 9076653868811560468630)) (lf 12691792317210438467608) (lf 3359007)) (node (node (lf 1269899) (lf 123158724870216) (lf 1269899) (lf 1269899)) (node (lf 4362592287) (lf 9076680879959936892964) (lf 4362592287) (lf 4362592287)) (lf 827427) (lf 3178841))) (node (node (node (lf 4764852231) (lf 918829992434565166) (lf 4764852231) (lf 4764852231)) (node (lf 3154485291) (lf 82472499068936) (lf 3154485291) (lf 3154485291)) (lf 128106595147973) (lf 1941613)) (node (node (lf 96217938911367) (lf 10201186328) (lf 96217938911367) (lf 96217938911367)) (node (lf 64325255864341) (lf 107762072190996) (lf 64325255864341) (lf 64325255864341)) (lf 64327135158341) (lf 114852675792889672121417788)) (node (node (lf 100615582834823) (lf 105564659515436) (lf 100615582834823) (lf 100615582834823)) (node (lf 101716973658265) (lf 140749837434936) (lf 101716973658265) (lf 101716973658265)) (lf 1827037) (lf 3309863)) (node (node (lf 999886538786652302) (lf 117661971955796) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 1441222253865320508) (lf 9076870031144286797860) (lf 1441222253865320508) (lf 1441222253865320508)) (lf 1990819) (lf 3260777))) (node (node (node (lf 4899151881) (lf 1008911880586788928) (lf 4899151881) (lf 4899151881)) (node (lf 11611234469) (lf 8560036922513145774088) (lf 11611234469) (lf 11611234469)) (lf 99740291179273090748661770) (lf 1135037413930401964)) (node (node (lf 12013707411) (lf 7822338307344378200092) (lf 12013707411) (lf 12013707411)) (node (lf 9002857885867424759972) (lf 7969885233938512265236) (lf 9002857885867424759972) (lf 9002857885867424759972)) (lf 9002984002601856041108) (lf 17248821441)) (node (node (lf 48929945346069) (lf 100067638165556) (lf 48929945346069) (lf 48929945346069)) (node (lf 1548467) (lf 134154915053656) (lf 1548467) (lf 1548467)) (lf 8389369933) (lf 3359035)) (node (node (lf 6641602578041397330052) (lf 828747552714588168) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 1728707) (lf 9003056051943247773766) (lf 1728707) (lf 1728707)) (lf 15638241445) (lf 3375485)))) (node (node (node (node (lf 1335443) (lf 864780749122306076) (lf 1335443) (lf 1335443)) (node (lf 57727112241189) (lf 12349300792) (lf 57727112241189) (lf 57727112241189)) (lf 118210990497927) (lf 15638257831)) (node (node (lf 9597722763) (lf 1597518) (lf 9597722763) (lf 9597722763)) (node (lf 16040452263) (lf 7305649320498383061004) (lf 16040452263) (lf 16040452263)) (lf 1062970472097415308) (lf 16443662515)) (node (node (lf 99516339658901) (lf 116558836432926) (lf 99516339658901) (lf 99516339658901)) (node (lf 135802505339063) (lf 101166076067876) (lf 135802505339063) (lf 135802505339063)) (lf 9076770979996205891734) (lf 3195157)) (node (node (lf 119309428007049) (lf 112163071557696) (lf 119309428007049) (lf 119309428007049)) (node (lf 12953559213) (lf 7231952429390097743908) (lf 12953559213) (lf 12953559213)) (lf 14967038111) (lf 3293511))) (node (node (node (lf 13221568645) (lf 1134996726899245086) (lf 13221568645) (lf 13221568645)) (node (lf 128104447402121) (lf 1044936279022436408) (lf 128104447402121) (lf 128104447402121)) (lf 57729259986953) (lf 128108541542600)) (node (node (lf 918820095354028164) (lf 85772107743256) (lf 918820095354028164) (lf 918820095354028164)) (node (lf 92487031301390908245950482) (lf 6125057700878335901710) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (lf 925769) (lf 1135041811574325428)) (node (node (lf 47832447000599) (lf 7822338313941447966760) (lf 47832447000599) (lf 47832447000599)) (node (lf 35737953558553) (lf 130853024677926) (lf 35737953558553) (lf 35737953558553)) (lf 123709622509769) (lf 3490079)) (node (node (lf 121506572181645) (lf 1135019264605536332) (lf 121506572181645) (lf 121506572181645)) (node (lf 12953575583) (lf 8707755005684329529380) (lf 12953575583) (lf 12953575583)) (lf 1892581) (lf 3342681))) (node (node (node (lf 9597689991) (lf 864790095440904244) (lf 9597689991) (lf 9597689991)) (node (lf 11745452171) (lf 107761266884616) (lf 11745452171) (lf 11745452171)) (lf 128106595147913) (lf 62129722466349)) (node (node (lf 95668115988618) (lf 138548666662936) (lf 95668115988618) (lf 95668115988618)) (node (lf 101716973740181) (lf 129752305074196) (lf 101716973740181) (lf 101716973740181)) (lf 64327135043605) (lf 17249001711)) (node (node (lf 118208171532435) (lf 11543363628) (lf 118208171532435) (lf 118208171532435)) (node (lf 864792845495992472) (lf 129755526299716) (lf 864792845495992472) (lf 864792845495992472)) (lf 1827027) (lf 3457325)) (node (node (lf 319523) (lf 14362214486) (lf 319523) (lf 319523)) (node (lf 17248559295) (lf 8560181054193896308774) (lf 17248559295) (lf 17248559295)) (lf 7852597349) (lf 3244397))) (node (node (node (lf 110511187370119) (lf 1135012670153392192) (lf 110511187370119) (lf 110511187370119)) (node (lf 15906218149) (lf 8560172030501967134728) (lf 15906218149) (lf 15906218149)) (lf 1053954476615417994) (lf 62129856700463)) (node (node (lf 1220629) (lf 1134992876326469660) (lf 1220629) (lf 1220629)) (node (lf 9002857885867424645268) (lf 118757322850326) (lf 9002857885867424645268) (lf 9002857885867424645268)) (lf 52232775720983) (lf 3187075)) (node (node (lf 31337759285257) (lf 112162266251316) (lf 31337759285257) (lf 31337759285257)) (node (lf 1564843) (lf 130857722298476) (lf 1564843) (lf 1564843)) (lf 15101305037) (lf 3375425)) (node (node (lf 8412526040113556504708) (lf 1098963530357309448) (lf 8412526040113556504708) (lf 8412526040113556504708)) (lf 97926681079912863791333380) (lf 16443547845) (lf 3473789))))) (node (node (node (node (node (lf 1106053) (lf 810737553325326360) (lf 1106053) (lf 1106053)) (node (lf 88859811120685952352403462) (lf 1044920335097200652) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (lf 8412670172896167502018) (lf 7986815079)) (node (node (lf 110512261243017) (lf 963882476215304259) (lf 110512261243017) (lf 110512261243017)) (node (lf 1433647) (lf 78074720927756) (lf 1433647) (lf 1433647)) (lf 59928551661581) (lf 7584211053)) (node (node (lf 83418980732527781374738436) (lf 94568603549726) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 65424767508519) (lf 6789140491931134230550) (lf 65424767508519) (lf 65424767508519)) (lf 103366625961301253300994070) (lf 3293443)) (node (node (lf 10330573028832560988168) (lf 138550545711156) (lf 10330573028832560988168) (lf 10330573028832560988168)) (node (lf 4362575925) (lf 140753461313646) (lf 4362575925) (lf 4362575925)) (lf 14832803997) (lf 3547567))) (node (node (node (lf 2483101701) (lf 1134996726765027356) (lf 2483101701) (lf 2483101701)) (node (lf 57728185999397) (lf 15838961772) (lf 57728185999397) (lf 57728185999397)) (lf 1035945575395639430) (lf 16577781927)) (node (node (lf 1155085) (lf 1135023662652096579) (lf 1155085) (lf 1155085)) (node (lf 8781505959233624260750) (lf 82472901722126) (lf 8781505959233624260750) (lf 8781505959233624260750)) (lf 6510207053) (lf 68727329415221)) (node (node (lf 117108525670533) (lf 7527082322370501181480) (lf 117108525670533) (lf 117108525670533)) (node (lf 135802505322663) (lf 129753378816036) (lf 135802505322663) (lf 135802505322663)) (lf 53332287348761) (lf 3424537)) (node (node (lf 972878684850651272) (lf 116561118134336) (lf 972878684850651272) (lf 972878684850651272)) (node (lf 16980091061) (lf 8781478931584518651940) (lf 16980091061) (lf 16980091061)) (lf 123709958095064) (lf 3391829))) (node (node (node (lf 13221666949) (lf 11275624488) (lf 13221666949) (lf 13221666949)) (node (lf 128105521160357) (lf 1044943975603830854) (lf 128105521160357) (lf 128105521160357)) (lf 48933166948361) (lf 128108407095464)) (node (node (lf 3154239499) (lf 7822194189957278826520) (lf 3154239499) (lf 3154239499)) (node (lf 16308953267) (lf 8560027918612425900046) (lf 16308953267) (lf 16308953267)) (lf 14430150867) (lf 16577781975)) (node (node (lf 84023517546408279848181766) (lf 11274928168) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 11511056563710483300376) (lf 108863999754296) (lf 11511056563710483300376) (lf 11511056563710483300376)) (lf 123709622395033) (lf 3260709)) (node (node (lf 1302559) (lf 138552156323916) (lf 1302559) (lf 1302559)) (node (lf 12819226783) (lf 8707908128071660404772) (lf 12819226783) (lf 12819226783)) (lf 1925351) (lf 3318163))) (node (node (node (lf 11208351879) (lf 918834390481076278) (lf 11208351879) (lf 11208351879)) (node (lf 59926403964965) (lf 134149546344456) (lf 59926403964965) (lf 59926403964965)) (lf 1044953874296258756) (lf 110016824881924623227781164)) (node (node (lf 122889) (lf 7527082315773431414812) (lf 122889) (lf 122889)) (node (lf 101716973625493) (lf 7231862348601457147924) (lf 101716973625493) (lf 101716973625493)) (lf 119311307415701) (lf 140753462083774)) (node (node (lf 7896026205551489900690) (lf 98967723868206) (lf 7896026205551489900690) (lf 7896026205551489900690)) (node (lf 499755) (lf 127556637229126) (lf 499755) (lf 499755)) (lf 1663131) (lf 3424565)) (node (node (lf 1400995) (lf 698134917183275016) (lf 1400995) (lf 1400995)) (node (lf 565315) (lf 8560181064089500958776) (lf 565315) (lf 565315)) (lf 7315693605) (lf 3195253)))) (node (node (node (node (lf 1138823) (lf 10939990040) (lf 1138823) (lf 1138823)) (node (lf 8486322024707362447522) (lf 1044920335231418382) (lf 8486322024707362447522) (lf 8486322024707362447522)) (lf 8412670172895966150788) (lf 7449927719)) (node (node (lf 7379454317793297612932) (lf 13691805772) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 11142112669538808283150) (lf 118756651761676) (lf 11142112669538808283150) (lf 11142112669538808283150)) (lf 130306960629957) (lf 8657969261)) (node (node (lf 86321931657363) (lf 810734801861902366) (lf 86321931657363) (lf 86321931657363)) (node (lf 65424633159703) (lf 8560027923010472411158) (lf 65424633159703) (lf 65424633159703)) (lf 122610110881991) (lf 3547567)) (node (node (lf 119307280507029) (lf 112162400469046) (lf 119307280507029) (lf 119307280507029)) (node (lf 4094074925) (lf 7231871364596804927524) (lf 4094074925) (lf 4094074925)) (lf 6376054863) (lf 3260741))) (node (node (node (lf 4630618117) (lf 918823944785068062) (lf 4630618117) (lf 4630618117)) (node (lf 101716168335525) (lf 17181139072) (lf 101716168335525) (lf 101716168335525)) (lf 57729259987013) (lf 13282160193960349040712)) (node (node (lf 95118293049483) (lf 15033720928) (lf 95118293049483) (lf 95118293049483)) (node (lf 12953428137) (lf 108861181181966) (lf 12953428137) (lf 12953428137)) (lf 794703) (lf 134706483601589)) (node (node (lf 7822230220957885309074) (lf 7527091329569755938856) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 9076653869361651925142) (lf 140748495257636) (lf 9076653869361651925142) (lf 9076653869361651925142)) (lf 12691792317210438565960) (lf 3473693)) (node (node (lf 1286299) (lf 963880277192065096) (lf 1286299) (lf 1286299)) (node (lf 1564735) (lf 7969876235535350530084) (lf 1564735) (lf 1564735)) (lf 140752589652184) (lf 3408215))) (node (node (node (lf 4764803079) (lf 1135001675037114412) (lf 4764803079) (lf 4764803079)) (node (lf 15637749897) (lf 81372987424776) (lf 15637749897) (lf 15637749897)) (lf 7047028745) (lf 16040960235)) (node (node (lf 43433863536651) (lf 900803493592891416) (lf 43433863536651) (lf 43433863536651)) (node (lf 64324987412501) (lf 6051207677487115059220) (lf 64324987412501) (lf 64324987412501)) (lf 14430134419) (lf 2072701)) (node (node (lf 87421443301511) (lf 11275206696) (lf 87421443301511) (lf 87421443301511)) (node (lf 101717107875993) (lf 130854232637496) (lf 101717107875993) (lf 101717107875993)) (lf 761883) (lf 3211559)) (node (node (lf 105014031999119) (lf 1135030259721961550) (lf 105014031999119) (lf 105014031999119)) (node (lf 1441187619047702584) (lf 9003074047650059616292) (lf 1441187619047702584) (lf 1441187619047702584)) (lf 1990891) (lf 3178857))) (node (node (node (lf 13356032135) (lf 918839888039215168) (lf 13356032135) (lf 13356032135)) (node (lf 11068532857727317475340) (lf 6789140484234552836104) (lf 11068532857727317475340) (lf 11068532857727317475340)) (lf 1044953874296242312) (lf 1135037413930598604)) (node (node (lf 1543675923) (lf 864776897878818844) (lf 1543675923) (lf 1543675923)) (node (lf 134702859460773) (lf 9076536755975767752724) (lf 134702859460773) (lf 134702859460773)) (lf 9003002018649834406084) (lf 70926889525313)) (node (node (lf 1253401) (lf 9298167915131978907694) (lf 1253401) (lf 1253401)) (node (lf 417835) (lf 127557845188696) (lf 417835) (lf 417835)) (lf 6241820749) (lf 3178809)) (node (node (lf 88255274378863047984037892) (lf 10402988040) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 1614019) (lf 8560262135479863541828) (lf 1614019) (lf 1614019)) (lf 15906709733) (lf 3449251)))) (node (node (node (node (lf 1204363) (lf 774708756574732316) (lf 1204363) (lf 1204363)) (node (lf 1384489) (lf 11007123492) (lf 1384489) (lf 1384489)) (lf 98531217785703672605851654) (lf 16040927463)) (node (node (lf 1006739467) (lf 13087146062) (lf 1006739467) (lf 1006739467)) (node (lf 16040452267) (lf 140746884644876) (lf 16040452267) (lf 16040452267)) (lf 990904631520952460) (lf 7852679219)) (node (node (lf 117108525670547) (lf 112160789856286) (lf 117108525670547) (lf 117108525670547)) (node (lf 135802102669491) (lf 9076536757075279380502) (lf 135802102669491) (lf 135802102669491)) (lf 9076798002144061571270) (lf 3326217)) (node (node (lf 101715094446217) (lf 12214730806) (lf 101715094446217) (lf 101715094446217)) (node (lf 8389107757) (lf 8707610890496253411364) (lf 8389107757) (lf 8389107757)) (lf 1843423) (lf 3211591))) (node (node (node (lf 9463472261) (lf 89620801781790) (lf 9463472261) (lf 9463472261)) (node (lf 11342766217) (lf 1044925283906158628) (lf 11342766217) (lf 11342766217)) (lf 4899528713) (lf 13282160193960348811304)) (node (node (lf 112710479093893) (lf 917571) (lf 112710479093893) (lf 112710479093893)) (node (lf 12886327464) (lf 134149948997646) (lf 12886327464) (lf 12886327464)) (lf 794701) (lf 1135041812513849524)) (node (node (lf 1237015) (lf 900812289685913640) (lf 1237015) (lf 1237015)) (node (lf 1515577) (lf 118758396592166) (lf 1515577) (lf 1515577)) (lf 12691792317210304249880) (lf 3408159)) (node (node (lf 10478164998020038606868) (lf 13422690376) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 4228309039) (lf 9445615761434799013924) (lf 4228309039) (lf 4228309039)) (lf 942183) (lf 3211609))) (node (node (node (lf 2617434119) (lf 1008901984982138926) (lf 2617434119) (lf 2617434119)) (node (lf 90068884478223274941366282) (lf 90169080578056) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (lf 110514274869385) (lf 68727060930667)) (node (node (lf 783713206178758790) (lf 116558433779736) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 64324987297813) (lf 108861583835156) (lf 64324987297813) (lf 64324987297813)) (lf 64327403610181) (lf 141304224719085)) (node (node (lf 118207768879239) (lf 8265060173910305767468) (lf 118207768879239) (lf 118207768879239)) (node (lf 106115288604825) (lf 108864805060676) (lf 106115288604825) (lf 106115288604825)) (lf 1810643) (lf 3326247)) (node (node (lf 999903581552459926) (lf 123159530176596) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 1441222253865320504) (lf 8560118003799113007142) (lf 1441222253865320504) (lf 1441222253865320504)) (lf 8929278100447367282850) (lf 3309929))) (node (node (node (lf 4899282953) (lf 105564055928896) (lf 4899282953) (lf 4899282953)) (node (lf 15906218155) (lf 7305739390291907379208) (lf 15906218155) (lf 15906218155)) (lf 15772262603) (lf 9298226494919463764140)) (node (node (lf 12013723795) (lf 112160655638556) (lf 12013723795) (lf 12013723795)) (node (lf 9002857885867424759956) (lf 8560181044298291658772) (lf 9002857885867424759956) (lf 9002857885867424759956)) (lf 9003002018649834291348) (lf 141304224555201)) (node (node (lf 31337759301641) (lf 8265006135112823734324) (lf 31337759301641) (lf 31337759301641)) (node (lf 1548459) (lf 135254426697816) (lf 1548459) (lf 1548459)) (lf 6241755165) (lf 3391803)) (node (node (lf 8412526040113757855906) (lf 882790748243132424) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 55531042086981) (lf 8707908156658962727000) (lf 55531042086981) (lf 55531042086981)) (lf 16443613413) (lf 3391869)))) (node (node (node (node (lf 7158066364012550996100) (lf 864776894858919964) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 31338833174537) (lf 13154607172) (lf 31338833174537) (lf 31338833174537)) (lf 1035945575462789314) (lf 16577847527)) (node (node (lf 13624254603) (lf 963886874261880899) (lf 13624254603) (lf 13624254603)) (node (lf 12819226767) (lf 7969732107153134878732) (lf 12819226767) (lf 12819226767)) (lf 7449731143) (lf 16577880275)) (node (node (lf 117108525703317) (lf 117658348077086) (lf 117108525703317) (lf 117108525703317)) (node (lf 101717107859607) (lf 107763145932836) (lf 101717107859607) (lf 101717107859607)) (lf 9076798002144061472918) (lf 3277077)) (node (node (lf 828746454143238280) (lf 1008911876090347584) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 12953559197) (lf 7305739405685070168100) (lf 12953559197) (lf 12953559197)) (lf 1826975) (lf 3342663))) (node (node (node (lf 10000375941) (lf 1134993975838007326) (lf 10000375941) (lf 10000375941)) (node (lf 12416524453) (lf 891820488761327684) (lf 12416524453) (lf 12416524453)) (lf 5973286981) (lf 128108541542568)) (node (node (lf 918828891447050372) (lf 86871619387416) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 12282405043) (lf 6789140487533087719438) (lf 12282405043) (lf 12282405043)) (lf 925793) (lf 2023543)) (node (node (lf 47830836371475) (lf 112161460944936) (lf 47830836371475) (lf 47830836371475)) (node (lf 35737953542169) (lf 134151559610406) (lf 35737953542169) (lf 35737953542169)) (lf 123709622509721) (lf 3522847)) (node (node (lf 846763051944411276) (lf 116561923440716) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 1581247) (lf 9002902910864219226148) (lf 1581247) (lf 1581247)) (lf 1925349) (lf 3359067))) (node (node (node (lf 10134560903) (lf 954862087988478004) (lf 10134560903) (lf 10134560903)) (node (lf 15772016811) (lf 108860778528776) (lf 15772016811) (lf 15772016811)) (lf 128107668906181) (lf 68726792233005)) (node (node (lf 95668115988614) (lf 86871887822876) (lf 95668115988614) (lf 95668115988614)) (node (lf 99517816152213) (lf 134150351650836) (lf 99517816152213) (lf 99517816152213)) (lf 102762089264516544363790356) (lf 17249001663)) (node (node (lf 100615985488007) (lf 116559775957036) (lf 100615985488007) (lf 100615985488007)) (node (lf 833265998702641304) (lf 130855037943876) (lf 833265998702641304) (lf 833265998702641304)) (lf 1827019) (lf 3408175)) (node (node (lf 352291) (lf 15033303136) (lf 352291) (lf 352291)) (node (lf 12953559225) (lf 8560262118987189125158) (lf 12953559225) (lf 12953559225)) (lf 7047258181) (lf 3162479))) (node (node (node (lf 110512261111943) (lf 1135012667535679552) (lf 110512261111943) (lf 110512261111943)) (node (lf 12684992653) (lf 7969885227341442498568) (lf 12684992653) (lf 12684992653)) (lf 1679437) (lf 110620845065368920025317422)) (node (node (lf 29139004497941) (lf 116558702215196) (lf 29139004497941) (lf 29139004497941)) (node (lf 1499191) (lf 127553416003606) (lf 1499191) (lf 1499191)) (lf 65426915254343) (lf 3195139)) (node (node (lf 48929945329673) (lf 1008905279020580916) (lf 48929945329673) (lf 48929945329673)) (node (lf 1564827) (lf 134156257230956) (lf 1564827) (lf 1564827)) (lf 16980386013) (lf 3408193)) (node (node (lf 1368103) (lf 1107970729612066824) (lf 1368103) (lf 1368103)) (lf 97926681115941660810297348) (lf 16443547813) (lf 3506557))))))
set_option maxRecDepth 524288 in
private def p19913 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x31a614d8c688b97172c2e6801e9a330a1c06d4ce587d20c3c6728d0b19ef33dc3ce47cd8926102a193c5f31a310c961928327070916ee3f987cd0b7534860f282129a3f186c22a8d1d8be6190a655c6131955346e1e483849a33115431e4d178642084a68ac3e700520ffa689c64f0d05344630b86829a1b18742f78d0c9a130fbc684469b8d361b5c3594c9f8e561cda3c5cc9f0f15343e014851e9a13011c6844d0d847218fa685c1dd0c2a0812682c1e51a09342622f840c9a0f1e7467b82029a0b08e4109461187d2184427f84189a07067412580909a030f2c2cf81d699ff1f5c31a4cd9860a0b546428cd899fb001c00a85fd09ca103267dc60b060a336464e8cf299f330dc3cb4cf78f8e1d5267ac281092602fa679c5db0c6933c631a831d99261f3a13fc27f03760c72677c67119db173c359451f87ce17a426b83fe8a3b14742ae851e8d7701bc35d4ceb89b20ffa674c5fd09ca32623c2c3ef0f09339e1878cd899cb1844282841899c7330c02787d719c301e438ac7c70e290cce0c9805f011d0cc6198837b0665337e01b8cb299bb17c43214c8983b6322266dc6b305861ada66cc1dd19a1335e0ee83070442081464e863699ab144c2124cd3800e0592650c1dd043e080c650807899a3182c02b8204883f0fc420f4ccf83ba03bc0b98305040a05143a9c7530e471f8c39142fd84a2119404842f985fa0dd417c4ccd8af6332e2ca85a6986b01bc61a45118a22107a664c3c50dc92b4e01b8089001e02fa0b5c16b15a605fc5a4416b82fa060c56c416782d600440b34cc783c601040fa4c0981e604aa3f2c6a911fd1af62bd85430b4d1ade35e85c10d6d19e600b80b1181119d633c85bf0ce91d763f2875c998b165c2d34cc38c1218d2660c60103f90c7604e80ba862f0c7418b8384997f0f041954cbd81e6059265dc5f9092619e24dcc4b1097e12e44dc47d98ef61f6265cc5f90ffd07be0ed802d04d607ba65bc09d01b532d604e80d69967027405f45af87de15ec2be840e8b5b16bc2aa85ac8edb1fbc3b641c5835e0712658c5990b4d02f604e80bc8fcf1fcc3f34caf813a0362656c1e704b6007a655c307040932a61438682994f004c2eb4ca58c2a105e1f4841699470fa402d84188fd31f8c3f44ca181be1c423a1c743193f1fcc3894c9d81be1f3a64dc7950fe21c423d4c7ef0f5132661f78461007a103264bc6170c7d32561c583d287fb0f9c1fe4c938fe21e52648c55b0ace125a647c1db03dd323602f808a8da31b341c986d099170f9c2ef844107f9322616885e1006207c2643c5df088a18d2642c3450e9a1fc43b746b18d621b62641c0f30259030e2cf83cb0dcd03060608009018505461e181509903166c36486e498ff06ac1dc8139039531f60d583bb01a20732630c3b318c10e5e1cb865f0da9075e0d881d698f70efc2cb86f50dca187c1d0857f0db6193c09a4c798b2e1bd463bc3bf0dcd31d6284870b0e7109162c486da826b1b6436d869b0bee175a097c12f001604d2049c1e3007617fc174824503f502460498007012131ce02f809098e3011c2044701802e00442ce80d88dff001438086fe8ca3194423e442780da109a393c7ef0e4d109e1f885150c4a109a637c3c90dd131b62f9840698d717840f74c6983ca187411c821098cf17c431f4c65858e0e12631c2bf065931861c683d485df17f4024827905de07f262fcc510ee131763f887ce8ee71f8c3b94c5b87de078c024801e98b31154625448f8bf2123c2074c5798ae18d238ec7f30e391f7e3f887de98af31443e84c558c0201242054c538f6e31463f98742989f13e42994c4d8d361b2a625c61b1889312607a83848e97011417881308e131c243a540a5836a029214cc29905260e123dcc7e30f71311e05180d888430fc42104c4587e2108a35dc3f118890b8617085ff0d3a1aea622c6290845310e31382128e63160439841278752070a08bc127022e007a0e1c587038531063128c3f87e2109a61ec3f10c52109a619c1af186508560f2862904291c7e3f1871e8fbb1fac3ee4c3b8d361aca61cc57d092d30de3f9878a986b18a410947ad90061eb23adc7f90eb51c2e38587b0984f06bc6134c338b160e7c0e247918f221f1c3a44c318f161fcc3db40b98b1602e2617c1530349309e2c68c26985b18d4615c78b0fe61f42614c1b1036a0362613c3ad03891ffe32786708ecf1d9c3f787fa8c8f186431e46458c8a16f4323470d8e1a1ffa60ac3951829309605b81c49847079c0f48384984311e42b44c078d9a301a60fc77f0e571fe43954c1d981a0f4260dc3f307ea15a260cc4c30a11305e32d8b4c982b15e432d86d498270afc608c25907460e12607c1a90af206da606c7f70efd302e1d2811d07ad30260e281c1074a04c2603c5790da5301609181a682a306c40a881d69807093415b47cb8be218f23c2c5fd0819037e3f8874c81bb037400780de8e1f1c3c3c246fd8dfa1f2c2dd4c0180f605540d247618fca1d825ffc0f3003d07660d881d8898f131c27947f78ff21fda3e4c1ab076a0f540e687838efa1cd640187348e7b1f2439e40b9835e02e4398c3a903891c661c581a907aa02a43c181b90e1b1c3439843d98e561fe438c41c3835e047c0e143d7835e070a1b1c3d906c60f5a5fec087034d129e4e284a713a12fee19e83b107ad) (ReplayFast.packedGroup 6 0x35ae24183fc919f233c01b8a8b955603945454d6381ca2a726a8cc2b19cd233e02f808d119e35426a9cce70bbe00cc3e88c3707fd35461258b1c9a971cd40e54d3b8c12105a673c5df0c65335e563843515853096562844b158d2ee6644893799ee3302467c8cf00be352a467c05f0842233c1998bb916462aac5908b25094226bc49b84ff04422cb41948b1a919f017c66b88ce9363120c64548cf99ce017c2108b2315562c842508c25135e233c0c0852715a2345c4d84ce780be10846984c7b99ce3222612cc25042e05bc0c58b2315562c945908ad100aa18242b68417163e324c63d87cf097e18da612c05f084a354c650862115562c9458d8b2d1652014c6124d31964a10d45904d2b964610cc5904d1781e632f40b483c31a0f16640ec4c2d890600bc2ef8c2d191533ee2c081c09593128424f8ac899af064c0454bb999ae2ee421a8bc299cf1e7c3ab820299cb0a74671c623042130963448c2499af112c2198bba994318a42124c858c36109263dc609082e1e6c64987b90f9e14dc66184d30bb21032635c1751a551ef60ba87bc842708d41094c258c16335a60ac04d1941200e21e8ce28ff3182c6b1460d8c1a341a172c60d05c91fc60268c848fd7016c69847e3844233ea3e3c0371ad51f1602e8d6a8f8710e468b47c18c2e35422dac0570b691efe02d8ce48f77016c69d47a383b631aa1cbc6cd072d06de63d8c78835306a40db41c9835607220e6c1ab03991e862c58c2483e3076c0f841b9835206e21fcc3e707f10fee1f383fa88030f9c20041cb8356072a103c1dd040d08060ee820088330fa420c420383ba080a3c3c6cd18291b4e36686d2882b0fa420a441b87d2106a36ac6cd0da91dee2228ce681e31e1c078473f8f0e1cfa399c7870e651c5e3bd87168e0f1f1c383479d8f8e1eea3bbc7c70f391c163fc870486e31fe41b8471b90061c6a3b4c8030ed10af63f182bc88eb1fac23a47658fd61e8a37dc7f10df5154e3e285528eb31f0c2a9471b8f7e154a382c7c10aa511d63d0847486e31ddc1b842bd8eca0af212bc75904ad03c638d80f0800b1c1400247038e06001237dc6fb00091c1e383800499df1b5c2fb8cee9acb185402d84a1082d34be0d78d2e9aab188420f4d3d80aa34f2685c5811961333629c8ccc9983016c6854ca583c633020f7c5e703dd322602d8ca48ca30fcc3284c7d8b2631f2638c227191131b61f78c7085df078c177448f87de123a398c3ef18d913460d7873081f706cc07d426383ce098a108c1e50421083e0f2820e88fb0fcc23e41bf835e06fa0e0c1af038107f60f181fc83f7078c0fd41f783c607da0fcc1e303f108360f2820c88130fbc204440f87de103a212c3f108490b260f482c887eb0fd426841f583c607d20eac1b103a9074e0d881d2980f0e64603440b87de102a203c3ef080d0ca603583289aa718946a94c6980ce31a2640c3c519010856037821498ab0fbc62a4ceb87020df41964c73846e31ca3bcc149003d1c7611b808c8adb11146b242058c160774621820489fb1f4438e810a89f701840f2823705360842186c51f186214da185c39106160c341b887790f0e1f14299853709fa13ec2b6855299a31a14317475380ae07746aa875319a1339e0198cea988b188462246078c0e310c6734c5d8c9e19ba3a6c6090e9a317466147cd8bf21f32609c3c1182535ce16581309a53018411d86268eaf1dec3ab4795844234a23a6c1dd07d21d343ca820508320bfc27c81689ae311e424d4d6f862a0e126b6c237011135ae1258088993b32743194d69807a11841994d6780be05a400580889acb00cc6438c2b19d533661108cd88f63154c3d885089ac708846558c43993a18d2194c1e50652310a18ec31d0c651c963928144842707941098211062a0a6233cc58b0cf1189e0f286268a23189428847a78ff21e9a675c3e70bbe33aa61ac23518691f6602686350fb2356a6acc3e91ab132ee1408cba987b01bc61e43ff87ce0ffa6b0c5dd0c69357e0ee82049a5307743058d289a0f077469e828d1a0d1a6e2fb869a9abb16cc3194c3583ca30d26adc02502fe01e26acc50108311fbe2a987b18f621fbc3e14c35863e30d268bc5dd1985189e3138d168fb31f6438b4d578f1601e26aac0ef02ea05126a3c1971a8d33560368cd49aa70fc403685150849333e02b8cce8b07160c2794d51849e19023f9c61b08470fc4031842285fb067417e47db8fe61f6a6a7c5e909ba1ab2642c21f060e321465547e18fd61f826a6c01701c1352e127808c9a9306646a3c039011d34262f98d089a8b165c2d54d0989ce34223bac8030eea0dc2193c61b064d350e077817509b200cc0854d418b8e18fa69fc3a305f534c62808d309a7b183425284169a630fa410f8d30828f03240a34d318c2a34c469dc3051a1534e60cc803901151ed63ca87f10f6a14ca69bc3f10c3611742114d3583ca30d227bc18b011d13d627a855709ed349e02d8d268f7b03bc26c81450a661c96392877b0f7934ce2f88c96881b0fbc2064d3199ee1062697c587038134b630c863e9a3b187411e84631a3934ae01984d901de0ffc0a287890e431fc439045b58b6a16c4694c30504091f361f780430f990b96252867e85bb0b9416e83849a4f184467b8cab83ba32aa692c64b0cc5348e077814499ab186c1f8845919a9)) (q (ReplayFast.packedGroup 6 0x41e254842900a62c8458e8d650442324c3068d270f9e2ca459686370d221b74597409996360264555409b80ae1e5204cc4a908b6181c59180630ea2026404d40c787c62cba04dc7c7151502662548191032e2c940b784290c160f9c02981dd15f2286450a8ad100661dec26c80ef0f121e3c37d80df0e3e1ee404d8099018e350c083830b040d1d462548457163d18e601b80888c0f2c9430382211639181e254845700c6116c21486390c0e1f1c3a88bc3175e2a7c3058c2c8ea3018c3e38b1f164a014c031860b190e1f443e78c3701be26c4101828d154218863108c3e8c0f12a422b806308b610a40c881970ea22f0c5d78b0d0c0e31045e2475180a610a4620875117622f2c5878aa915d60c3c3de47518c161d442ef856d040a2b3c1878aee8ea32c245da8ae7061e140c3a946398952116c59184a90852115c22d807f0ea2018c6208639162e0cc43df8b9d17562e8c303c5df0c0d1efe6ba817b118118e603186390f7e345c4a288c30a4e250a3dfc8cf118518e602984a3179230fc312862117aa2ecc31c8ba68ea312a4031807f1882014c22b84290ea22eac5e58bb50c1630942b68d7503162bba3a8c45708521d4458b8331061e140c49847518c26014c22b845b0852062c4bf8307163e3094592407f849e2c943a8824b042e12a4214807f157a2afc02b860b0f2a0c143aa8777040a10a42ee85df15962b046748457158a3564561407f8ea212a458d824b0f7e1fe41258b9d0bbe182c03f8217085218d430387cf1756324c6b28c41173d1fe63058051010e085c2148795060a1d5406f87770f9e35943fc8a8908b630945d647f9826e05ec64387f906622ed428188ca951330945d747f98c6a18dc2ef86890d222eda3dfc0510496085c214845708c21fe45cf8ba109421efc6b2860d17722eac6498ba705fe187c3e787c3189a2ea23fcc60b00a21e5418287550eee359454e8d628ea32aac1258217095210a43fc8b0f160a2c1c3058ae5161612846b28bb90ea2324c6ba87cf15122c445848ce70d222e3a588c42908c22c343e1863719e62c543488b1116321b5c65d4a8981ca2a225c7c6dd16312b96125807f0852115c6208b168ff3092c254807f010e021410b842915161fe45c98ae517762e545d883e9094201546b281dd135e2ee43cb879f05fe1d5c0b4820301da03cc575803317792b9610b8ae517222e3c250805515d3182420b85df19e12b9610b89af15d22e7c5ce84a11aca177c5dc879719260bfc61b87cf02d2339c00b80f30d1a2b945d2803305022f02574c053042e2ba40b482ff1736357a574c053042e03b40798b9b040632ac5744bc187fa11fc05f4bbf8796167c0ec4ae9851a014c0ee821715d2359464987cf0c6a18dc2ef8691176a2ede5d986dd176d2ba610b8bad15d20f9c2ef80330c6a1f445dec0c70dfd2e6e3aa80df0eee1f3c6b28bad1733177c31a4b938ff22a2c2548b25049601fc0438085042e10a45c98b9f171a12843048d651772324c17f87cf02d2005c67a8cf317492e4e230821708522ef45c88b9309420154304841719261f3c3e1863719e62e643488b9719761b5c5cd4bbd935e01fc043821708522a7417f8bbd02d12a7602982051abe2a742ee875501be1ddc3e78d650c6e2efc3488cbb0dae2f025dec053010a085c214801719ea2a741838b211aca183464987cf0c6e33cc3488bd1179a1b745e94a9d80a608146af85db0eaa2ef43bb8d648ff3092c254807f010e085c214845b08ae1fe45c68ba3173a014c2ef8a9d01e605a417f8204953b2e8c305897e8ff3085c3fc8b24953715f424a47f99636014c54d8baf0bbe1fe42138bc49537182c0298b1f0bbe30942b687f905fe05a4079842715dd2a6654e8a99153635942ef8c930f9e330a5e4c4a3187e18845e44c258bbe0812589c2ff02d1233e5688b1d03022c8a254c4a9012208dc4674ac7823203ea4d8c02f13612a962f483fe919f2aac25480911af62a94467824b042e2be459084a11636309458e4aa99786140c5e54751961e2c145898053051a1a24101875101be1f843e78d5d0cfd2a962548091049e34c24d7c60b0c2a2eea25dc6190c8512a64d78d851af6233c25d8a8b006e1c745548abd02de2b0c0cc8aa5033a2afc2548d87158d12a630a805904421e5466c8c250e9e037c5658c370f9e33a4560803319ce12a46454d85935e35ec25d8a8b119e36146c3c24f0c89361601b8d850e3b018438e4d85833a2c842508af9163a2c9458d830504422ee26bec39f07ad335e1de81d2935f2aac6bd84bb119e2be459189af164130961828bb8959335f4590497f973a2b945d1856d174112ee25d8d7b163e10ac59044bb951600dc467897f1552309466b8ac30be610cc2068ac50a8a06640ce8ce9154a2afc56582f905aa360c56484ba9b0717cc3e04c2582de018c6428ca1184a2b1c55e8199033a33a45528abf19b22b2a695c23d00c202324bfcd7b12fe0664695497f9af62a2c01b8d83033a33a417c8d310be610342a28b2115a22c7459584a105aa12ee25d897e9a6335ec6984d839af634aa6c0c55f0b4d35fe11b806119c926be2508501135d2c5e5878b0716122c5c58285df00a61fe231cc5df0ff118de31c85b10c6d35f6591850115f11e1627687849af7018c2104d7980c632126bbc479014935d61828307162d) (ReplayFast.packedGroup 6 0xfd26acc39b07c91d8e37a8d448e7b0a4439e8762985b15ec6164d51875a1b6a1cbc575072d35361d681c29a631ea42704d29841632fa693c3930d521b4a671c57f0756165c37883c50db61b94373866b19c507ce0f982f29a3317e42064d17981a1b5267cc58119f133fe2cb86f10b5133e626883d7007e02bc087801e85b30e4c16c86d299e317f42054ce78c46083a671c61f026932ee26580fa99571ccc3d54c8d8bf607ea645c39d0de6317e613858d05021b6a62bc5950a7e16a224dcd8109350bde09182f6984b17046124c4d8b320542620c0ff03511d9e64f81a885b31d9c16c412982520f5a616c5950a7216a2211c625084530962e7866e982716040e24c0380da10825ffc04d0876185403c8c9b08312f560c58cbc97a717d45e8c03b03f12f3e5e6845d02b2023a5e6c45d1af11d7e58a82d30fa50c0e181875e979701945ff4bc98c2a080a07ac0f5059113a6274874a8c1b01946a6816c876f182c026860d1abe0aec1db875f86e21d7c1484baf896212e45d74bc58b2e1b925e0c06918892ef66ab851e954b137455242a580ce0a925ddc71517731f5c5dbc60b0c692ed63058c869767173c35c4491808612442054bb1804a111c54f4baf87fa2eae67c8c888a1f180428742478bea091c64b4b2b808a2caa37dc5ed0df52ea62ce81d8974f00fc1f784ed003e103c0588132951718040248a8a974301142ff82f103f52e7e012817d1005194604f8650973b00a403c4b9b85360aca5c9c51308a632825c7c23f05d207ea287c04908191436287850d0ad1042e08581f095331c5467f431d8c0a1a2424f831c8f0b011c3c2423384662a62582c5f316092cae12385f516530b9c0fd4b1980de316258ac2d316292c5e2f683fc962b17ac0f84b138bda35aa588c4290c891f4e62f834482171f4c0854b0d8c1e080a496c331060a24b2585c61b08b2190a584cb07042616f40fd81f905b609d414c838506320832583c27905c607d2582c45508152be6314821095df09d41c2429f853e0f6c6014aed80c2023a575c19319190c7618e841695d30ff4615863295cf017404e852295cb00cc16881f095a7119401d824906652b4602b83051abd2b3e2ff81fa9597230c3e84ac58aaa146a561c14d01f52b06124803b00c22a6255fc5f503f12af62ae85a6955300d42f68a9f05a22a863c9870903e12a7e26c83fe953b17b4647879107fd2a6630e85f51517348410881fb182607e2544c60103f5286630081f8942b09ec0fc49af82ea25fe19285010f69251602f81910111250e01d81f49263182c467cc710bc2315a465c0611ad9230e62881f09183018c69b47d38e3e1d1a3cac03d08c6023208ec11d074a162c1eb4765806a178431987d1186e31441fe8c8f08fe099466f47538bc218d237dc03507fe07c42698d728c1b182c1118202893b01341118d5a893312642ac849c8a5f037c2918cc1002e2c4a0a3c033028d148e30a805b01be346410142a5854a338a260cd51136112a630487d10f9e30dc6498c8b0956105a03fc07f15550c9602c8d5884bf097c2eb429399f234f203fc32505260154250807f095201842148b2308ca11845928b1f0c122ba42ef8417042e324c3e78ce50c5e1a2459444b789da103a192c293082212a4290832500fe128411b806108522a2c6728639165205bc69e86fb15a2062c3064325864a12a458f846316490c96290829300aa1284208807f00c212a4214862b0c12119c20b803d0f36324c3dc87cf0c0e0c9425b8d29151602245938b2d092605bc0cb84ff0ea614ca25bc6090942015420b8c930f9e181c3cd87b9007a14840308a8b01122c9c2498281018205bc2fc840f023e134c0d18533065213fc59643fb8b8e19ba192c23700fd0a4e25482931642116c591429380fe01842548429046e2a2c50b8b2119ca18e422e84570c5234d4594816f164a2c7c10882ff0c0a128c34485df050e0a4c31787d10f9e1f4c3ea8c370fbe1d943dc877b0cfe2b44325818b164e2be4140805107f6130429a847f0a06030459681bb06490fee25b85df0fa21f3c61b872119160fe400185230289041e615862e818f185c18540998902322a03fcaab1636026403f8107018d051e26c83fa820f12a42328b23095210a46b2879b0f72041c0a3845d08ca2a2c01b86390022017c57c8ac90f2a14d4297817b02ea134c26b8b1d15a204c41758b2a8f2b12fc4ee472385022b4a0a3c42908ba1194591816f1aca1e7c3ab879b0e46185402986fb15a2065c0c58b1d15f22b2418281468df71e6c3dc8797186e00cc26c8537096e0fea185c5ef0c7d041e2318b1e818f12a404c845d164102665558107013201fc25486fb08ce2c6c21489af1642359464987cf06162a2c5928b1f0c0e177c593862f05021a4406382b8861735943cf8757135e23045928b1d00a60c2c3ca8b089183017c0c9863915151fe61f182b68f7f0f8c15c430b8bbe088431a87d10f9e30dc18589b100be064c31c8a988df71184591410795562c6c25480990a42119c03f89af020e2c9437d84a9085200f454580891642003c6b28cf519262c9c3e786068ea7134c20785f90bfa2bb426d8bce8df7064437d84a116411d462ee862e8df71484306cac91395041e0838b24828f051c10346078bb61a3431741078132041a185c05301be324c3ca8d651615))) (q (q (ReplayFast.packedGroup 6 0x317a589c39118812c1e1108bb4893b114424e4ae5805a2c4a54ec03515392a7e0198a9e835b010c67a40f1835a03c215ec1e10579095e0ef825688eb0fac23a4aa582e633624fec39913f92a8601a8b169493016c5e44a478ae2349a51fc4471a1d28f60198aa49477017c5ea41298b0e04a251cc57f19fd28de11f8b068a2301b45c943f187e2144213fc03f04fd28ce1de8d068da3307436847a1835e1e82518c39f038507f62fd81fc896f17f425b4a1980922862512c58d1b15287e1248bd2943701bc6504a1780923292509c3d7038a027408b4a118ae204041cc81a8941f082465f4a0d8b2e3322505c573072927ee2bb89fa940f0ea467c4a0598ea072a501c5910276072a4ffc59f07961b922a9c4730ade154a4fec579037119b6336824493f702ac0dc436f8796074a147c36f07620f3c180828e850700ec1208d6283fb010414181fc93f300a42ef88030c12177c66180290fa21f3c61b8c9307fe149420c49f5804e178440146fb986e314437d44b7808e12da4f9c5db19a11fce23187f293e3017c079818b02d127b61928cf715a127ae09d813d1225279e50180e314111efe16b81f08f7b016c18e47b5893e32223c8cc9d04051d2618282048acb17b42b246d98bda00d436c44bb80b612ea2b2c0350ac91b6655282d71541189e30a805b01be32a410145cb806a17b46474015802a329a2b2c3fd0f22323a2b0c38302fa33843a444bb8c2a31ea1c1c5ed15c905163a0872102890dfe2ef83fc864701042b241eb944e0c8c0f543798092358a191c5ef042e15841bf8d2d018e1ba20f5ca2706f212ec10b81b303620e0c2e581eb0bf6358c13e80451b2a001c01081f70596189c36c87b513f627e44f589fd0bbe111454f84d90f1e1c7c3dc87e91a86353c4f6869513fe0c8c0b1816d02de313a36cca250446286a313ca270b96085c1c18d63000e15841bf862719ca1ba22e5c5cb097627ba2e5c4bb14421b643de800700ce282c07185cb140d1ef625d8a210f7a039c50546d98452285a1c1c4bb07061b645088a3a8db327d450989fa870712ec4f382171ac609f40208b9b13de1b641c180e3140d0e0e11580e314090de625d82170ace156c1bc83830bf6358c13e80410092125c51989e714921efa4f3ca1f13f627cc11089f48f7f0e0c10b8d63008212ec4f346d9941e08ac506438386f212ec10b83830f7e27d450986d913f51efe10b84bb06f20e0c3df86d914751efe10b84bb06f20e0c50886d98bde36221c1ca3113e227cc10c89f486f312ec10b8379146e0e0c1408a4713dd0e0e2f780c70c7e1874322845f070606bc1bf81b5036228cc1598c91054e02ec0038cae86f3085c2b383790ab617ec6b1827d0082365402484970f7e1b6433a4a37947a27ba2e5c1af036a172a519cd411851288651b8a2113f50cd636483349417283c1148a0a9447188c14e8d12943f287c5114a319466089410f8a30946728e410d8a32947b285c1148a24947728f41148a32942308ac5084a37947e28ec10d8a36947f088c1148a30944728f41118a38944327cc10e89f0943f08ac10f8a3a9427089c11589f0942327ec1128a36940305640d147bd836a06c414d80d68c23062c04445cb850202ea2b2c5fb050607e225dc5650976343450d44bb8976287410b82191b4d159625d8217143a28941138da68977085c2b08565140205bc0cb819d032212ec6d481e50c4e365c28d8d0d0b96328451f8a131442288c5088a1f1456016430845cb83ca365c0c8819d032e06cc0da84290106172c00f8d2107e20bfc5098a211422016450f8a230a021ef26d4c4bb1402085c6d485ef0c8a020c2e5863e8977280410b807d00c212ec6d4c2171b52369e6d38a16897717bc06384bb06fe15843744da78076358a614c5ef0ce528065008007006e280c6148dac9403085c04482170f8a01846d3838306fe36ac06382a705660a045004dad81ca28226d5ca171b53286c10e8a249b4f085c6b1c27d1ac51e2e3c58d5a971f17fc5c74da58f120a1c6d2410b8bd60b5c0854da581be080a6d1c5f5048619023a1c74318e1368621884169b3f139435c4d9d85460372524c29b1491366e18f820c97ff151c29f841e95f3176c1118632949306d40d8806701c1291e0748a02948b15e41cc86d494871e0c1e94a019412039450149e980de2be24f3c9e901ca039c4f349e993d203a450047eb88761faa520c1790a022ffa51fca3f148e10bc2228a44947f28fc52184391481291e523842d1491366622b8bc09a23193c6884d97836606d41f7803d003d362630e863e8c2313643084d23808a362220cc04f083128d610f818300f1172e0d981b50b9518c6342863093ef10a431b47b58f6a012401e89f08f6b27dc01d8a348d6313e417f804b02e2348a2c2c585074e1ac2308c4ff0f6a1842545c62900de2a2a6cac2e903ed364e613803f1ae536261788d889b230fbc1f984949b1f0f0c2ce816103ad36362ce815303ad09ce1e1815f03a509be139836704dd0e561ca80a90371362e1d686d89aa316346a84d738b1a35ca66dccdb05e536262ff81fc9b0b047c6974d6d8d9235b26bcc581181535d62bf85970de216aa6b9c3ad07ad34c62ca853f0b4d0e861d086da8ff734c43fd4d6d82b20cba6b5c5970b51358e2fd81f8976717dc5d986729abb15d436a469f8d3e) (ReplayFast.packedGroup 6 0x3362650c61519452cc617f8d20963b1ab42db8ad094272c74598821b14b50c3626b830c8ecf15e41cc87668da30e1c32d86d0898f15ec29c84c687030e8c1c08a1285ef0afc1a682f6993b0e3432d8d170251107e30d841e8ff7291c35487fa93eb08a44fa4679835e19e21a8c34f06a117ae01885ea876f088c1db474d80b61d32297c0650a5d31ae1f38c6a83730e2c0dc4a718a2629c253dca7b08822a0a0dccc1f0371133e08884ce992b0ed45014c7d876a32520e6c0c9039929c603684248927124c53846538652145a130c2610ca50dee1bd837305e930a605083848583132c1604ac3836230a2267c4cf158531060ac8db8880f31542038c6d0bfa0be233bc5f719da19da60dc5f308192b1e1c5838911c50cae1e2832a85830b045634ac385822b0a5ebcc1b16392e8e1c5838d12052e365b78b3704422d22538c5f919411b161d18cda8d4700e4351808e858f0f1436282c6949729c407280e714952a3e031803b011929c654380e9149929be1da8cf6941f015c3a448c58316075a397c8c514de283c10e82290e5d29be462822b04421cba507ca6f04462e32462c8c5141e0864112872e941f2f5c10d8a78918b2e8c5ca821f14e114b6462852d1271278654780e914c1275639a8c7e93830e940d78c2318fa0e123b4cc0d06c514ae0f181e90a551b4e1c68c410da514ae2ea85c51b65149e3078cce8777149c29589d48623003c64e4289877606ac144424587960912144c7350ed21dd40e4828906211d6e1dc875a84df0efc1374961871a379a2b0c0290ac100566f180150bad005e00b8dc08cd302d408d81be81af0024334401b8012001c06c4017802e004406b4015802a006c06b42458362308c12241c18b16046c0e043518296283a137c3511ab107b60f6865b04dd070605b81c08eb71ce43b6875a92af09541c783708eb70aec19d8d94859b2c5c15a426d8eb60dc4166826c8cbb255c4e189630cba27824abc9610cb2255a4b0c9c112c1379e37787c88cdb0eac3364cbf867e32fc5894d899b12323a6f2c339194d378e00c801301ad19ae1e581b1184619ac36d4de1802e004406d49ff86760c4a335c66b13fd375e1cc8dd6858f0b1c19642d98d5215c408182d899ff0e2c67f470d87221c345234667878a199a36ac6ef18c21f243bf854d0da9303e1cc8c0e941f0b145074ddf85460ad26eec5f503f5303e39587f7181e0b546034391872215cc08281a89bb70ec41e94dd9807204aa6ebc9fb0e1a2f4a5eac3b917a909be054826f17912a260248a889bab17c435a4dd3801600440444c1b98362d2a138c38904e137460078007017d373e01b871c9b9b2efc15180c29b97172431f49c18cbe27026bbc25d016235da6e4c3b1079d371e2fa85f105f11ba62cd86e89b8b057c0ad801e99c3298c52c821d14ad19a600380da8b13167c65442458b12091433489fe82530e241ea411d82520e940d7858b023a1e8433c8ce1174d370e1e1832c98530afc614473d84aa1cf2502c5910a4a28126e0c06502c529d66068c0694e712045504a6d877a076239ec67d0e791cbe5398a6d044e29d2137c72f0eba09ba6d6cdad14b62cc41118b4a8c33185c30c4c1f983e0f4a694c5731a5136fe2b9838b1a5304040d44c1b843a2cc20aac1551a5127fe4ff80c30b3e187c60d4dbd8abe02bc05249fb873227ea6ddc399181d28162618a049b730afc1954db7819a2ae26dac1d700ca07626d9c6b305e936c664b863f0c33186437446e3806e022a1ecc63f192e186437140eb93fa0f640754daf9b5e089410f8b1a9b5f296410c8a569b5b36b4110821f14c536b659c822b14b127364e689de9b57089c58d4da980ce01ac5534da7877e0f92690c0611a41368621486349b2f00d45844c419882200260cc5251831365609c83128da70e3436946678d921ba2332c4290c5d16ce33385b30cc90d9e1b383ce9b17054c0d149cd8962273267fccff13f5362664f89fa94171cac5054c1b983604d26b6cb4d169e1a145a54d5d81921f223bcc38b13f5043639a8109876a323a001c10d000604220a7c14f0ef1353e02e808c9a8733fc6074d41834e068c02f808c839b0eec0e646d58fee1b5267ac579073235040d440d581aa33d26a0c70d180d32d665a80071965276e0ec809d195105462cf8150824b276c29289d6822b0454092801e9a4f1acc17c4d0f8f06072267fcc1f07a933e63c183d499ef1e0c0e64cf581a6007a351c111003d0b0e16186a292af196c4ab4c7d8582007a39ecc7d07761cf2670c115003d097e611825f070933660208abe99a307141eb803f196533265e48cbf983e0d8a2e0c5c10b7a1b2a3a2c7dd0e8932a60eb81d900ca036a653c783079d32961d182db15dd3286021840e993b005c0b44c9180c20832647c0cb0b26073263dc59f07961ba2509c2db0509161e2c38a1298eb16440e64c5f8b26032c3e44c4f8efa0f3a620c70f07a930a61e18384942b010450a4129874a04a25eac1430b22072a5e9c6591ab92f262bc8394976b1e1c2bc870d07292ebe1a18362974f0e941eb4b09897a2eba254c42b09512be62fe8ba6845f08bc58449f9885e27e24f6c61513d91ef621a87bc946b182c57c49f3809a28d218ec4350639130622084c08cf3002433c47bf8c0a27ca2f5c5eb0f7d2e6e0278da097270f146b64b178756)) (q (ReplayFast.packedGroup 6 0x15f424d473d8e7a338459c821b1649206e5978b5505a2206a413c84b001a006440e80bb01522a4a40bc8270cb6205a44bc3c90d0521765238c0d112d206e1698cf490170404081881a8677217419d833910152176403833d10b927be0d783ad18450cae0f281e906551f4e1688c7103021f4a2a6c77d0a9a352a4f3ca1d13ce092c4f74a4394de0d8a4ffc8230152213215dc2bb13fd256e1048c628ac712fc257895a89e3290c0e544038af6100c61c85430ac613c22bbc123098d02ae2bb80ab03712b2e36685710e092abe1e38d068dcf0f1c3734a338be230ea363c39f0b02304c51983d68d871b1c361848894671dc44618a3295330e3468b83d48dcb165c37a83bf0dc92a3607e872b1b751b9e2cc8d0707de075a09ac5970afe1b9409a86e6951716046b543918ae604141c84a058276281218fc31f19210c0e66083031491281e041807d003d278630485df085e18ba4e0c5df009a088c5dd8b9c9187027401f83ee8fc7017469c46db8afe16641d683d71826364c68381d7013a0fba09ac61f0db6193c09a46af806218cc6a987d10206230a351c5ed09b237d2311c1711c19180e03484208baf2ae40738a68892f101405b84968b0f188c14e8d6f041d0fbe1f78bca8b070fbc2c3456787de270208ac3ef0229157e1f78dc4829f0fbc0a7411d87de047206ac3ef01a9097e1f7825e8a5b0fbc503411787de045a281c3ef19c513f61f78cac836f0fbc0db413587de04d2244c3ef0bad007e1f7801e88f3110c53942258c1601342f08225004e11e46af848900f20cec5658bb68913178454c44798c1617841128c4285830a0465941199ad2046468f82c114be315424580e9151904661608c5508f2122c2878a890912046462d8e1918aa122c70d44898582157c2878c551bee122c2b385631512160c1748c051c322a2c6d689e10a5a2532160c3ef18aa11dc23c84890916158c28784d315120b2c024860103c62abc3f1808f003e1a8c0b780ed0582133c2c18c030d5e2a345b4850316ce2b5c2eb802b0c0613f430347e380c2017c6f98063166a2bec5b485030fc62d9a557cc55091601243f98a8d011a01745574d6998aa11e4245850f151238746b482c11c2e316a70ec50f18aa11e42458a891c3235641608c5b1c3701a45254e19951a03a452f4e1780c601745468aaf81ca2aba6f9c063168e024c6f94cd98bba33646b04e15831e144c22984e70a9508ce0228232961308b45454249807609223c5c78b176112a630a805b161212a46784e138d2218da708c061046e3522707c03d08113836013804b00f1382e079818b00721bea704c3391bb5108e21185189c0f0aa40464d4f9a9e01fa6cdc5ef0ce108f6030823d1a911e4614d8d9a80a70a340298790990f08ec6434d9180be062c045492f890224ba695c0391a55334e0cb80909957002c6694ca78a0a2d9244bc387067e0f4a370c5970dc1223e2ef8df88ac308942b0488996822e141468ab88ff715c426181030ff51fbe1e181d68ba31fbc60c45c3994e3252270c48309022a4a1f7c4e10b8636446ba83ee8b87170c44b88888b8712e444743ef8ba2170c337857d07dd22ce1da812889c31384459489d876a0e2c1ea44e1895e22721c8c3911956138256ccad515b136be1e58d8c942710c45314495981a291a1f9cdaf14250fbe2e885c307e60fbc24a8497050219c2702c0db177d092612481fa956b1a0c55a4a9195261a2c5484e038dea16b257ec4ff15f938062ca851897530ef45d44dff8aaa0f5a6c8c57d1b2107ce15f83a303e537f62c883b503951ea639687a909bd225e25588969bf71a9407e8cf48803137420047b18892177c3d84d138c3e344a6fcc9b10882041a6b7c3191add1ab62de85c70ce516e63e887db0fce198c2dc86ac9a8f01846a34b6180962d82678c5e10c652d860138177044a01e22c3c39f0b0d00be2f2802e8a0737e45b7843516c913fe27f8afb0a062db227fc50109fe2c0a56acb6115aa135c56f4b6189b613645b044f389e233c42794df9889610cc5b34df78af6169a5d5c42b175629ca172c6870c960b926c1c4631b0537d601a83fe983b0e6460e8a44894f129c4ef4df39652160a6f8c6890c5d37be3438d24990f06740474c2b8bc630dc3e886068c23017c308451f844601343c844878a3e30ac643405580aa128469d402f805e121a0bdc17b12fd2e6e17f84f913e11ec63e887cf0fae30dc64987150c1200a468a8de308322e6c1fe84c30b1e11cc2b787b09bdb013c012817d00f137ae0ce8090965301145944de9833202426f3c64b0d0a198a103c757040d378e02581771739370601480989b730bc40fe4db38bbe112468a4937926e32826cac04104f632ca6abcd571a29121e24383fc973b11245ce46318bb618c26acc513180514ce0c085328bc7178c26b848107f133de030803b04620232676c73313f5336e2ef842f198506fe1cf81be882f135c2f486ac800310ac24085e5082e00041fe4b1d8bea090c13e81f693db1a1c325826b0cc50ac61f182b08f23182c3c8473d99c208a41118b1a85130ed41c382bb079e0a243be40d181a21cf23b8c599077a075a3b7c0290bca0ffa2dac21913d913de02f803909ed0d1618283450ede1dc406f85b48ee31dc43b787e701be2c7266cc5b70d59328e1218ca2999f09ec50c4ca384f6) (q (ReplayFast.packedGroup 6 0x127c4f087d10f9e30dc64980008757089c5968283170210a46bf8b85046e13ec6678a190f7e2a5413287d1090a1f6c1d544fb96ee085c2148b6309f62db43048175168235fc5c2861116a6089c596828317021efc3e887cf186e324c3bd832515c20d9458146119afe2e14304861100722b843bd878919260c9469e8b0315720a6c18f4611919625140b78197160625fc26c8ae082eb182410b821d04422cb45a9803b0506024c4a28b8117122c0c26b832512fe1e5c0ba8c3715c200bc1738a9504f6250a27dc42909f62d04305821d04422cb45a9828301262e046158b8889f7018c2ef82171afe18a44f48b8509f60a1c3448605157237e431784a3152a1f443e78639186e1f7c3bd867f15c2192c0cb8b8116a60c8c1138b2c8adb182466d856d0f9e2b8464985e386ca0c9458145c38bbe092c120823716a62cb45a0832b15522c1c5818ae11c161f422bbc0e90ac22a542b1c8c315c11536032806909fd14e60bf817915c2230c581452b8052355a263c029088e2ef224bc00b000e05a2209c03b15d9100e24285e703de1d144f64129876a1bbc094854d14dd10061158b9e8657015c19543df8b16125a1eec03308010f461158de28757176c6f3438f887e178a1b9c6050c610d9601c8610867727bc36d423d88ca08f211dc23b1a8d015621a8054849317d4124426d871e09b2147c365051d0cae1108748861f0eac33541358de204d2146c1e703d20efc1c240e1861e071c0f28b43050e174c2e6801300321a0c0708b87051a2aea187c2870ba617343418b870cfa030c41942fb83ce28bc0f4838503c60e7c1cd881910a20f7c40d42f58792216200ec12d05ea00741df8b8705f62e1c187880910f90c3e5c381638dde21e200ec3dd0dd60bd40f28b3d025a0dcc009801d07920f2c1e286df170a0cac19d8307061e2d3c5808163031a0f5c2c086f8867704b41d7886510d221b41c683d50efe1fdc5e9886701720ad2195c12d0df2029c43c42fb901221da17ac5d30b9a225a179c3b51bca2f520dcc0a90ac504b66ba812c8353067404441618a7e362a096c8af097e12bc44940a7801a007405381a9037214e4096816107a214e441085c50baa1acc56f41619046058440481a9014e06e429c833b0b8a1754359801d001a04b40f481e30805058640481a9014e06e429c833b066e058441141b98352029c41182fb1172104c195880903ca07a429582f3098e078c17a8849037221a217ac38b0762376c17a885a8a5714ac407833d10d514ae0f281e905e6131e1b986c906590cee2e2800d003a17540f1812d1a4d0cae45c82fb0352029c41183cd0b8a003400e85d50d6a04ac19d832a882722e40d480a710460f342e2800d003a1754209852b0d6a04ac19dc33b098e20841e88cf50dd63202295c8b905f6208c4048af2882722e417d81a9014e208c4048af306571714006801d0baa1ad409584c710422a3217dc3370352029c41185c5001a00742ea880905f61ad409584c7100a05860b0881285f706a440780a7101216546fb83370352029c41185c5001a00742ea81e903c604b435982fb065605860b083351149100e19582fa82c30ed41d8883d02c221b21e9c6a510150cae19b83a3116a21340dcc7690f0d06a6053882306560cdc201834d082606a42bb86a510120e2c42d88b8835322842e285d50d66029c195882308060d342098337071615cc40483d30efe1cac0d480fd14ea06e438c884e837317142ea86b31046029c1958403071615cc19b8809069a104c1e9877f0e5606a407e8a75037214fc0f1885b183a136c426826b1645104e1d78d8d10550cae05388230656100e40488b908060ebc1da8d8d1071100e2bc85c50baa1ad41c583d50da61dfc410872b10190cae0f280a70a560dcc6208d8d1056208c0f18809117215e41c583d505ea1b4a053c5c31172029c41142d790aa032441740a790120cac05388b505ae0ed41d884030ed22912201c65b10ba313441442d78af229bc42640a78656202445a80a7076a0ec441c8c4d10d5029e4548579071617340f3801303c6216c0dc8c1d07a6029c32a86590efe0a14445872b074636ec4308821187e226407e82d70806220c2098b208657202419b88a9116a2ed44268af310c2303c19c873710d631341958839026e37f2579c3a305e5170e40788231172170c57987fd0af22024664884d074632fc4304af38ffa0cfc43083a3109a20245da88b48b87004c00e8165101e170c19b833d065621aa2e1c80f071622a441c83b50b85201640283d119e92a361e88af294eb07a40f18d3e94df1bbc64e4a1d8b2e0064654495b8696256a17ac6a50efe2a3417c42f383d2078c17a8dfb05e514ae0f481e30a55217e2be8cb08a570bcc091852a90bb287442443698a7a16b216cc85d06d20b6242dca7507a51ff60d887fc866b0e2c60f8dbe82c30f0c0f281e902c20cd2415c3b5076220aa406cdbb101703f4263480991721bbc45a47fd8796308a1e8c3d10ffa20321e8c80b07a2217a19dc33b10b6219419f8808943b21b432d8868904322e4402c80510c1201e2208ae8900b1aa445047fd900e0414402475d964e0b5c5bf43d181fe20821b5c1e5002600740f481651b8605a2138c7fd10021d74387827106d60f42320c5cd0b8a0794006801303c60234320873c906f20bc5e988368937) (ReplayFast.packedGroup 6 0x8d4116826916f62b842f587410e42081424e82a514d112762148235087a2db461a8d3514361ac4581420595c217ac62887d104d21d4c5bd41ef845a13941348b7b0bc22b8401887130e2a31443eb87a303de18cc1328b810d2233bc5c5411982322cb41028a6904d22dec248c0c508150816102822c839f09a42278b7a823308b41348b7b1456180411f8a15152a073c214850f09c60a94534843d16da04642868603090b038c55c42a5885237aa122c063086a2db20e7c22d04d22dec0e782230489073e0248601047e07e451581fb194a285454a8b8f171208b41348b7b15c2073c122ca69040b118468141cf8bba01340158635040a1f3c3eb82ff01be1c54101807901c60a1c0b7817115722c0c0e78016845b09a45bd8ae114562ddc1528a6908a208b45b6824516a60c0c2428b2d00922e3c5848b891682177411187d8890b09a45bd822d16da09145a9830316ee0a94534845115c2178411484850fb22d02242c2a5045a2db41228b53046a27a414d85d68607182c3028b41170a01bc177c23519c909161168b6d04d22dec5bb82a514d21144570822b048a2cb411288cf0fa62d0430282ff170a0a7410a424584d22dec5bb82a514d208ac1168b6d08a22b845158b091682182c24e87150fae3584679863717122e0413e86910d122e2c5c286d7197108b65708b77054a29a40bf826916f6114401284110c12013c1818b53034e08ac6f688cf0e221c544018b2d01be324c3eb85d90bba176c20c8d3b0c6e2e245c084f909fe0bbc1bc827d045a2d046608a4905fe19f40b38b850c9e32e433986d704890c0e1348b7b0c122b845bb82a514d205fc228802514560c0c5968049171e2e242ee84db100626bc1118b03168201ac117430382fe27d2152cb77054a2cb42428b6d04d22dec30483030bc22b84248849b16a6132c3bb87d70c6a18bc10e8b411afe1a245c244cb84d22dec304803d064a2514581449b844e233a248c2170496233c5a9448596ee0a94596830304d22dec5708485042e08dc1258b4112622d4a242cb77054a2cb41348b7b0606115c49c821d068f1aec5a0430384d2112c5bd42a596ee09a45bd844b16ee0a945b6845709210a961418b810c02090450a8a95090a00f40fd82cb03f209941348b7b0bb62b84304868d054a2d4c0498b8909b616e43a842a58d1a18242ed8a29145a060431787d10f9e1f543ed80df19261dcc33185b31a4a01543268b8515720a945a0822119820d1c180838d0605124614186010482285462a849b136a12bc4d9448b81b6073c614445f89ca143a172c6bb16d909a6134845f0916361c534426984d22ddc2458a6915721fcc5b685f308c61f045c284331a7a1e643f082e501ca2a52172cb8515721f346e78b8111120b92245c269081701c42eb429f9572328c0718a9484d32b84134800700ba01a40338a6916da2d040128267165a090c55f8ddd08162ddc2a6843b053e326c650440b84860ede22f864484d309a459681ad14d20b466518402853f28ac4f98b53053e3292134c16918d22d02133c1ad14d2086c01385f3000e01940348b0316da29045bb845f1a1233f42068ae11712134c0b880ef021505a60628b7b035a29a410d8169049a2d4c1338429086e11345b68b77190a2f04684851309f22e1457085271605099e0628b7b035a29a40b4824d16a6099c10d8027009a01e4389871118a22c545c4826915c2102c3c24269818a2dec0b4824d16a606b45348027009a086c13380790e22324c3898c5105a207c42d885e7182a2e04143832716da322424f863084cf060c0be8b771a122b820b4c0c516f606b4534821b04ce09a422a8b6d02d213e4650879f0eae2924074828704ff32dc54a4169818a2dec0d68a690436009c134845516da117c5bb8a411606099c1db8ae101e60134515848b0e2203a403c8a9502de14e413f8cbd02d20f0c611448b818a2dec0d68a69043609a4205c45516da148c04e840381d22a521dbc0c516f606b4534821b16ee01342f98d5b0e22324c644849f192e2e12134c0c516f606b4534821b04ce009c02685f31456210c0748a9500860274248840d0816007c24584cb0ad21c046428b6d0a461c443a080790a722ddc68484e515c217ac5c442678be610dc2268b6d16162dda0d6c05d049e1e52062c403152a010c04e81ad17021a340628a6900ba099c214844b011a2ddc1258ce915d61f8c36d8b5284cf0174021821d0c16178431987d10f9e314406f8ae716da115c046808b04962d4c6388ad10cd503162018a95013a06b45c0868d043a17840628a29145a009c2278a350a3e1f443e7828718a2037c3d181f104d2099c1db87bd16da01a465b4403880603a45344403843a182c2f0805d007a100c5b6805b063a10d45c282a30dbe11845bb853b0f8a2d4c2da88cf16062b84079874c8a772ddc10e8b6d086a021c29d8b5303221fe428e84ff171616b42d0894a8dbf00f4046808b04962d4c29d8b7719d22bac69c86db97122c0c5528ae08a77087430585b5119e19aa201c03d00ba087430585e11b32115c5c2808d0116100c1258b8116a6346429d8b770896233c507866b95c2062c581453b88ae14ec30146319a222e12308c61500b6382c3a787971abe2e6c65043ab845629a2000cd7f170a18145a98227165a0a0c5c086850756118422d8b6316da))))) (q (q (q (ReplayFast.packedGroup 6 0x2dec013805f849e29a2011c02714d200940598365004e29a4011802d16da017c59680c50eee1f5c2f084290c1204645a08d7f1be22e1208cc02d004e29a4011846116ee13fc58180c50eee1f5c3cf87570166017c596842916da009410e809b126e1f0c5a982ff1712065c175835e818b02cc0138a69004611845bb8429005a2db430485e3004902ce02f8b2d004e29a40168b6d01661f3c64980551572031411b8b408167085c02f8b2d0bc2008c214802d19862db202fc023004e29a4012805f171213b425b8d2305e22e8405c8087025d017e0118429005a2db4304802714d211845bb805f16060c943bb87d70f86181c10b83791701017e0138a69004a011c02f818b01662d0411880888167009c5348023004a03cc0c580b31712177402f8429005a2db43a68217044204645a940b389da1d2a016c02714d21fcc22b802316f5009e0128027165a00b458181e301ce2ae44618402805b00940168b7b1a122ddc0138b2d16562d4c51580b316da1fac5a0823300ce0a7a059c025005a2dec6848027165a2cac0388137034a2ddc5a981830be6011c22a8c5916322c143c2840d00222d045c484d3043e0d141658a17017204aa013c02d16f6009c5b6845516322d0420582671895009e0168b7b00e2009c10d81231681009e01380b31681048e63485d6804f009c012802d16f634245bb8a411606039c55c806502d102ce0168b7b00d731a4205402d80d62d040738ab900ce00b2035c07100d605c4596406b80d6073c012406b804610a40128b53044a2cb40f180e9152a09ec6918b890bba0cac58188c3081500b60128047145600b4115822916a608bc596402d805a2e1414e80e7157203a413f402d805a2db403880230c5611b4027802509ce0c7407485db152a124c5c0402d83ca008c2148025145600b45c286050d122c24596822919e21f5c38a80e715720a6c4f4823516a62d840748b0311862a52016c02d0093085c672402d805a0bbc5a9402d8046114c5bb81e508520094515818316120a7459682150bc2009c17f875f1712288c5c0868d01d218dc54a87d10fae314438a81f116c20b2c58180f315f1008e01280470f0a2e242ee8049028a076c0168a6900462cb40138b1518a21f440358d1917020dcc5c2844f19862db40378c4480d7008c5968145004a1e145c48049005a29a40138b1518a21f443a387e905a6134c2738cd908a22dda011c02d14d2076c0f280250f0a2e240a280490bba011c2878c5509a6139c35d8b7716da11440c1860912fe200c4688b030046044c091806b152a007c0598a16805b076c012804700c200b459686010a1e08c40fd8123011d00b60f78b7703b6051402480250f0a2e2410280250f0a2e2458a802d1b9e2a52102cc510fa21f0c17241ef83b6384401241db804a1e145c481450bba2d040f784e70a1e2cb4102832b044a2c0c534818b03b5081601281ef09ce143c5968b41028a01243c28b89040a29a421e802716da2c5470a87411606037c04d41db808e10342e280f300be076c00f4205804a07bc0cc8047048a022a0f7cb770896051431580250f0a2d045c480490bba011c1958b0303de364453441ef866e009449c8b7700e2060c12980e911a2143c54a812304f6285a0a2c02516a6051459681cf847e04620a2cb53028a073c11a8b4083b7011c63686791905073e5a98145049605c20a2c14514d2073c5a081db087a0b920edc0491271073e0a28171892229a20a2ccd300490126012821700922d4c08c8b2d04520874534823b168104663008b288093085c01280470456089c1108a69165a2d0420986010a1e048c0fd402584d22dec116804916a6009408c82170456089c1108a69165a2d0401e8ce90826180428781f903f6018413c8e0705ee324208cc14516da00940b88b03039e01245a9826916f62b8408c8b8908022a945348b41007a1c7208cc025028a2db40248b53045a09a45bd8ae119d21394534850f087a37b43a18b2c804b05145b6811900922d4c116826916f62b84214846114d20094115817d1bda1c4c38a8c510fae31c46b08e13165a2e245c584e51006176c5c0827d19dd05c60b881cf845a09a45bd85e10bba2cb422f8b8882e301245a9826916f62b840a28b6d045a1004534803d15d505160248b53045a09a45bd8ae11456114c0a28b2d1612143c5a084e517122a946ac8b02828b08b4229804916a609a45bd8ae10062089c0a28a69007a33a45c48aeb16062a940b98b410ebe18a411b8b30828b01245a9826916f605145a081cf0449051611684530d7504660248b53045a09a45bd8ae114561824305860516da2d045c284531612144450d8d7f053a2cb458184f914d20854638804b02e203bc17f8144809309a45bd804901c718241818b6c809308b45158119168208d40f78a6901c62cb40248601045e285403384851529038e1168119168208d40f78a6904d22dec2f08229040a33945c281db01c6114c5b6804f0639076e1348b7b045a08d40f7844f14d1038e08c8b41046a08b40f78a69040a33945c2826916f608a40718a950f9a2e0432586850bc22b8401881db108a33c43e88c510b7617ac0f8869317120b2c2fe8d9e840b019c20541ef807a11840ce8aec81c704645a08235045a2b841028b8919d229a40e781ef0c46038c5818ab91b521e42102c1191682) (ReplayFast.packedGroup 6 0x3140ce8093011e190c5c4805d0c2e28f455c80c785262e12062c00314d202545bb8ad316061194035802516822d4c1988305131502ce0018a69012a2ddc232805f1bd102560018a6911822db401d806b004a2d040118b63012a2cac0498ae1171228f43c48c931942359427f8ab903221f1204ac521000629a402f88c116da01ac0128b4100462d8c5a9809509f21474650879b0f7202cc1b28ae081671364299409596a6000c5348025168223045b6806b00462d8c04a8ae1006606040598b89147a0c343c48c93095e3222059c02316c6000c5348a1f04ca01ac02f8ca3050613845c081470bca1e343ee8def1a662e1204acb53004a2d040018a6900be23045b68615143e09241d1806b00462d8c5d08b8909ae05ec58189f1147633ac561406b9622017e001805e80a3008c5b18035004a2d0410c800314d2018c30d8cd51a9233745818ae1171205cc07784dd021500b600182fd14d1000e0118b63088600b45a980251682008c5b18051000601ac5708095048e2cb204ac04d0bda086c3c5406b800601440168b53004a2d045958b2d049a025403580c7170102561268d3280d7086c0118b630bda1484026802914562e2426b8a3f098e2a743c4879302de05e4132826b01be1c245818a9503e203cc01f82cb025604c415981bb037a0a1c150829709de08041c284c905fe03d2001c051005a2d4c0128b41009a008c5b18003170201ac04a8b2b0b8a17c45968b890436135c51f84c7153a1e240bc826b01be2c0c54a88c3018902565c280031702192c0118b630bca00945a0860f00a200b45a9804d005207741f38a29145a01ac5958b2d043602545c484d7147e131c54e87890f2605e406f86fd0e12080c6af869703e20a2c4ab876b057502560128b41005a2d4c0358b2b165a086c12680031702008c5b185e5009a372c175824d1baa1ae426984eb0a5605bc1b083e3074101ae0128b4100a2008c5b1800317021794570804d0f16086c1688b2c80070144290802d16a600945a0802316c601ac10b821b165a2cac1918b1d04fa2b8454a82cb05d213640bf8b8909ea28f43c7871f000602a44638353057101ae028802d16a600945a0804d00462d8c0358b2d16562b843c585e917120ba458e406b970a01440128b41009a008c5b185ed0f162b840168b53049a183c0748a95050202cc6d282b280a300b45a980251682008c5b18b7705a22cb410d824d01d22a540288b8500d62c2c5b6849f09762eac1438b8105020aca035c0251682183c10d802316c617b401481dd07ce17bc2f88b81171211e424086870c961e243c687930dfa1f7438486610d4e07c2028cb77005a2d4c0128b4105a22cb4126821b00462d8c30b80c7192e2e0432285bf08f211643c4862716d900b60128b41009a008c5b18029145228b410f8051165a01ac016874f0eaa30dc38a877713e601e45bb816f02fa05dc5708b0301e633542748b6d1712328464485e90b1e0ff468a84730ade13542e8406b80a22cb40118b63085210c45b6861b1b4500b60128b41043e01340118b63005200b43c4879319261c5c4f9807916ee05bc0bb840b160633545b68ca109f214ba016c051165a008c5b18029005a2db40358b0319aa2ddc51f8b89012a17945c08b1d05e22b840a38ca309062a5204ac02316c60ff454f848109062b845c08db9152901ae0288b2d004a2d0410f804d00462d8c1828ad10402183c1438b851a222e040178ca3152900b60288b2d004a2d0410f804d00462d8c0148a2b0f7629246608b03050e0bfc035879f0e2e27cc016807916ee2b840b7804501e613a45c485e91a2a134c09882df05da102c00bc0650916005a035c0251682087c660830105fe292414387bb160601445968ca1191213e40358b811a22222463d860c80d7163c026802316c600a40ee8a29145a17943b783fd098615bc239806b0eb21c4c38589f30a1101ae239858f1606078c0118b6307ce28a451684c307ee15bc3ac870b0a122a7c57080f1008a1bfc04a80cf07de2ae2028c025168201340118b6300a21584570806b0e2630dc05940f1898a03c42a940c596822e144448b0c8167008c5b18aa108fe03a423c8a95170200fc160840a80d700945a0804d00462d8c028856115c2087c19b802900e227cc5b0807916ee2c0c0b780f319aa2db42eb8577001a0dac37d84f90f2e3282028c0251682087c0118b63005210a4218844716da2ddc30d8cd516061f2c0bb83050ebe2e22012c239004900b62188dec804b048c0128a9518d2039455c402598d22ae401b8061005a009469b8b6c804b2c0c028802316c628ac5608b2d0bda187469082ff00c200945708411085602cc5bb8465190e01ac04740b389fe31aa035c02515c218740d1806b08ca33745c4402d806e008c5b18a2b15822cb42f6861d1a4201840128ae1179e2db4215863903262ddc0168a9e80d7008c5b1842b147a00b63c48c931a7a009e6bf8b84804b009427c806b14d208f45e68b7706ca13fa012cc690bae0d945158ac1165a2c0c695842908ba2db402c802518d22ae2012c02316c6128420a8797186e29cc6868b808047009c534802316f6009468e8b40804b00940118b7b1a122ddc0138a6908c600b45b681ff00b6185405984f7160613fc0d68d8315722e144448091094a065c20d8b530f3e0c1410340b38046)) (q (ReplayFast.packedGroup 6 0x866ff81d6801f012c61f851316050026000802316c6000c5bd85df00122e043468481001e18cc40384c10fa21f3c0108033006a2a5461b80df15c22cb413d83f91a4609044a18b8906ca0b9c26b8b0316a62ddc04d819911962d02007c00316f6182c3028027168100261418b2d00122e146bf8b41005a000c5bd860b00462d8c01a8001004a003c5c484870db22ddc570845b16da01543088ab91a023672007c64f00462d8c01a800100062dec2fb800f0d222e2c36b87ff0cde099423f8564801f00040118b6300062dec2ef8ae9098211fc54a82810ce500260118b6305062cb401a8001004a000c5bd85df0c0a0024574863308fe1f443e78c3718a2324c3ef85cb04ca130454a80370eca374405f8ab9003234f402984a316da2d0422d8629046e34844658b7704220f042438a9f050e2e24570867f0bee065c705864909121a74197400980061a245bd4001801e2e04004800114d100260178b41042e000c5bd8a2b045608a45a98009165900060078b81005e2d040128001170a085c0018b7b00462d8c030803b165a089c5a984fb08b606745b687c7093e2a5457280e50f122ae4649829b1a760c7c02c8b028077003c02d402f800600bc5bd400180062dec0008b41005f088c10e8a6905062cb2000c21700062dec5158001001235fc596822914d1003e10b802500462d8c0018b7b0bbe003c5a08223043a08845348b2d16a613ec01d8093033a116c3e28b8916da2ae4240805501ca1e5c54a8c3704f6331c1ee82e715c1003e012802316c6000c5bd85df0002003c0288b2d045229a427d80611afe06743e38b85152a1a146fc400f804a000410b802316c6000c5bd85df1456003c6728b850c0a1a141178041152a041c017400180062dec5a980010755003e10b800316f6008c5b18a2b001e001c033806100de2ae45348b6d04562d4c51b804904f609d454a8587018e00ba024ca3703ea07e416d85bd0b7e0a6410782631add00960118b6300062dec2ef8a2b004a29a4014804f042e08ac111822916a62d04596805100122e04024862f0fa230dc1bf802f08fe2a54020827b1ba208ba024ca2b042e000c5bd822b16a6088c5a08229165a00245c0868b0d0a2e2c5c28049053a339c00382b1062a0c6451b8aee801317ec13e8d6303ee002400382e305b6084c14c85c704c635bc106404f80d6013c5b6808f00462d8c0128a690052000c5bd87d10fae30dc38a837f08fe025454a809901ce2e0455c8bc1170a1814344805f80462d8c0018b7b0bbe017c6ca82c1173a2cb401f86af15c102560018b7b00462d8c3e88c371361013e0118b63004a29a40018b7b13f2336c5bb87d1186e36cc269804e811f0094534800316f6008c5b18a29145a2d4c04a808f16da27e43d88cda812b008c5b1802514d200a40018b7b0e261c5461b87d706fe26c404c863708fe2a545c084b5050219d46ba89b4811f2d4c0118b63004a29a4014800316f6177c07383d115722c0c5e08b850c0a1a2431a8df90fa22a5461b808f16ee2ec44f98ae116820794461408f804a29a40018b7b00462d8c2898a71143617345a088c3138205f4570406b80462d8c0018b7b0bbe330c31a8b6d00062dec3058346809f182402787cf0fae324c38a8419173a13e40b7854a80bf01340258b41186a2c0a028c00301c62dea012c05f00a22db40128b41046e01ac5bb800316f6008c2b68b6280d7000c5bd8025168201445b68cf7165a08dc30480611a922b84035849b16a501ae0128b41046e37aa02fc00316f6085c02f8b2d044e2d4c0358deb16ed01ae0128b4100062dec02f8b2d044e2d4c11d8ae100a22db4304802316c61dec3c48c93064a2c0c0c88c7280bf009467b8b4080a30d1c012c025165a000c5bd805104422d4c10b802316c62a3c6818b6d02ea2dda028c025165a014402dc283170101460128b2d00a22db41208a8e80a3008c5b1800316f6182c2ef80510c661f4461b802f152a1f3c64980df00b6292469d8ae71b6d0146001868d16f500960018b7b043a00943e88050804b00945b6806300462d8c01a800316f608745158c3718a20dfc3d1847f04ca017c5c086750d5a10944d88a95006e02fc060808d013e35cc0de85c30a1a2dda02fc00316f6008c5b18035186e0262028c02316c6177c5db402d80462d8c0018b7b043a177c3bb8bb8804b008c5b1803500062dec10e85df0951000e0018a6900be00b45708051032e02440128b41011e2cb40018a69005a2b8401c8051032e1f1455c806b00be008c5b1845d16da35942508797175630dc5c08aa115ca11fc3918a9480a300b4570808f165a01ac0018a69004a2d040118b6316a6086404a8b7700a211745b685b50c222c0a028c08f165a00945a08b53043200b4570806b00be000c53484f700a102560478b2d004a2d045a98219000629a40168ae1007201ac02f8465066601464968b02805b00945a0808f165a01ac02f800314d2008c5b1802d16a608641c18aa90db21d045bb8b89192611942f880510f822db43da8b84805b00945a0808f165a01ac02f800314d2008c5b1802d16ee1a8c3c48c93012a11745b68d651942322455c84f909fe127c02e8191170a25146e98d6702ca0a8c004831b03a232a204ac05f0c89023e035805f000629a40118b630bea00ec4608b6d012a2ddc23280b315c2) (ReplayFast.packedGroup 6 0x35cc0068c2681eb1d6c63f40f381ba2aea078c625187e109c034c06906dd03be26682c2816f0ef42ce80ef17510206040835100f6007a058c0b1016e007a077c00d03ad03a61e3804903a5038e14783128097012c25f84af112901060208d2e8097012c45840e19a02309c6b9800d177d037e30c863c819f1fdc3958dbb07a6301a025c04b116e12f4258888080bf0ea426880af07ae02d402f40c78cb21bbc2ba8a98818b0f2402d40bd8b020ea4268800d07ad012e02580ce81170934125846e8097031429085430a8e012c451881107ce0fb42b981010f5236fa025c04b011622ec41d882507960cea025c0cf0a4214f42a18547018e022c451883b115620444128599079602f46da86eb116e1fec25c886300962232063c5470a86148445180c71021035615f834d1725033e045883b10be2234255889a818f15e41f383ed02021ea450840c590f603143b185811049031606286e50d7e1bd42cb808b0ec61af42d6857d0a4214f42a380cf026e340441a8831018e33b43d540cf87da0fa406780c7110a227c28587af0e5627ea067c3ed07d21e943d587ad0e66142c4fd8886818f15e41f383ed09be040440840c58dca1afc37a802f0b2e022c1f383ed07d220fc3b887630d7a16b409b856b114e148429e8547115a205428581010f5e1e9c26f40bd8b3216042d5409b8a8616a204ac3ad00b5022e04a808b1471025604a808b0b59025645d809b0116165c05986eb012a02f4065889a817b258445b40a78afa169204ac08b0b5a06ac2cb86f50b4e1af44398581014e0e6404a40a78d9a0fb41f585710e361fd405340b38afa169a053c8b717a6223204dc5931135025637a881e8117151c408853d0a420f9c1f6809b0f4e22ac2c880950f661cfc64a808b014e00bc059881f0ae6040426f40b38b2202543d9873f075a016c1d78a02814f150c451408b8a7a150c04d88ab0a42164404a87b30e7e325404588a30ad606ac1f683eb15961d8c43f408b8b2202543d9873f0356022c1b68a02813714f404d85930b22224204dc7af0a4202544554099878a016a04ac3ed07d204ec283409380e60d040c4408f811e03340648918811f25a4065890881170fac1f687048113260c4eb86a913c5013e2cc804f03ad01160228ddc80f30964153406f8f3a1fb201bc03700ba02f401a86e2801b0034461406b801a281a033c00d0d85017e00686e680b7003409a4059801a1b1a02ac00d07dd014e006858280a3003408a404f801a157a026c00d029d012e006811c8093003406a4041801a045a01dc00d0a0500d6006852c805f00340db402d801a122200fc00d003d00a61e7878318fd009e2c08d3080470dec46282f8803b086c59b4019870e0bca00acbfb0272343a009c593001f032c4b0400d916a003409688b8801b009c01186eb0032003c09685cd0b8a0794006801303c60054154801d103a21046eb864110de1be431f85970afa1cf42d38547011100760138023001e04b400e4015804e008c007812d002a007605386f8802b003c00a84bf10e9005600788530ba617342e285d5003a00a450e882d002a032455a40298052214a00ec00f10a60074014c67d10e1009e00c800f025a174c2e685c50baa06bc1d480b90cde009c437865918461ff41e4882d002a214c0648ab2804f006401180b9075206bc3758027071a1ff461183af003a0f543bf87f717a620dc42a82d70d0e1b52013c019075206bc1e48c228047003c0968023004e029c2588870804f12fc4e64023801e00640b181af0752038417a8c228033003c096801910f21bbc01185c50ba619c45c14019801e04b437c8019109900962b886d28033009400782b5025a17142e98671001a079c00985d50032196c1e485970ace1ad40138cfb16fe00340098821023e1af4407808b110601d453240278b8a003c01285d5025a079c00c82b50792004c00685670d6a07a42e681af04be196c2e9867103c606ec56e875d10c10096007812d001a006405d80250dd61be4053884b176a2072012c027014e0092013c5c50ba619c4425865b104d00962e285d30ce227343768b83152e06e440b400f802600640128e05004a003c1f08dcc804b003c1ce839f073600941568823109a211c0f68860804b17142e9800d003202ec2e685d5002a20e442c89ff01922a1a007c28d001e06c441c400f825a17142e9800f055619c41df8c23144e008e32d884c801f071c1df800f0ba617342e285d5002a008c0648a091845008e01184bf10ad008e37a82fa801f1bac37689cd1b4e003400c8337051a1ff463c85970ab606bc2d4800f1b3a0abc05d89e6801f17342e281e5001a004c0f188470c7e06a451040099a6a194a001c53d199500060118b6300062dec220802316c6000c5bd85df000200245348029004e2d4c00787130e2a30dc62887e70fae0dfc6e089b11c2611fc5c08a9517160a0433a86cf0dae2e2458a8d61165a16dc35582cb03f9003e001802300120094237846b14d2039c55c8069005a01345a08629001d00b6001802500460024235846f14d2009c5a98b6316f60f445818513005200040738ab900f203a40b7817d152a0dac2b1402780060094011800908d62d8c534802900022dec02880270fa21f5c61b871506fe37044d8847f17022a5425c805f0bad009e001802300a22d8c0008b9916f5))) (q (q (ReplayFast.packedGroup 6 0x782007c1e1013a00dc0518169001d00462a385ac801f01340108011122216444c38985001e2602051c01112f100de008897d0972261201ac57114dd004600886eb03f60782008c1e1013a004200cc77d021a26ea008c1e10b0205940f085971aea00442c0804d003200d401b80af1326247419c81470042257c05189be815f291c400870f015e00840ab898f09562642057c157122500de1c98591006e03ec4c940378b2206ac1c986cd035e130c2b88a470fea200438d870f08e215a407c817d116603ec4a9403583c200446ba8019009a269c52387f503b624540108025933a12ac4d14019809a26b44cc8019124a00844e384ab13a500460f0804d006e044c0a481e1189a0044491802513b100460f08149022635d435b8011189a00d4057891d0d520ae4626865b0b2e01341e0858109f206bc104834f023615a405f837506ee0cb40aa8c47054e1b742d540af8cb616441da89611532032c2b889c8806b241c4af8025876a1aa401240118b2e01341e0858109f206bc1d48259006a134405c80af18ca004410583f50ad2194423e8c6f05520a9c2df831704f601746d8872f023f253c25c893e8227078402681dd006f047c2a28113024e070c6c28a8b06ea0ddc01b82b883bb078462689150b2206ac4d581490d9a165c2c0804d09f206bc4d3821d098615c452387f50e3611c42b482b902370d44104834f058e0fd205fc58118260f5c04f811b017e12345bf414983c235d46268215070e24942c887c90196274a01bc3c104120d3c600832d17fa069c05886dd006e0a9a056c1a91299028e32f80ad03ba0e5a026c04d03c235e44b381e1013a078427c80a303c235e40268d75130e05246bc897882930524377898482930e3408a890f0962243208ac5911ab9013627c804d03c2028e680814907962efc2c08599035e276c6548d85014615a434f811507e9088e37585ac809b013410fc9230962246a026c1e10b0201340b2c5451989013610f8591009a1b3c16586b704461bbc4b889d901921aa40b24223876a0e4c6ae83d5092a25b210fc1e1013a0ad44d5821d817212e44ce404d809a05a44b9404d82d22494026838703c216446ae86eb03f716046a241699aea0782026c169042a02e41cf81fb077e013210ac9ad035235d44d441e1835227320b4c169042a07840fdc09d03f5078664581e0842b26b46ba81a90956266a0b4c169042a0b2c0f081a90cea28c404e865d138624844b789630d6e022406480ad154632d456641e18de6078210ac2b502d306a40b48c8b013a273a0b4c1a9133e05a44d241fb8352278a0e2c3390389024e3968727012507161c38dc881a3240406888e28383130c0fd414b8dba146a0a2c3b9076a2622092c3bb024902de1cf80b681f303e40e2404d8de601320a1c4b11345045e4c08a471391044e0a58112821f04343be40fb8672050a074cddf018501360a283e4804307040108149022e0132010c3c701d2075c08780210aba03ea109c0870349076e39a8bd51311050e0a181da8423097400f420f886e2fc2106c59f14d901b603680f0838b1a8416440f181e2188463d40b78b1635f405b81c4840f15e453742058d1a2d2a0b6c20114f503ee1ba80fa8017002c003816c8407080c102822704322f82102cbc704422e5a101cbeb174a08745ec4201887e112c2268a7c83ff35fc5be4113858a044c65d40298b2600a2088c35517f9007e0888121003d07862c68c0b1a9a35445d98a2483bf077c0f0877483fb15fc37b85aa80b70e9c02d41cd993e07320fdc6a9072107e6237861b08d107de46984b911b507d61da8a9882fb06bc1d4817c83e307c4473810311e907c607f810112f507be0f7872882e30ed40b88c9483df1eb460c41e58d7e079201bc03719bd07b619f82d8809f0f0c02741e98a4a1fea0f3c05d0c7107961e0895a83c70ce414441dd871209c20edc3b509e10766113875e83a70cf41c58dda83a311ec13041cf8c36145a0e3c03d081d0216042840508d50336066896b0196242a0dec5570aaa14620ddc59b0ccd06e62f98d2c814b096c052418197ae06041108daa83032c9410c8b3882d705ac5278a5b030229820dbc5bd07f506ce56c8b7509ba2d620d6c1b31891033606680c9123506a625f84af13a106264e4870d13a505d60ba89248307060c0c4842f142506265b3844914bd060e5ab8b5b087a29720bfc03d008e06820bec2591a3505ee4bc89ad0d52269a0bcc5571589055e1c38e08829b055c0a640b5815e02d20bbc37d1b6a13f20aec59d078e07640eb815d009105d648e86a9122105360a6801e82e7032c52141718e6a0e1c19f8c4e82d31bc458b40b5816a007a0b2c0dd156d051e1e382590752051c01080e9009201346de81d880430524087802082c7151c059414f8b2e02ca0a3c3a90cd105161ab82b2826b02c461941318aaa334208ac5c90b9e1a0c63d40e381c6072435f873b0e6a1b843b0877d0cf60452071c3b5067a04e40e4873b0e721cd43b0876d0efa038a00ac3b5002904b64ca8139123d017e2c0805e8097012c381400580960012095c04b0e0d048e4ee84b1139500fe1d2803e823b15e45894119871a0ecc1e7877f0d9a29bc32d82550da2153c1364117809235da08ac3670521042e35b8b74813b16043b1403f8b02304c1eb803f0786013c04e8d06820f) (ReplayFast.packedGroup 6 0x13204ec09d03c1071e2fc81c6817b02f45df42138a82084a112c53f03c1079e16a81c282371914104864681bf344c37282b681a7037c10486448083034c02040ad8dea369a02fc5470a8a101a025c04b01720892025c02103c20034025804900bd012e024822b03ee012c08d8359015a01cc52d81e7177d046e0fb8049009608ac116822f0236296a117c1e704e618e2116c04906c108ae0f084d1044b012415c42238afa35c210ec61703e71914104863c83af07bc0f989c482d70ed467f402b82d600ac0eb8b56842b064c6558aea8423244c4cc89891322004c4cb4209841218ec09f89d0841f29740e58b56841704f403642098c7607ba103ca5d03be298a102ca53035629420dcc1e316b5045615b835b079231bc0c38469037204520c3c41d084e068410882dc828f165469a80091c0102ae37789d280ab02ac02a40f181e22d6c0a48b6681e3077c0d58b5680db077403a818680d301b403480f08273051c2cf86bd03dd035e06b8138837f07840df81f6839b07341ca41f99346032c48a416b94be05ac52e41d186aa00120d9c53f185d064639281548297021c00240db89ae28fc3c787b90295019606e80db00ca1dc2003c007081901565ad805516dd053e3478b78820b2a140e58bf481cf295c0738aaa801f16040078c570245001600283e3033a031e2d681e080a32b540d94005800a00840f08191033a065c19b85ad0dd628e46808597016637dc063834d11be2454489892500a20ec460e40c78d6e05d456f88df123a04144884005818e00140f0819d032e04940a7820482db165c0f040c7818e001432240c7818e00140ce8d7b0031031e00281e103220674100401980322d9c5b7816b16b502ae0ef811916b1006600c81d103f22d5a00ccb6502da2d62002c1e1033a165c0598025066e06740f080210032048c0558597016628e41c583b5079e1df43bf87350e562f540848779138a00144de40ab8b2e02cc51c80ab076a031c11180be818f23cc47c80c711f902ae2cb80b311da12e44774019804207840ce83370b5a1bac00c88f1017e23ea00cc5ad0dd6045c00c8a39133a12ac4d08dd7134900662d686eb022e0ed463e80ab0031081601e84090af613ca100c595024a108c04d416582ca2bfa0abc42902ad0556214815483fb10a41ff414b8852052a015c447005507ee316802a83f31114015407780ee00aa0f9c4b3005507be25e802a83c7110c01541df888200aa0eec5290055076e21e802a83af10ec01541d1887200aa0e5c437005506ae21a802a830710cc015417d886200aa0b6c42f005505ae216802a829310ac0154141889e00aa08cc44b0055026e29f809a809f013c557410b849e042a089c5f302d9016e02d81e081c71bbc08c4055887e00aa029c205169900a64d5805313ca0e3419e83b900522742029c053074e26ac07186f10281014e4d5898502920154029897080ab038c08986bf00aa27420a4c6f101c5050607180c5019225c2086c10d15f901d603a802a827f12b401540038b5e000a09ac17d009b0134237802a825700ac322804c820327640808900824f05ac4a74005840e001208dc073015904562368135005503de23581830055025e0f78d2880bf0adc02f82b88097012c1a183410291012e08d833f024d00ae4db84b1136500162bc8591076a06ac377838d0d9a024c06383d501ee2a64369877d0efe195c39a81df0e56072c4fe8141027e025c01580050256012c08a80cb04ae11d41b887050d320b3c15e41c58b3207f20e1c985096226020dfc57d0ec505de4c289e50d5227620afcd0100ca2efa09cc3c31586075c0ad8176826b04e409a815f14fd040e0818950835f1f94481410392921aa449540ff81fe040c47f41ad92b2271c5da88f683530d2c0f9417d8c7e07e432241738dde271a0b5c3431355057e09c8435150504e609a844b08662a0209ac44f089a083a098c45b1af504962ab8abc80073334001840c821711943224107876a03de1c68d4281eb248c3778924816f0fc46aa86e0816b15646c0409b82f234c2006c3a51826043c5df800d1a01024e1da8cf918e9022607f80931b7501662bd809a80ab164c07a4053827207140f1877d0aa22752028c923124a196448b40498092016405b817c8093048c00780511a020c441de8589055601240288123001e0ef41cf84970f42335c09881d68093012466b8a6d0aaa35f4091800f00a20c4402a405180a23402024c049052a03da028cbbf0246003c0ad815f026a07dc02c810700a601440df80b519be15240b58349011101460af8053020e048c007815b026a07dc02c839f011205cc02840558b3e0ef4536805503ad02262a481250112042a07bc3bd073e06bc0d481d701ee0e120d4c3bd073e15540d68d7c82fb26e4253417381422b0a0b6c463007a10320b2cb6f0a022d9a044c1a90111055e0d4853082ab06a429a414b835214da0a4c1a912ed051e0d488d8824f06a4494411b835224ca071c1a913bd032619e8139076a0324071404f81a6013a08bc53d0b2a02ca05ec0bd1a01044e1e48bc4821f16045d3410d89fe329c00040fb8552251a07cc10f1165019e36e81d100cd02fe2c98172815f0ed41ea877d0efe1cd43fb81090147045c4e9404d82da0804227844317dd00de2cd814a804307842c0800f1a62048a007c00f1af2)) (q (ReplayFast.packedGroup 6 0x24fc5c6802d1afe2dca016c60511ee271c4dd888f094603aa015c1550f3a1f5c583802b0d121a340ff8b3a805705543db8c3713621e743eb89f7044e007c5498067164d007e24089c4801300640118003000a089427c816f00122d145ac8b5d0bb61a340aa879d0fae27dc33282210c0a2ccc6bf8b5e8033000c00c8b5b044a0494124801f118200ac28b401f918208941248233045e04940018255000a145c28c8be5175a0ca4519818b17b62fb417c8219020500661128249003208cc11780030046049412a84f902de002400f845d0a2e28cc5b28b69005a2daa015c5f51a59007e019822501060924119822f0ab602d4011827f04aa001400f81610346053402b802b0bfe2b3c1708bd107923042015c0510055015e05a80dd056609ec052401f844a007c13a82b6803f08940c58033024a018c0a38083004e095400284f902de007c09980ed15fe2ce45a58b6f00ae0c140c8401f844a0924119855b003e0bb416f825d1a3500ce019806382b21b2404d40338046089423380b504fe031c0928005028e00cc28a806f00c601ac1018b95161e120418289c509622632037cbeb09021b746b689c480d7018c10c820309021b744e2868717c5018e03189c5096224ea019c225024a051c011806b049208cc00284f902de05e40c5806f15b61364019406f97d22f0c5ef8bf917ee0864183892e806700cc0fe878f0f261ee4384815717d22f0c5ef8219070501ae2f685e5178d018e2408b788013089400180091182015200cc003044a018c03e80098c8a0062001c255007a00243008002801301ac590800900d600145a34009822601ac5b3808b02260924112806b007a001427c816f0bc2089c04f8d411402068c0aa81250f3a00243eb806f0c16368204fc22500d6027a045c22500d6022c57a809f83160494143408b844a01ac0898bf1044e00f400280fd18e2350462887d100462fcc34689f680df2f745788b9118e2314c0aa403180620762035c03d00c6115c046406784f602ec060809f04fd00b6045838e805726fc25589c8803b00ac30d801d0bea090c31f401d81aa019c015841d0c3634141128daf04ca156c033802b08ba115420e861b0596008c27c816f005a085c63382b705720fcc1e4825907460a140c38caf003a039c533821b167d00760358a61003a2c8a035c06b14ba2ccc10d8b1e80d7135c0ab80010f6e1a543f38416805b092411280b3023e089401182550056186c033845508ba09941178daf01aa05bc1aa863b0426145416584f9000200b403586b30d2601bc52d8a59060e0842037c06f16362cec59b8b3308f2022e618815480df1fc43098b490d8201bc0aa406b967e2d443f88a66805b1a94077837b005a1ba43408d9d019a293455680db1561019e01580378c3607ca015c02b04aa0894124812504ca145c11680370be61cc40888d2c806f089401580371b8e08240e88469025500de1248225024a145c06384cf0046019c01b806b08d100ae11282490242049428c818b011611a4015408b8be6000a026c22d036a308201bc24903e6046c0e74023844a0994063822f045a022c01181b703e6013401b8114809b0894132822f045a008c0cd8255011605fc2f781350cea06cc14082a901ba292a011c26504aa022c0bf8225018e1954013804d0316026c34d815d02a60a0c011415d844a09d20a9c225018e1bac132822d045e15ac0138153133a271c0fa891682a712ac4d188fb02d6246a011c18b032e092401c815d03aa008c6f081328117069c2fb818d0116054c132822d045e09540dd86c50ced06ee141808a834f0634045815305060be20c6c08b04ca08b4117818d033706dc185808703e50636132822f04aa1adc0458153044a280411681c7024a01540418087028e32340c080511291054e132822d04aa071c11280050296094402a408b844a06840a9808b04aa0994247801b04aa124c525408b844a069c132822d045e01342f781b70c7e022c31e417f808e123a08ac225031a026c36e826504aa08dc0dd835b022a05fc045411586b6123c0454037831a09240cd8125069a0d541a982650ab6065c01b8114817b02f40f040df81be0782111c22303c102b605681e0828f051c0f0405f80be0782007c00f03c10a1e70081e080cb01940f041b38366078208bc11703c1080610081e084ff2a6c0f040a7814e0782013c02703c107160e281e08137026c0f040b7816e078201fc03f03c1000e00181e084fb0da40f04095812a0782092c12503c102d605a81e080b301640f0427998ae0782006c00d03c1004600881e0819303240f0410f821e0782027c04f03c109d670181e082c7058c0f042738dc2078204cc09903c1031606281e0819f033c0f040b3816607820b0c16103c109c637281e084db342c0f0426b8ee20782134ca0d03c1099e5ff81e084cb34c40f042638ec6078201dc03b03c1098661681e084bf28e40f0425b998a078212bccfb03c1095666681e084a71af40f0402f805e0782125cc7903c109262ca81e0848f168c0f042458a8a0782120c54303c108fe29e81e0847b151c0f0423b8de2078211cc59903c108de37a81e0846b16ac0f042338b4e0782118c5a503c108be2bf81e0845b15f40f0411982322d9a0d7c1af038505f60f08581198900ae0158a6116ca05f45ac422b836e0c2a022ca89008a) (q (ReplayFast.packedGroup 6 0xcc19e8043138e26ec0098917017a003433a895906ba305a021c16d0012007c1e68003003200cc5fd87810e4e1dfc3fb833d022e02cc12981230a4204f40c280fd021e12c4051403382da263c4cc8211022e094c091899303d200344ba401983de002600183cd003e271405c8009005a05b401088db04a600cc4ec400382da0f3400f8ba30086000c02289c512022744025899702a2363c03588db024604dc2c7801918c22ebc4b8894f027e02cc129852113b2070404b81e5130900660b688db12021dfc3c0872b0e4e36ec5e4811d01fa00644b289850352094c093806c809705b400f8045138a2404021804b11b6058c016404b82da0ec419e81d3066a1dfc3c089d90e4e033c129820b02450116258804311f62ed44ae804b11aa0114395877f18c22ebc07d896a809705b400f89bb02c607ba022c16d11aa28444e4825303dd000e0218ba3008a274447d891b076a22743be877f0e6a1cac4fe80e5012607240918137019e000c4e48d2911a901165d184b118be248a021c9d309622792019c9ab124605a400689e503da261200bc16d02be09ac10681b1046e31dc050839b0066027c0568017056632dc06f8380807b08ec130402b82da0f2c0008679195202f402580e102be34046c7815b009e00ac03480b107be010c04284771b361262019c23704dd00c6117830e801300244e8402b8002152a012c0a1037d006e05b801a8047000412f401d849208fc053401b800200cc10a8067024604fc029813b1235006608088da801f027405081f702da00bc11b8007001e29ac03a807300b2250449388e10e1a24f2007c1f70122374c02c8dd903e22b8a003c6eb000e02840fb89c50032003c1ed824d018e0bf432283d9127e0edc138823f08b217642fa85c100e6295c52e832114be365c52c400f8036001c04e89c5001e0074060895901521a3c549401d8106001a00dc019000e19d4157822a8033271434889c5029e001c05081f700320abc49f8073073a09c412586eb0caa309413b8c5d0bf607ac531861f014235fc048818104fa0c5c3654019800e003c4e2809d0cea03044ac80a91521003e003809d11ed001e4e2817313390006003823d0002002e11d80d48003003c11e8245044a00640008007043a046c60d8c7b0015000611e8001004d0066007823d0032091c1e280d300023564019401980a208f406a801b001e06540c78001047a091407b806300be006200dc00f047a356200cc02b0d6e079c02a400f800e08f43228001003209340cf4007847a02ec000c1930001000e0018007042e003c11e81fb0c8a01dc531400f800e085c00181a50342003c1738044801f001c0078003034a085c050812501360a1c364835b1a6a007439e400f8006001c091800f0e7a30f456481650452295452f850114c1003e0038217001e186c19380b5061609fc038400f800e085c32281230006043469685f308d1001e001800f004a00640cf802302d208f412286b70036299c00381cb16d5006611e8018804b003c0108003034a068412f80fd066e02840128935122a23c44d189ad069e05143b38c8e804b0d8c3bf872b004a02fc46f8dbb1249009647d8dbb13a5008e19b80a106aa241449a80bf128d006e050802102f605d45d180ae801f1bac007800300361bbc0118225047a02dc06a803280471bac0b6823104be08b407a8ba3076a01e200dc0a10285006601380071a1200ca001c003045a000412d40038142008400080030296068c07e8d0101921bac0128019138a248c0b589008033006425c88f6803312e448b810704be271a001c0190822000c6bd40198002080400d811b0031006e0008201021a048a000c23d044a35ec000810b01e10006112823d1af6028409180c9048e06740cc82451a0205bc0898023193233a401e850f00ce006c03d805d00c2353c01880010b821b741e28056803735ec08981230a1e0be401e816f0036023403f803100021704026823b03de05dc0478ab68063141456b8b4716ce00c45b5404d81020d4434f804c819303240638245047a014401180db1b0e036206dc131018d0366063823d01e1035608d821d04e50326112800304f210440de4051845a00de0b68234804f009c01b80508177001c01940a1814202961168262814309d411e81d6813f08dc6e640199af60062032c0a1052a0192045c16d0461021e064899081070e74056407d954e27ac0964031861200c200cc07d0306006203ec11916c901e6492890313a636244e34007847a0894003841f00a101c6038801f8972007a038c9c500df12c44dd40338066072c0a08b6680a30144103406b84721fba021c043008e095a033cafb03562bfa015c02b039605045f34063840a018c0e58af68037019c00d840880cf006c65780d91a32088a031c1410409015e15c8079056d01560828b6b03b6299a029c1ef11b501460a081b88067298c0d58a5e805b04fc0f789d0805729dc0d58a78804f083c0a481e314bd001e112824504ce10842de800680471184707401983562dba002c0f51229000e0018005010e0954707822d04c9002607c8964800b000c1128087049e0152001c0030032002400281de803f12ac4e84005844a18ac05a802304fe00140138053003e2d32013c2250c56020c1248233045e02d4011827f004e001403884f902de00ac5b884810d1a) (ReplayFast.packedGroup 5 0x1014a01c2000c0030002001400484ab000d0026116800a800b000400689d08003006410f8005045e002400186eb001e268c0b888d50002022a007c0050012000c37584b1135605c446d8011027d0016002801900061bac038866d001e23ec46f88e901a20e9c06288e4801f006410f80030dd601c433680090b22003c4ae89810b0a0e9c4e480c50ae607344b5400f8962000c37580710cda26ac4b289850212161439b8a0b13b1001600280030dd6012406180bd1bbe2efa002c09d0026246c01088bf001213e4001800f000a0eb4062809901ba059c03e401382fa0084009809d002a26ac46d8029076a265c00480030dd609a435f813f140a09044ec40158962004e01088d513a2000c375809d134600341d680c50132021c4b5400f80060334065800507920252004c12300061bac0048070801b000c05589a28017000c375803680130074016400382d2003c00189ab001202940064009800600bc4d540038012000c00b800b002623ec44e877d0efe1cd43958c951b7e048c01e89c88027032c2c980150f920e2c563803b11d5002e00b80090026000c46f838b00161cac3bf836307aa0cfc1d7805b1221002e0b6825f0476237c6df891d007a094c005801a802f00240098003002e008c45f40178012000c00b802311a9005e00480030196164c3e4838b004622f2004c01700120eb41e6823b018a0b3200bc017013a26aa00bc013013a07e400783ad018a08ec079400f801e004e0098017003308ec5df803101d1004e00b8009002626aa00bc16d0142012413581c5004a005c00c801f004e094c0e186b701fe2b7c0d7817709620622013c1c5004a005c00c8d8f0246012409f81dd13a2274c47d898101122ed44a382af12b9007e0b68c09025e00e40238253004d0066106839b00ca2b0a00bc0250092006400b80a1025e070c07f823715c500660b682530059004e0048142801f00240a1809d001a002400780a511e226b45da8954801f00240a182ab01ba033411b8aba801b05b4004801f133a26ec0068917019608dc63b8d9d15750036004801f133a271402481ad001a005c157800e801b05b41ce820d055e0aac06b800e8013007c004806f02da004c0068009000602e400c89d312ba00ac48d8bbf007e0f0c03589811b6a056c19f80e303da02c44b58041139100ae1da8129006a04ec4e482550245006625880088027003400480030042235446e81f7002622fc09c802b04d9003600480030042003446a88dd119a07dc00983b1017222fc46480350272235a006c009000600841e6801f0032))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok19913 : (runProg 6 (evenMask 217) (s19913,get4 s19913 0) p19913).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1_H3_R1_H3_R1.H3 := by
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
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z303 := (m.upC 6 0 [7, 4, 22] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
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
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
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
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z537 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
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
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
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
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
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
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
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
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1088 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1166 := (m.upC 22 0 [18, 30, 54] (by decide))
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
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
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
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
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
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1365 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1377 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1392 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1393 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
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
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1427 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1439 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1441 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1447 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1453 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1456 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1461 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1465 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1469 := (m.upC 28 0 [29, 24] (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
  have Z1476 := (m.upC 28 0 [30, 60] (by decide))
  have Z1477 := (m.upC 28 0 [24, 20] (by decide))
  have Z1483 := (m.lowC 28 0 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [29, 30] (by decide))
  have Z1485 := (m.upC 28 1 [29, 24] (by decide))
  have Z1486 := (m.upC 28 1 [29, 20] (by decide))
  have Z1487 := (m.upC 28 1 [29, 12] (by decide))
  have Z1489 := (m.upC 28 1 [30, 24] (by decide))
  have Z1490 := (m.upC 28 1 [30, 20] (by decide))
  have Z1491 := (m.upC 28 1 [30, 12] (by decide))
  have Z1493 := (m.upC 28 1 [24, 20] (by decide))
  have Z1496 := (m.upC 28 1 [20, 12] (by decide))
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
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1567 := (m.upC 30 0 [28, 22, 14] (by decide))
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
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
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
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2037 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2090 := (m.upC 40 0 [41, 44, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2181 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2304 := (m.upC 44 0 [46, 60] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2313 := (m.upC 44 1 [45, 46] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2317 := (m.upC 44 1 [45, 12] (by decide))
  have Z2318 := (m.upC 44 1 [46, 40] (by decide))
  have Z2319 := (m.upC 44 1 [46, 36] (by decide))
  have Z2321 := (m.upC 44 1 [46, 12] (by decide))
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
  have Z2324 := (m.upC 44 1 [40, 12] (by decide))
  have Z2326 := (m.upC 44 1 [36, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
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
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2397 := (m.upC 46 0 [44, 38, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2452 := (m.upC 47 0 [43, 39, 63] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2494 := (m.upC 48 0 [49, 16] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2499 := (m.upC 48 0 [52, 56] (by decide))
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
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2758 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2760 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2851 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2854 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2857 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2913 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3020 := (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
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
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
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
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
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
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3854 := (m.conC 2 (by decide))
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
  have Z3881 := (m.conC 6 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4094 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4110 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4111 := (m.poolC true [11, 59] [32] 0 0 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4115 := (m.poolC true [11, 61] [32] 0 0 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4178 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4179 := (m.poolC true [13, 59] [32] 0 0 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4218 := (m.poolC true [14, 37] [16] 1 0 (by decide))
  have Z4219 := (m.poolC true [14, 37] [32] 0 0 (by decide))
  have Z4222 := (m.poolC true [14, 38] [16] 1 0 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4242 := (m.poolC true [14, 59] [16] 1 0 (by decide))
  have Z4243 := (m.poolC true [14, 59] [32] 0 0 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4270 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4274 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4275 := (m.poolC true [19, 35] [32] 0 0 (by decide))
  have Z4302 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4358 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4410 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4458 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4459 := (m.poolC true [25, 59] [32] 0 0 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4478 := (m.poolC true [26, 37] [16] 1 0 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4502 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4538 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4542 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4543 := (m.poolC true [31, 59] [32] 0 0 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4547 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4559 := (m.poolC true [35, 38] [32] 0 0 (by decide))
  have Z4578 := (m.poolC true [35, 59] [16] 1 0 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4599 := (m.poolC true [37, 42] [32] 0 0 (by decide))
  have Z4608 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4610 := (m.poolC true [37, 59] [16] 1 0 (by decide))
  have Z4611 := (m.poolC true [37, 59] [32] 0 0 (by decide))
  have Z4612 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4627 := (m.poolC true [38, 42] [32] 0 0 (by decide))
  have Z4634 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4635 := (m.poolC true [38, 55] [32] 0 0 (by decide))
  have Z4636 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4638 := (m.poolC true [38, 59] [16] 1 0 (by decide))
  have Z4639 := (m.poolC true [38, 59] [32] 0 0 (by decide))
  have Z4640 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4662 := (m.poolC true [41, 59] [16] 1 0 (by decide))
  have Z4663 := (m.poolC true [41, 59] [32] 0 0 (by decide))
  have Z4666 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4667 := (m.poolC true [41, 61] [32] 0 0 (by decide))
  have Z4682 := (m.poolC true [42, 59] [16] 1 0 (by decide))
  have Z4683 := (m.poolC true [42, 59] [32] 0 0 (by decide))
  have Z4687 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4698 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4699 := (m.poolC true [47, 59] [32] 0 0 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4711 := (m.poolC true [55, 59] [32] 0 0 (by decide))
  have Z4722 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4723 := (m.poolC true [59, 61] [32] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 38, 42] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 10] [12] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [12] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 27] [12] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [12] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 43] [12] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 51] [12] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 57] [12] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 58] [12] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [12] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6110 := (m.poolC false [6, 15] [12] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6126 := (m.poolC false [6, 27] [12] 1 0 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6174 := (m.poolC false [9, 15] [12] 1 0 (by decide))
  have Z6234 := (m.poolC false [10, 15] [12] 1 0 (by decide))
  have Z6293 := (m.poolC false [15, 17] [12] 0 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [12] 1 0 (by decide))
  have Z6295 := (m.poolC false [15, 17] [60] 0 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [12] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [12] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 33] [12] 1 0 (by decide))
  have Z6314 := (m.poolC false [15, 34] [12] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 43] [12] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 51] [12] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 53] [12] 1 0 (by decide))
  have Z6341 := (m.poolC false [15, 58] [12] 0 0 (by decide))
  have Z6342 := (m.poolC false [15, 58] [12] 1 0 (by decide))
  have Z6343 := (m.poolC false [15, 58] [60] 0 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [12] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [12] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 51] [12] 1 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6542 := (m.poolC false [33, 43] [12] 1 0 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6574 := (m.poolC false [34, 43] [12] 1 0 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 57] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 58] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 58] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 15, 57] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 58] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 43] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 53, 57] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 58] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 17, 58] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [10, 15, 54] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 15, 58] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [10, 17, 53] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [10, 17, 54] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [10, 17, 57] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 63] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 53] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 57] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 58] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 57] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 58] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 33, 57] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 58] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 34, 53] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 34, 57] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 58] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 43, 53] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 43, 57] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 43, 58] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 51, 58] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 53, 57] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 53, 58] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 54, 58] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 57, 58] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 58, 63] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 58] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 58] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 43, 58] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 54, 58] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [43, 51, 58] [] 0 0 (by decide))
  intro h8 h16 h40 h60 h72 h80 h88 h103 h120 h124 h127
  have u8 := posOk (f:=f) (i:=8) ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mpr h8)
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u40 := posOk (f:=f) (i:=40) ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mpr h40)
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u1 := Z1
  have u65 := Z2
  have u24 := (R u88 Z1201 88)
  have u29 := Z1466
  have u93 := Z1467
  have u104 := (R u40 Z2030 40)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u125 := (R u127 (R u109 (R u93 Z3147 93) 109) 127)
  have u63 := (R u127 Z3211 127)
  have good : Claims4 f s19913 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3879,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z957,Z6030,Z957,Z957⟩,Z1737,(R u113 Z2558 113)⟩,⟨⟨Z181,(R Z4559 u103 103),Z181,Z181⟩,⟨(R u88 Z1137 88),Z6850,(R u88 Z1137 88),(R u88 Z1137 88)⟩,(R u40 Z1936 40),(R u127 Z2828 127)⟩,⟨⟨Z472,(R (R (R Z5187 u60 60) u120 120) u124 124),Z472,Z472⟩,⟨Z1362,(R (R Z7303 u16 16) u80 80),Z1362,Z1362⟩,Z2198,Z3320⟩,⟨⟨Z581,(R (R (R Z5629 u60 60) u103 103) u124 124),Z581,Z581⟩,⟨(R u93 Z1493 93),(R (R Z7481 u16 16) u80 80),(R u93 Z1493 93),(R u93 Z1493 93)⟩,(R u109 Z2359 109),Z3616⟩⟩,⟨⟨⟨Z35,Z4162,Z35,Z35⟩,⟨Z998,(R (R Z6314 u16 16) u80 80),Z998,Z998⟩,(R Z1813 u103 103),(R u113 Z2613 113)⟩,⟨⟨(R u65 Z232 65),(R (R Z4662 u60 60) u124 124),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R u88 Z1183 88),Z6955,(R u88 Z1183 88),(R u88 Z1183 88)⟩,(R u40 Z1984 40),(R u113 Z2939 113)⟩,⟨⟨Z499,Z5305,Z499,Z499⟩,⟨Z1395,(R (R Z7402 u16 16) u80 80),Z1395,Z1395⟩,Z2242,Z3422⟩,⟨⟨(R Z613 u80 80),(R (R Z5728 u103 103) u120 120),(R Z613 u80 80),(R Z613 u80 80)⟩,⟨(R u93 Z1530 93),Z7515,(R u93 Z1530 93),(R u93 Z1530 93)⟩,(R u40 Z2452 40),Z3665⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4270,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u88 Z1027 88),Z6542,(R u88 Z1027 88),(R u88 Z1027 88)⟩,(R u40 Z1830 40),(R Z2677 u120 120)⟩,⟨⟨(R Z297 u72 72),Z4940,(R Z297 u72 72),(R Z297 u72 72)⟩,⟨(R u93 Z1286 93),Z7085,(R u93 Z1286 93),(R u93 Z1286 93)⟩,(R u40 Z2051 40),(R (R Z3020 u60 60) u63 63)⟩,⟨⟨Z530,Z5388,Z530,Z530⟩,⟨Z1427,(R (R Z7421 u16 16) u80 80),Z1427,Z1427⟩,Z2277,Z3488⟩,⟨⟨(R Z719 u80 80),(R Z5807 u120 120),(R Z719 u80 80),(R Z719 u80 80)⟩,⟨(R u93 Z1590 93),Z7538,(R u93 Z1590 93),(R u93 Z1590 93)⟩,(R u113 Z2508 113),Z3735⟩⟩,⟨⟨⟨(R u65 Z117 65),(R (R Z4458 u60 60) u124 124),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u93 Z1088 93),(R (R Z6786 u16 16) u80 80),(R u93 Z1088 93),(R u93 Z1088 93)⟩,Z1859,Z2755⟩,⟨⟨(R Z352 u103 103),Z5079,(R Z352 u103 103),(R Z352 u103 103)⟩,⟨Z1342,(R (R Z7200 u16 16) u80 80),Z1342,Z1342⟩,Z2159,(R u127 (R Z3258 u125 125) 127)⟩,⟨⟨Z557,(R Z5499 u120 120),Z557,Z557⟩,⟨(R Z1465 u124 124),(R (R Z7450 u16 16) u80 80),(R Z1465 u124 124),(R Z1465 u124 124)⟩,(R u109 Z2321 109),Z3540⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R Z5864 u120 120),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u88 Z1647 88),Z7618,(R u88 Z1647 88),(R u88 Z1647 88)⟩,(R u49 Z2526 49),Z3821⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4074,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z967,(R (R Z6110 u16 16) u80 80),Z967,Z967⟩,Z1760,(R u49 Z2578 49)⟩,⟨⟨(R Z188 u72 72),(R Z4608 u120 120),(R Z188 u72 72),(R Z188 u72 72)⟩,⟨Z1160,Z6918,Z1160,Z1160⟩,Z1956,(R u40 Z2846 40)⟩,⟨⟨Z482,(R Z5231 u120 120),Z482,Z482⟩,⟨Z1370,Z7310,Z1370,Z1370⟩,Z2212,Z3328⟩,⟨⟨(R Z591 u16 16),(R (R Z5660 u60 60) u124 124),(R Z591 u16 16),(R Z591 u16 16)⟩,⟨(R u29 Z1502 29),(R (R Z7486 u16 16) u80 80),(R u29 Z1502 29),(R u29 Z1502 29)⟩,(R u109 Z2363 109),Z3632⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4194,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1005,(R (R Z6341 u16 16) u80 80),Z1005,Z1005⟩,Z1818,(R u113 Z2617 113)⟩,⟨⟨(R u8 Z261 8),(R (R Z4682 u60 60) u124 124),(R u8 Z261 8),(R u8 Z261 8)⟩,⟨(R u88 Z1228 88),Z7054,(R u88 Z1228 88),(R u88 Z1228 88)⟩,(R u40 Z2033 40),Z2965⟩,⟨⟨Z504,Z5347,Z504,Z504⟩,⟨Z1406,(R (R Z7407 u16 16) u80 80),Z1406,Z1406⟩,Z2251,Z3451⟩,⟨⟨(R u45 (R u29 Z628 29) 45),(R (R Z5744 u60 60) u124 124),(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨(R u93 Z1534 93),Z7519,(R u93 Z1534 93),(R u93 Z1534 93)⟩,(R Z2484 u80 80),Z3710⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4322,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1031,Z6630,Z1031,Z1031⟩,Z1834,Z2681⟩,⟨⟨(R u8 Z308 8),(R (R Z4963 u60 60) u124 124),(R u8 Z308 8),(R u8 Z308 8)⟩,⟨Z1304,Z7091,Z1304,Z1304⟩,(R u109 Z2115 109),(R u127 Z3044 127)⟩,⟨⟨Z539,(R (R Z5400 u60 60) u124 124),Z539,Z539⟩,⟨Z1440,(R (R Z7437 u16 16) u80 80),Z1440,Z1440⟩,(R Z2291 u124 124),Z3495⟩,⟨⟨(R Z745 u16 16),(R (R (R Z5820 u60 60) u103 103) u124 124),(R Z745 u16 16),(R Z745 u16 16)⟩,⟨(R u127 (R u93 Z1594 93) 127),Z7553,(R u127 (R u93 Z1594 93) 127),(R u127 (R u93 Z1594 93) 127)⟩,(R u113 Z2512 113),Z3763⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z4498 u120 120),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1113,(R (R Z6791 u16 16) u80 80),Z1113,Z1113⟩,(R Z1866 u104 104),Z2768⟩,⟨⟨(R u40 (R u8 Z366 8) 40),(R (R Z5124 u60 60) u124 124),(R u40 (R u8 Z366 8) 40),(R u40 (R u8 Z366 8) 40)⟩,⟨Z1348,Z7206,Z1348,Z1348⟩,Z2178,(R u127 (R Z3263 u125 125) 127)⟩,⟨⟨Z562,(R (R Z5562 u103 103) u120 120),Z562,Z562⟩,⟨(R u29 Z1473 29),(R (R Z7456 u16 16) u80 80),(R u29 Z1473 29),(R u29 Z1473 29)⟩,(R (R u109 Z2328 109) u125 125),Z3572⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z5958,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z7712,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,(R u49 Z2530 49),Z3847⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z4111 u60 60) u124 124),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z985,(R (R Z6174 u16 16) u80 80),Z985,Z985⟩,Z1765,(R u49 Z2589 49)⟩,⟨⟨(R Z192 u72 72),(R Z4627 u103 103),(R Z192 u72 72),(R Z192 u72 72)⟩,⟨(R Z1172 u24 24),(R (R Z6940 u16 16) u80 80),(R Z1172 u24 24),(R Z1172 u24 24)⟩,Z1968,(R u40 Z2857 40)⟩,⟨⟨Z488,(R (R Z5244 u60 60) u124 124),Z488,Z488⟩,⟨Z1381,Z7315,Z1381,Z1381⟩,Z2223,Z3351⟩,⟨⟨Z599,(R (R (R Z5684 u60 60) u103 103) u124 124),Z599,Z599⟩,⟨(R u29 Z1506 29),Z7492,(R u29 Z1506 29),(R u29 Z1506 29)⟩,(R u45 Z2395 45),Z3639⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4219,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1018,Z6350,Z1018,Z1018⟩,Z1822,(R Z2650 u60 60)⟩,⟨⟨Z282,(R (R Z4699 u60 60) u124 124),Z282,Z282⟩,⟨(R (R u88 Z1249 88) u120 120),(R (R Z7075 u16 16) u80 80),(R (R u88 Z1249 88) u120 120),(R (R u88 Z1249 88) u120 120)⟩,(R u40 (R u8 Z2040 8) 40),Z2991⟩,⟨⟨Z509,Z5357,Z509,Z509⟩,⟨Z1410,(R (R Z7412 u16 16) u80 80),Z1410,Z1410⟩,Z2264,Z3456⟩,⟨⟨(R u109 (R u93 Z660 93) 109),(R Z5763 u103 103),(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u29 Z1554 29),Z7525,(R u29 Z1554 29),(R u29 Z1554 29)⟩,(R u49 Z2490 49),Z3719⟩⟩,⟨⟨⟨(R u1 Z99 1),Z4370,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨Z1035,Z6755,Z1035,Z1035⟩,Z1838,(R u113 Z2719 113)⟩,⟨⟨Z320,(R (R Z5018 u60 60) u124 124),Z320,Z320⟩,⟨Z1321,(R (R Z7188 u16 16) u80 80),Z1321,Z1321⟩,Z2133,Z3180⟩,⟨⟨Z544,(R (R Z5415 u60 60) u124 124),Z544,Z544⟩,⟨Z1450,(R (R Z7441 u16 16) u80 80),Z1450,Z1450⟩,(R u45 Z2304 45),Z3501⟩,⟨⟨Z768,(R (R (R (R Z5832 u60 60) u103 103) u120 120) u124 124),Z768,Z768⟩,⟨(R Z1628 u24 24),Z7559,(R Z1628 u24 24),(R Z1628 u24 24)⟩,(R u113 Z2516 113),Z3794⟩⟩,⟨⟨⟨Z141,(R Z4522 u103 103),Z141,Z141⟩,⟨(R Z1119 u24 24),Z6800,(R Z1119 u24 24),(R Z1119 u24 24)⟩,Z1871,(R Z2782 u120 120)⟩,⟨⟨Z429,(R (R Z5145 u60 60) u124 124),Z429,Z429⟩,⟨Z1353,Z7218,Z1353,Z1353⟩,Z2184,(R u127 Z3293 127)⟩,⟨⟨Z567,(R (R (R Z5581 u60 60) u120 120) u124 124),Z567,Z567⟩,⟨(R u29 Z1483 29),(R (R Z7469 u16 16) u80 80),(R u29 Z1483 29),(R u29 Z1483 29)⟩,(R u45 Z2335 45),Z3582⟩,⟨⟨Z907,Z5974,Z907,Z907⟩,⟨(R u113 (R u65 Z1701 65) 113),Z7776,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,(R u113 Z2550 113),Z3866⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z4134,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z991,(R (R Z6295 u16 16) u80 80),Z991,Z991⟩,Z1789,(R u113 Z2603 113)⟩,⟨⟨(R u1 Z206 1),(R (R (R Z4638 u60 60) u103 103) u124 124),(R u1 Z206 1),(R u1 Z206 1)⟩,⟨(R u88 Z1179 88),Z6946,(R u88 Z1179 88),(R u88 Z1179 88)⟩,(R Z1973 u104 104),(R u49 Z2913 49)⟩,⟨⟨Z495,(R (R Z5288 u103 103) u120 120),Z495,Z495⟩,⟨Z1391,Z7319,Z1391,Z1391⟩,Z2237,Z3393⟩,⟨⟨Z606,(R (R Z5705 u60 60) u124 124),Z606,Z606⟩,⟨(R u29 Z1510 29),Z7498,(R u29 Z1510 29),(R u29 Z1510 29)⟩,(R u109 Z2412 109),Z3645⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R Z4242 u60 60) u124 124),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u88 Z1022 88),Z6406,(R u88 Z1022 88),(R u88 Z1022 88)⟩,Z1826,(R Z2654 u60 60)⟩,⟨⟨Z293,(R (R Z4722 u60 60) u124 124),Z293,Z293⟩,⟨(R (R u88 (R Z1253 u72 72) 88) u120 120),(R (R Z7080 u16 16) u80 80),(R (R u88 (R Z1253 u72 72) 88) u120 120),(R (R u88 (R Z1253 u72 72) 88) u120 120)⟩,(R u40 (R u8 Z2046 8) 40),(R Z2996 u124 124)⟩,⟨⟨Z518,(R (R Z5379 u60 60) u124 124),Z518,Z518⟩,⟨Z1414,(R (R Z7417 u16 16) u80 80),Z1414,Z1414⟩,Z2269,Z3463⟩,⟨⟨(R Z695 u16 16),(R Z5791 u103 103),(R Z695 u16 16),(R Z695 u16 16)⟩,⟨(R u29 Z1565 29),Z7532,(R u29 Z1565 29),(R u29 Z1565 29)⟩,(R u49 Z2499 49),Z3729⟩⟩,⟨⟨⟨(R u1 Z103 1),(R (R Z4410 u60 60) u124 124),(R u1 Z103 1),(R u1 Z103 1)⟩,⟨(R u93 Z1070 93),(R (R Z6780 u16 16) u80 80),(R u93 Z1070 93),(R u93 Z1070 93)⟩,Z1852,Z2748⟩,⟨⟨(R (R Z348 u72 72) u103 103),(R (R Z5048 u60 60) u124 124),(R (R Z348 u72 72) u103 103),(R (R Z348 u72 72) u103 103)⟩,⟨Z1330,(R (R Z7195 u16 16) u80 80),Z1330,Z1330⟩,Z2151,(R Z3207 u125 125)⟩,⟨⟨Z548,(R (R Z5478 u60 60) u124 124),Z548,Z548⟩,⟨Z1460,(R (R Z7446 u16 16) u80 80),Z1460,Z1460⟩,(R u109 Z2315 109),Z3524⟩,⟨⟨(R Z774 u80 80),(R (R (R Z5847 u60 60) u120 120) u124 124),(R Z774 u80 80),(R Z774 u80 80)⟩,⟨(R (R Z1632 u16 16) u24 24),Z7583,(R (R Z1632 u16 16) u24 24),(R (R Z1632 u16 16) u24 24)⟩,Z2522,Z3800⟩⟩,⟨⟨⟨Z165,(R (R Z4542 u60 60) u124 124),Z165,Z165⟩,⟨(R u88 Z1132 88),Z6833,(R u88 Z1132 88),(R u88 Z1132 88)⟩,(R u109 Z1906 109),(R Z2786 u120 120)⟩,⟨⟨(R u65 Z452 65),(R (R Z5168 u103 103) u120 120),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1357,(R (R Z7293 u16 16) u80 80),Z1357,Z1357⟩,Z2189,(R (R Z3316 u120 120) u124 124)⟩,⟨⟨Z574,(R (R Z5605 u60 60) u124 124),Z574,Z574⟩,⟨(R u93 Z1487 93),(R (R Z7474 u16 16) u80 80),(R u93 Z1487 93),(R u93 Z1487 93)⟩,(R u45 Z2339 45),Z3596⟩,⟨⟨Z932,Z6002,Z932,Z932⟩,⟨Z1733,Z7821,Z1733,Z1733⟩,(R u113 Z2554 113),Z3875⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3881,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z959,(R (R Z6042 u16 16) u80 80),Z959,Z959⟩,Z1749,Z2575⟩,⟨⟨Z182,(R (R Z4578 u60 60) u124 124),Z182,Z182⟩,⟨Z1140,Z6863,Z1140,Z1140⟩,(R u40 Z1937 40),(R (R Z2836 u103 103) u120 120)⟩,⟨⟨Z475,(R (R Z5190 u60 60) u124 124),Z475,Z475⟩,⟨Z1365,(R (R Z7305 u16 16) u80 80),Z1365,Z1365⟩,Z2199,Z3321⟩,⟨⟨Z585,(R (R Z5644 u60 60) u124 124),Z585,Z585⟩,⟨(R u93 Z1496 93),(R (R Z7482 u16 16) u80 80),(R u93 Z1496 93),(R u93 Z1496 93)⟩,(R u109 Z2360 109),Z3618⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R Z4178 u60 60) u124 124),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z999,(R (R Z6322 u16 16) u80 80),Z999,Z999⟩,(R Z1814 u103 103),(R u113 Z2614 113)⟩,⟨⟨(R u65 Z233 65),(R (R Z4663 u60 60) u124 124),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R u88 Z1184 88),Z7028,(R u88 Z1184 88),(R u88 Z1184 88)⟩,(R u40 Z1987 40),(R Z2942 u125 125)⟩,⟨⟨Z501,(R (R (R Z5307 u60 60) u120 120) u124 124),Z501,Z501⟩,⟨Z1396,(R (R Z7404 u16 16) u80 80),Z1396,Z1396⟩,Z2243,Z3427⟩,⟨⟨(R Z614 u80 80),(R (R (R Z5729 u60 60) u103 103) u124 124),(R Z614 u80 80),(R Z614 u80 80)⟩,⟨(R u93 Z1531 93),Z7516,(R u93 Z1531 93),(R u93 Z1531 93)⟩,Z2467,Z3691⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4274,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u88 Z1028 88),Z6546,(R u88 Z1028 88),(R u88 Z1028 88)⟩,(R u40 Z1831 40),(R Z2678 u124 124)⟩,⟨⟨(R Z299 u72 72),(R Z4944 u103 103),(R Z299 u72 72),(R Z299 u72 72)⟩,⟨(R u93 Z1287 93),Z7086,(R u93 Z1287 93),(R u93 Z1287 93)⟩,(R u45 Z2084 45),(R u127 Z3037 127)⟩,⟨⟨Z531,(R Z5391 u103 103),Z531,Z531⟩,⟨Z1430,(R (R Z7422 u16 16) u80 80),Z1430,Z1430⟩,Z2279,Z3489⟩,⟨⟨(R Z720 u80 80),Z5809,(R Z720 u80 80),(R Z720 u80 80)⟩,⟨(R u93 Z1591 93),Z7546,(R u93 Z1591 93),(R u93 Z1591 93)⟩,(R u113 Z2509 113),Z3737⟩⟩,⟨⟨⟨(R u65 Z118 65),(R (R Z4459 u60 60) u124 124),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1091,(R (R Z6787 u16 16) u80 80),Z1091,Z1091⟩,Z1860,Z2757⟩,⟨⟨(R u8 Z354 8),(R (R Z5099 u60 60) u124 124),(R u8 Z354 8),(R u8 Z354 8)⟩,⟨Z1344,(R (R Z7201 u16 16) u80 80),Z1344,Z1344⟩,Z2173,(R u127 (R Z3259 u125 125) 127)⟩,⟨⟨Z559,Z5501,Z559,Z559⟩,⟨(R u29 Z1468 29),(R (R Z7451 u16 16) u80 80),(R u29 Z1468 29),(R u29 Z1468 29)⟩,(R u109 Z2322 109),Z3542⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R (R Z5866 u60 60) u124 124),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u88 Z1650 88),Z7619,(R u88 Z1650 88),(R u88 Z1650 88)⟩,(R u49 Z2527 49),Z3823⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4078,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z979,Z6114,Z979,Z979⟩,Z1761,(R u49 Z2579 49)⟩,⟨⟨(R Z189 u72 72),(R (R Z4610 u60 60) u124 124),(R Z189 u72 72),(R Z189 u72 72)⟩,⟨Z1166,(R (R Z6932 u16 16) u80 80),Z1166,Z1166⟩,Z1957,Z2851⟩,⟨⟨Z483,(R (R Z5232 u60 60) u124 124),Z483,Z483⟩,⟨Z1374,Z7311,Z1374,Z1374⟩,Z2213,Z3333⟩,⟨⟨Z593,(R (R Z5669 u60 60) u124 124),Z593,Z593⟩,⟨(R u29 Z1503 29),(R (R Z7488 u16 16) u80 80),(R u29 Z1503 29),(R u29 Z1503 29)⟩,(R u109 Z2364 109),Z3633⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4206,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1009,(R (R Z6342 u16 16) u80 80),Z1009,Z1009⟩,(R u40 Z1819 40),Z2628⟩,⟨⟨(R u8 Z262 8),(R (R Z4683 u60 60) u124 124),(R u8 Z262 8),(R u8 Z262 8)⟩,⟨(R u88 Z1229 88),(R (R Z7068 u16 16) u80 80),(R u88 Z1229 88),(R u88 Z1229 88)⟩,(R u40 (R u8 Z2034 8) 40),(R Z2968 u60 60)⟩,⟨⟨Z506,(R (R Z5349 u60 60) u124 124),Z506,Z506⟩,⟨Z1407,(R (R Z7408 u16 16) u80 80),Z1407,Z1407⟩,Z2255,Z3452⟩,⟨⟨(R u45 (R u29 Z634 29) 45),(R (R (R Z5747 u60 60) u120 120) u124 124),(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨(R u93 Z1535 93),Z7520,(R u93 Z1535 93),(R u93 Z1535 93)⟩,(R (R Z2485 u80 80) u104 104),Z3715⟩⟩,⟨⟨⟨(R u1 Z90 1),Z4326,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R u88 Z1032 88),(R (R Z6716 u16 16) u80 80),(R u88 Z1032 88),(R u88 Z1032 88)⟩,(R u40 Z1835 40),(R u49 Z2682 49)⟩,⟨⟨(R u8 Z309 8),Z4996,(R u8 Z309 8),(R u8 Z309 8)⟩,⟨Z1307,Z7092,Z1307,Z1307⟩,(R u109 Z2116 109),(R Z3049 u124 124)⟩,⟨⟨Z541,Z5403,Z541,Z541⟩,⟨Z1441,(R (R Z7438 u16 16) u80 80),Z1441,Z1441⟩,(R Z2292 u124 124),Z3496⟩,⟨⟨(R Z747 u16 16),(R (R (R Z5825 u60 60) u103 103) u124 124),(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R u127 (R u93 Z1595 93) 127),Z7555,(R u127 (R u93 Z1595 93) 127),(R u127 (R u93 Z1595 93) 127)⟩,(R u113 Z2513 113),Z3765⟩⟩,⟨⟨⟨(R u65 Z128 65),(R (R Z4502 u60 60) u124 124),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1114,(R (R Z6792 u16 16) u80 80),Z1114,Z1114⟩,(R Z1867 u104 104),Z2769⟩,⟨⟨(R (R (R u8 Z374 8) u16 16) u24 24),(R (R Z5135 u60 60) u124 124),(R (R (R u8 Z374 8) u16 16) u24 24),(R (R (R u8 Z374 8) u16 16) u24 24)⟩,⟨Z1349,Z7209,Z1349,Z1349⟩,Z2181,Z3264⟩,⟨⟨Z563,(R (R (R Z5563 u60 60) u103 103) u124 124),Z563,Z563⟩,⟨(R u29 Z1474 29),(R (R Z7458 u16 16) u80 80),(R u29 Z1474 29),(R u29 Z1474 29)⟩,Z2329,Z3574⟩,⟨⟨Z883,Z5962,Z883,Z883⟩,⟨(R u49 (R u1 Z1678 1) 49),Z7718,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,(R u49 Z2531 49),Z3854⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4114,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z986,(R (R Z6234 u16 16) u80 80),Z986,Z986⟩,Z1770,(R u49 Z2590 49)⟩,⟨⟨(R Z193 u72 72),(R (R Z4634 u103 103) u120 120),(R Z193 u72 72),(R Z193 u72 72)⟩,⟨(R u88 Z1175 88),(R (R Z6941 u16 16) u80 80),(R u88 Z1175 88),(R u88 Z1175 88)⟩,Z1969,Z2893⟩,⟨⟨Z489,(R (R Z5255 u60 60) u124 124),Z489,Z489⟩,⟨Z1383,Z7316,Z1383,Z1383⟩,Z2224,Z3352⟩,⟨⟨Z600,(R (R Z5690 u60 60) u124 124),Z600,Z600⟩,⟨(R u29 Z1507 29),Z7494,(R u29 Z1507 29),(R u29 Z1507 29)⟩,(R u45 Z2397 45),Z3641⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4222 u103 103),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1019,Z6358,Z1019,Z1019⟩,(R u40 Z1823 40),Z2651⟩,⟨⟨Z283,(R (R Z4700 u60 60) u124 124),Z283,Z283⟩,⟨(R (R u88 (R Z1250 u72 72) 88) u120 120),(R (R Z7077 u16 16) u80 80),(R (R u88 (R Z1250 u72 72) 88) u120 120),(R (R u88 (R Z1250 u72 72) 88) u120 120)⟩,(R u40 (R u8 Z2043 8) 40),(R Z2993 u124 124)⟩,⟨⟨Z510,Z5368,Z510,Z510⟩,⟨Z1411,(R (R Z7413 u16 16) u80 80),Z1411,Z1411⟩,(R Z2266 u60 60),Z3458⟩,⟨⟨(R u109 (R u93 Z663 93) 109),(R (R (R Z5765 u60 60) u103 103) u124 124),(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u29 Z1555 29),Z7527,(R u29 Z1555 29),(R u29 Z1555 29)⟩,(R u49 Z2491 49),Z3724⟩⟩,⟨⟨⟨(R u1 Z100 1),Z4378,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1039,Z6758,Z1039,Z1039⟩,Z1846,(R Z2731 u125 125)⟩,⟨⟨Z340,(R (R Z5026 u60 60) u124 124),Z340,Z340⟩,⟨Z1322,(R (R Z7191 u16 16) u80 80),Z1322,Z1322⟩,Z2136,Z3181⟩,⟨⟨Z545,(R (R Z5451 u60 60) u124 124),Z545,Z545⟩,⟨Z1451,(R (R Z7442 u16 16) u80 80),Z1451,Z1451⟩,(R u45 Z2312 45),Z3503⟩,⟨⟨(R Z771 u80 80),(R (R (R Z5835 u60 60) u103 103) u124 124),(R Z771 u80 80),(R Z771 u80 80)⟩,⟨(R Z1629 u16 16),Z7560,(R Z1629 u16 16),(R Z1629 u16 16)⟩,(R u113 Z2517 113),Z3795⟩⟩,⟨⟨⟨(R u8 Z158 8),Z4527,(R u8 Z158 8),(R u8 Z158 8)⟩,⟨(R Z1121 u24 24),Z6807,(R Z1121 u24 24),(R Z1121 u24 24)⟩,(R u45 Z1873 45),(R Z2783 u120 120)⟩,⟨⟨(R u65 Z434 65),(R Z5157 u103 103),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1354,Z7245,Z1354,Z1354⟩,Z2185,(R u127 Z3294 127)⟩,⟨⟨Z568,(R (R Z5584 u60 60) u124 124),Z568,Z568⟩,⟨(R u93 Z1484 93),(R (R Z7470 u16 16) u80 80),(R u93 Z1484 93),(R u93 Z1484 93)⟩,(R u45 Z2336 45),Z3585⟩,⟨⟨Z920,Z5978,Z920,Z920⟩,⟨(R u113 (R u65 Z1704 65) 113),Z7777,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,(R u113 Z2551 113),Z3868⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z4138,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z992,(R (R Z6298 u16 16) u80 80),Z992,Z992⟩,Z1791,(R u113 Z2604 113)⟩,⟨⟨(R u1 Z207 1),(R (R (R Z4639 u60 60) u103 103) u124 124),(R u1 Z207 1),(R u1 Z207 1)⟩,⟨(R u88 Z1180 88),Z6949,(R u88 Z1180 88),(R u88 Z1180 88)⟩,(R Z1974 u104 104),(R u113 Z2921 113)⟩,⟨⟨Z496,(R (R (R Z5289 u60 60) u103 103) u124 124),Z496,Z496⟩,⟨Z1392,(R (R Z7398 u16 16) u80 80),Z1392,Z1392⟩,Z2238,Z3410⟩,⟨⟨Z607,Z5720,Z607,Z607⟩,⟨(R u93 Z1527 93),Z7500,(R u93 Z1527 93),(R u93 Z1527 93)⟩,(R u127 (R u109 Z2420 109) 127),Z3647⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R Z4243 u60 60) u124 124),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1023,Z6426,Z1023,Z1023⟩,Z1827,Z2670⟩,⟨⟨(R Z294 u72 72),(R (R Z4723 u60 60) u124 124),(R Z294 u72 72),(R Z294 u72 72)⟩,⟨(R u29 Z1255 29),(R (R Z7081 u16 16) u80 80),(R u29 Z1255 29),(R u29 Z1255 29)⟩,(R u40 (R u8 Z2048 8) 40),Z2997⟩,⟨⟨Z519,(R Z5382 u103 103),Z519,Z519⟩,⟨Z1416,(R (R Z7418 u16 16) u80 80),Z1416,Z1416⟩,Z2272,Z3464⟩,⟨⟨Z714,(R (R (R Z5793 u60 60) u103 103) u124 124),Z714,Z714⟩,⟨(R u29 Z1567 29),Z7533,(R u29 Z1567 29),(R u29 Z1567 29)⟩,(R u49 Z2505 49),Z3730⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4422,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R u93 Z1076 93),(R (R Z6782 u16 16) u80 80),(R u93 Z1076 93),(R u93 Z1076 93)⟩,Z1853,Z2749⟩,⟨⟨(R (R Z349 u72 72) u103 103),(R (R (R Z5051 u60 60) u120 120) u124 124),(R (R Z349 u72 72) u103 103),(R (R Z349 u72 72) u103 103)⟩,⟨Z1335,(R (R Z7196 u16 16) u80 80),Z1335,Z1335⟩,Z2152,(R Z3208 u125 125)⟩,⟨⟨Z550,(R (R Z5484 u103 103) u120 120),Z550,Z550⟩,⟨(R Z1461 u124 124),(R (R Z7447 u16 16) u80 80),(R Z1461 u124 124),(R Z1461 u124 124)⟩,(R u109 Z2317 109),Z3528⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R (R Z5854 u60 60) u124 124),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u88 Z1637 88),Z7588,(R u88 Z1637 88),(R u88 Z1637 88)⟩,(R u49 Z2523 49),Z3811⟩⟩,⟨⟨⟨Z175,(R (R Z4543 u60 60) u124 124),Z175,Z175⟩,⟨(R u88 Z1133 88),Z6841,(R u88 Z1133 88),(R u88 Z1133 88)⟩,(R u109 Z1917 109),Z2787⟩,⟨⟨Z455,(R (R (R Z5169 u60 60) u103 103) u124 124),Z455,Z455⟩,⟨Z1358,(R (R Z7298 u16 16) u80 80),Z1358,Z1358⟩,Z2193,Z3317⟩,⟨⟨Z575,Z5618,Z575,Z575⟩,⟨(R u93 Z1489 93),(R (R Z7477 u16 16) u80 80),(R u93 Z1489 93),(R u93 Z1489 93)⟩,(R u109 Z2356 109),Z3613⟩,⟨⟨Z933,Z6006,Z933,Z933⟩,Z1734,(R u113 Z2555 113),Z3876⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z4050,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z960,Z6058,Z960,Z960⟩,Z1751,(R u49 Z2576 49)⟩,⟨⟨Z183,Z4595,Z183,Z183⟩,⟨Z1146,Z6871,Z1146,Z1146⟩,(R u40 Z1940 40),Z2841⟩,⟨⟨Z478,(R (R Z5205 u60 60) u124 124),Z478,Z478⟩,⟨Z1368,Z7307,Z1368,Z1368⟩,Z2209,Z3323⟩,⟨⟨(R Z588 u16 16),(R (R (R Z5647 u60 60) u120 120) u124 124),(R Z588 u16 16),(R Z588 u16 16)⟩,⟨(R (R u93 Z1499 93) u125 125),(R (R Z7484 u16 16) u80 80),(R (R u93 Z1499 93) u125 125),(R (R u93 Z1499 93) u125 125)⟩,(R u109 Z2361 109),Z3619⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R Z4179 u60 60) u124 124),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1003,(R (R Z6326 u16 16) u80 80),Z1003,Z1003⟩,Z1815,(R u113 Z2615 113)⟩,⟨⟨Z244,Z4666,Z244,Z244⟩,⟨Z1193,Z7039,Z1193,Z1193⟩,Z1996,Z2946⟩,⟨⟨Z502,(R (R Z5310 u60 60) u124 124),Z502,Z502⟩,⟨Z1401,(R (R Z7405 u16 16) u80 80),Z1401,Z1401⟩,Z2246,Z3430⟩,⟨⟨(R Z616 u80 80),(R Z5730 u103 103),(R Z616 u80 80),(R Z616 u80 80)⟩,⟨(R u93 Z1532 93),Z7517,(R u93 Z1532 93),(R u93 Z1532 93)⟩,(R Z2482 u104 104),Z3707⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4275,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1029,Z6574,Z1029,Z1029⟩,Z1832,(R (R Z2679 u120 120) u124 124)⟩,⟨⟨Z300,(R (R Z4949 u60 60) u124 124),Z300,Z300⟩,⟨(R u93 Z1292 93),Z7088,(R u93 Z1292 93),(R u93 Z1292 93)⟩,(R u45 Z2090 45),(R u127 Z3038 127)⟩,⟨⟨Z536,(R Z5392 u103 103),Z536,Z536⟩,⟨(R Z1437 u60 60),(R (R Z7434 u16 16) u80 80),(R Z1437 u60 60),(R Z1437 u60 60)⟩,Z2281,Z3491⟩,⟨⟨(R Z721 u80 80),(R (R (R Z5811 u60 60) u120 120) u124 124),(R Z721 u80 80),(R Z721 u80 80)⟩,⟨(R u127 (R u93 Z1592 93) 127),Z7550,(R u127 (R u93 Z1592 93) 127),(R u127 (R u93 Z1592 93) 127)⟩,(R u113 Z2510 113),Z3741⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4470,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1095,(R (R Z6788 u16 16) u80 80),Z1095,Z1095⟩,Z1864,Z2758⟩,⟨⟨(R u40 (R u8 Z357 8) 40),(R (R Z5112 u60 60) u124 124),(R u40 (R u8 Z357 8) 40),(R u40 (R u8 Z357 8) 40)⟩,⟨Z1345,Z7204,Z1345,Z1345⟩,Z2176,(R u127 (R Z3260 u125 125) 127)⟩,⟨⟨Z560,(R (R (R Z5503 u60 60) u120 120) u124 124),Z560,Z560⟩,⟨(R u29 Z1469 29),(R (R Z7454 u16 16) u80 80),(R u29 Z1469 29),(R u29 Z1469 29)⟩,(R u109 Z2324 109),Z3559⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R (R (R Z5869 u60 60) u120 120) u124 124),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R Z1655 u80 80),Z7688,(R Z1655 u80 80),(R Z1655 u80 80)⟩,(R u49 Z2528 49),Z3830⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4094,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z983,Z6126,Z983,Z983⟩,Z1762,(R u49 Z2587 49)⟩,⟨⟨(R Z190 u72 72),(R (R Z4611 u60 60) u124 124),(R Z190 u72 72),(R Z190 u72 72)⟩,⟨Z1167,(R (R Z6937 u16 16) u80 80),Z1167,Z1167⟩,Z1960,(R u40 Z2852 40)⟩,⟨⟨Z485,(R Z5239 u103 103),Z485,Z485⟩,⟨Z1377,Z7313,Z1377,Z1377⟩,Z2217,Z3337⟩,⟨⟨Z594,(R Z5672 u103 103),Z594,Z594⟩,⟨(R u29 Z1504 29),Z7490,(R u29 Z1504 29),(R u29 Z1504 29)⟩,(R u109 Z2365 109),Z3635⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4210,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u88 Z1016 88),(R (R Z6343 u16 16) u80 80),(R u88 Z1016 88),(R u88 Z1016 88)⟩,Z1820,Z2647⟩,⟨⟨(R u8 Z263 8),Z4687,(R u8 Z263 8),(R u8 Z263 8)⟩,⟨(R u88 Z1232 88),(R (R Z7072 u16 16) u80 80),(R u88 Z1232 88),(R u88 Z1232 88)⟩,(R u40 (R u8 Z2037 8) 40),(R Z2970 u60 60)⟩,⟨⟨Z507,Z5353,Z507,Z507⟩,⟨Z1408,(R (R Z7409 u16 16) u80 80),Z1408,Z1408⟩,Z2260,Z3454⟩,⟨⟨(R u45 (R u29 Z637 29) 45),(R (R Z5750 u60 60) u124 124),(R u45 (R u29 Z637 29) 45),(R u45 (R u29 Z637 29) 45)⟩,⟨(R u93 Z1536 93),Z7522,(R u93 Z1536 93),(R u93 Z1536 93)⟩,(R (R Z2486 u80 80) u104 104),Z3716⟩⟩,⟨⟨⟨(R u1 Z91 1),(R (R Z4358 u60 60) u124 124),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u88 Z1033 88),(R (R Z6733 u16 16) u80 80),(R u88 Z1033 88),(R u88 Z1033 88)⟩,(R u40 Z1836 40),(R u49 Z2688 49)⟩,⟨⟨(R u8 Z310 8),(R (R Z4999 u60 60) u124 124),(R u8 Z310 8),(R u8 Z310 8)⟩,⟨Z1316,Z7164,Z1316,Z1316⟩,(R u109 Z2121 109),(R u45 (R u29 Z3115 29) 45)⟩,⟨⟨Z542,(R (R Z5409 u60 60) u124 124),Z542,Z542⟩,⟨Z1442,(R (R Z7439 u16 16) u80 80),Z1442,Z1442⟩,(R u45 Z2297 45),Z3498⟩,⟨⟨(R Z748 u16 16),(R (R (R Z5829 u60 60) u103 103) u124 124),(R Z748 u16 16),(R Z748 u16 16)⟩,⟨Z1606,Z7557,Z1606,Z1606⟩,(R u113 Z2514 113),Z3767⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4506,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R Z1117 u24 24),Z6793,(R Z1117 u24 24),(R Z1117 u24 24)⟩,(R Z1869 u104 104),Z2780⟩,⟨⟨Z406,Z5139,Z406,Z406⟩,⟨Z1350,Z7210,Z1350,Z1350⟩,Z2182,Z3278⟩,⟨⟨Z564,(R (R Z5569 u60 60) u124 124),Z564,Z564⟩,⟨(R u29 Z1476 29),(R (R Z7459 u16 16) u80 80),(R u29 Z1476 29),(R u29 Z1476 29)⟩,(R u45 Z2333 45),Z3575⟩,⟨⟨Z894,Z5966,Z894,Z894⟩,⟨(R u49 (R u1 Z1679 1) 49),Z7738,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,(R u49 Z2532 49),Z3856⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4115,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z988,(R (R Z6293 u16 16) u80 80),Z988,Z988⟩,Z1787,(R u49 Z2591 49)⟩,⟨⟨Z194,(R (R Z4635 u103 103) u120 120),Z194,Z194⟩,⟨(R u88 Z1177 88),(R (R Z6944 u16 16) u80 80),(R u88 Z1177 88),(R u88 Z1177 88)⟩,(R Z1971 u104 104),(R u49 Z2895 49)⟩,⟨⟨Z491,(R (R Z5265 u60 60) u124 124),Z491,Z491⟩,⟨Z1388,Z7317,Z1388,Z1388⟩,Z2235,Z3357⟩,⟨⟨Z601,(R (R Z5695 u60 60) u124 124),Z601,Z601⟩,⟨(R u29 Z1508 29),Z7495,(R u29 Z1508 29),(R u29 Z1508 29)⟩,(R u109 Z2409 109),Z3642⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4227,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u88 Z1020 88),Z6362,(R u88 Z1020 88),(R u88 Z1020 88)⟩,(R u40 Z1824 40),(R Z2652 u60 60)⟩,⟨⟨Z290,(R (R (R Z4710 u60 60) u120 120) u124 124),Z290,Z290⟩,⟨(R (R u88 (R Z1251 u72 72) 88) u120 120),(R (R Z7078 u16 16) u80 80),(R (R u88 (R Z1251 u72 72) 88) u120 120),(R (R u88 (R Z1251 u72 72) 88) u120 120)⟩,(R u40 Z2044 40),(R Z2994 u124 124)⟩,⟨⟨Z511,(R (R Z5370 u60 60) u124 124),Z511,Z511⟩,⟨Z1412,(R (R Z7414 u16 16) u80 80),Z1412,Z1412⟩,(R Z2267 u60 60),Z3460⟩,⟨⟨(R u109 (R u93 Z664 93) 109),(R (R Z5780 u60 60) u124 124),(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u29 Z1556 29),Z7529,(R u29 Z1556 29),(R u29 Z1556 29)⟩,(R u49 Z2494 49),Z3725⟩⟩,⟨⟨⟨(R u1 Z101 1),Z4386,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R u29 Z1044 29),(R (R Z6764 u16 16) u80 80),(R u29 Z1044 29),(R u29 Z1044 29)⟩,Z1847,Z2734⟩,⟨⟨Z343,(R (R (R Z5033 u60 60) u103 103) u124 124),Z343,Z343⟩,⟨Z1323,(R (R Z7192 u16 16) u80 80),Z1323,Z1323⟩,Z2144,Z3182⟩,⟨⟨Z546,(R (R Z5461 u60 60) u124 124),Z546,Z546⟩,⟨Z1453,(R (R Z7443 u16 16) u80 80),Z1453,Z1453⟩,(R u109 Z2313 109),Z3505⟩,⟨⟨(R Z772 u80 80),(R (R Z5840 u60 60) u124 124),(R Z772 u80 80),(R Z772 u80 80)⟩,⟨(R (R Z1630 u16 16) u24 24),Z7562,(R (R Z1630 u16 16) u24 24),(R (R Z1630 u16 16) u24 24)⟩,(R u113 Z2519 113),Z3797⟩⟩,⟨⟨⟨(R u8 Z159 8),Z4534,(R u8 Z159 8),(R u8 Z159 8)⟩,⟨(R u88 Z1122 88),Z6812,(R u88 Z1122 88),(R u88 Z1122 88)⟩,Z1894,(R Z2784 u120 120)⟩,⟨⟨(R u65 Z440 65),Z5158,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1355,Z7258,Z1355,Z1355⟩,Z2186,(R u127 Z3300 127)⟩,⟨⟨Z569,(R (R Z5595 u60 60) u124 124),Z569,Z569⟩,⟨(R u93 Z1485 93),(R (R Z7471 u16 16) u80 80),(R u93 Z1485 93),(R u93 Z1485 93)⟩,(R u45 Z2337 45),Z3589⟩,⟨⟨Z930,Z5986,Z930,Z930⟩,⟨(R u113 (R u65 Z1705 65) 113),Z7784,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,(R u113 Z2552 113),Z3873⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4146,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z993,(R (R Z6306 u16 16) u80 80),Z993,Z993⟩,Z1800,(R u113 Z2605 113)⟩,⟨⟨(R u65 Z221 65),(R (R (R Z4640 u60 60) u103 103) u124 124),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u88 Z1181 88),Z6950,(R u88 Z1181 88),(R u88 Z1181 88)⟩,(R Z1976 u104 104),(R u113 Z2928 113)⟩,⟨⟨Z497,(R (R Z5295 u60 60) u124 124),Z497,Z497⟩,⟨Z1393,(R (R Z7400 u16 16) u80 80),Z1393,Z1393⟩,Z2239,Z3413⟩,⟨⟨Z611,(R (R Z5722 u60 60) u124 124),Z611,Z611⟩,⟨(R u93 Z1528 93),Z7512,(R u93 Z1528 93),(R u93 Z1528 93)⟩,(R u109 Z2421 109),Z3649⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4246,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1025,Z6510,Z1025,Z1025⟩,Z1828,(R (R Z2675 u120 120) u124 124)⟩,⟨⟨(R Z295 u72 72),(R (R Z4918 u60 60) u124 124),(R Z295 u72 72),(R Z295 u72 72)⟩,⟨Z1278,Z7082,Z1278,Z1278⟩,(R u40 (R u8 Z2049 8) 40),(R Z2998 u124 124)⟩,⟨⟨Z522,Z5383,Z522,Z522⟩,⟨Z1419,(R (R Z7419 u16 16) u80 80),Z1419,Z1419⟩,Z2273,Z3465⟩,⟨⟨Z715,(R Z5794 u103 103),Z715,Z715⟩,⟨(R u93 Z1582 93),Z7534,(R u93 Z1582 93),(R u93 Z1582 93)⟩,(R u113 Z2506 113),Z3732⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4426,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u93 Z1082 93),(R (R Z6783 u16 16) u80 80),(R u93 Z1082 93),(R u93 Z1082 93)⟩,Z1854,Z2750⟩,⟨⟨(R (R Z350 u72 72) u103 103),(R (R Z5054 u60 60) u124 124),(R (R Z350 u72 72) u103 103),(R (R Z350 u72 72) u103 103)⟩,⟨Z1336,(R (R Z7197 u16 16) u80 80),Z1336,Z1336⟩,Z2156,(R u127 Z3242 127)⟩,⟨⟨Z551,(R (R (R Z5485 u60 60) u103 103) u124 124),Z551,Z551⟩,⟨(R Z1462 u124 124),(R (R Z7448 u16 16) u80 80),(R Z1462 u124 124),(R Z1462 u124 124)⟩,(R u109 Z2318 109),Z3531⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R (R (R Z5857 u60 60) u120 120) u124 124),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u88 Z1641 88),Z7599,(R u88 Z1641 88),(R u88 Z1641 88)⟩,(R u49 Z2524 49),Z3813⟩⟩,⟨⟨⟨Z176,Z4546,Z176,Z176⟩,⟨(R u88 Z1134 88),Z6842,(R u88 Z1134 88),(R u88 Z1134 88)⟩,(R Z1920 u103 103),Z2797⟩,⟨⟨Z459,(R Z5170 u103 103),Z459,Z459⟩,⟨Z1359,(R (R Z7300 u16 16) u80 80),Z1359,Z1359⟩,Z2196,Z3318⟩,⟨⟨Z579,(R (R Z5622 u60 60) u124 124),Z579,Z579⟩,⟨(R u93 Z1490 93),(R (R Z7479 u16 16) u80 80),(R u93 Z1490 93),(R u93 Z1490 93)⟩,(R u109 Z2357 109),Z3614⟩,⟨⟨Z934,Z6018,Z934,Z934⟩,Z1735,(R u113 Z2556 113),Z3877⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z4070,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z962,Z6078,Z962,Z962⟩,Z1759,(R u49 Z2577 49)⟩,⟨⟨Z187,Z4599,Z187,Z187⟩,⟨Z1148,(R (R Z6886 u16 16) u80 80),Z1148,Z1148⟩,Z1943,(R u40 Z2843 40)⟩,⟨⟨Z481,(R (R Z5219 u60 60) u124 124),Z481,Z481⟩,⟨Z1369,Z7309,Z1369,Z1369⟩,Z2211,Z3325⟩,⟨⟨(R Z590 u16 16),(R (R Z5650 u60 60) u124 124),(R Z590 u16 16),(R Z590 u16 16)⟩,⟨(R u29 Z1501 29),(R (R Z7485 u16 16) u80 80),(R u29 Z1501 29),(R u29 Z1501 29)⟩,(R u109 Z2362 109),Z3620⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4182,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1004,(R (R Z6330 u16 16) u80 80),Z1004,Z1004⟩,(R Z1817 u103 103),(R u113 Z2616 113)⟩,⟨⟨Z247,Z4667,Z247,Z247⟩,⟨Z1200,(R (R Z7053 u16 16) u80 80),Z1200,Z1200⟩,(R u40 Z2032 40),Z2953⟩,⟨⟨Z503,Z5343,Z503,Z503⟩,⟨Z1404,(R (R Z7406 u16 16) u80 80),Z1404,Z1404⟩,Z2249,Z3434⟩,⟨⟨(R Z617 u80 80),(R (R Z5735 u60 60) u124 124),(R Z617 u80 80),(R Z617 u80 80)⟩,⟨(R u93 Z1533 93),Z7518,(R u93 Z1533 93),(R u93 Z1533 93)⟩,(R (R Z2483 u80 80) u104 104),Z3708⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z4302 u60 60) u124 124),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1030,Z6578,Z1030,Z1030⟩,Z1833,(R (R Z2680 u120 120) u124 124)⟩,⟨⟨(R u8 Z303 8),Z4959,(R u8 Z303 8),(R u8 Z303 8)⟩,⟨(R u93 Z1293 93),Z7089,(R u93 Z1293 93),(R u93 Z1293 93)⟩,(R u109 Z2110 109),(R u127 Z3042 127)⟩,⟨⟨Z537,(R (R (R Z5394 u60 60) u103 103) u124 124),Z537,Z537⟩,⟨(R Z1439 u60 60),(R (R Z7435 u16 16) u80 80),(R Z1439 u60 60),(R Z1439 u60 60)⟩,Z2286,Z3493⟩,⟨⟨Z724,(R (R Z5814 u60 60) u124 124),Z724,Z724⟩,⟨(R u93 Z1593 93),Z7552,(R u93 Z1593 93),(R u93 Z1593 93)⟩,(R u113 Z2511 113),Z3756⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4478,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1102,(R (R Z6790 u16 16) u80 80),Z1102,Z1102⟩,(R Z1865 u104 104),Z2760⟩,⟨⟨(R u40 (R u8 Z360 8) 40),Z5118,(R u40 (R u8 Z360 8) 40),(R u40 (R u8 Z360 8) 40)⟩,⟨Z1347,Z7205,Z1347,Z1347⟩,Z2177,(R u127 (R Z3261 u125 125) 127)⟩,⟨⟨Z561,(R (R Z5518 u60 60) u124 124),Z561,Z561⟩,⟨(R u29 Z1470 29),(R (R Z7455 u16 16) u80 80),(R u29 Z1470 29),(R u29 Z1470 29)⟩,(R u109 Z2326 109),Z3566⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z5954,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z7699,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,(R u49 Z2529 49),Z3843⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R Z4110 u60 60) u124 124),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z984,Z6146,Z984,Z984⟩,Z1763,(R u49 Z2588 49)⟩,⟨⟨Z191,(R (R Z4612 u60 60) u124 124),Z191,Z191⟩,⟨(R Z1169 u24 24),(R (R Z6939 u16 16) u80 80),(R Z1169 u24 24),(R Z1169 u24 24)⟩,Z1967,(R u40 Z2854 40)⟩,⟨⟨Z486,(R Z5243 u120 120),Z486,Z486⟩,⟨Z1380,Z7314,Z1380,Z1380⟩,Z2220,Z3339⟩,⟨⟨Z595,(R (R Z5677 u60 60) u124 124),Z595,Z595⟩,⟨(R u29 Z1505 29),Z7491,(R u29 Z1505 29),(R u29 Z1505 29)⟩,(R u45 Z2393 45),Z3637⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4218,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1017,(R (R Z6346 u16 16) u80 80),Z1017,Z1017⟩,Z1821,(R Z2649 u60 60)⟩,⟨⟨Z281,(R (R Z4698 u60 60) u124 124),Z281,Z281⟩,⟨(R u88 Z1238 88),(R (R Z7073 u16 16) u80 80),(R u88 Z1238 88),(R u88 Z1238 88)⟩,(R u40 (R u8 Z2039 8) 40),Z2982⟩,⟨⟨Z508,Z5354,Z508,Z508⟩,⟨Z1409,(R (R Z7410 u16 16) u80 80),Z1409,Z1409⟩,(R Z2263 u60 60),Z3455⟩,⟨⟨(R u109 (R u93 Z654 93) 109),(R Z5762 u103 103),(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨Z1553,Z7524,Z1553,Z1553⟩,(R (R Z2487 u80 80) u104 104),Z3718⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4362,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R u88 Z1034 88),(R (R Z6749 u16 16) u80 80),(R u88 Z1034 88),(R u88 Z1034 88)⟩,(R u40 Z1837 40),(R u113 Z2708 113)⟩,⟨⟨Z316,(R Z5013 u103 103),Z316,Z316⟩,⟨Z1317,Z7174,Z1317,Z1317⟩,(R u109 Z2122 109),Z3158⟩,⟨⟨Z543,(R (R (R Z5412 u60 60) u120 120) u124 124),Z543,Z543⟩,⟨Z1447,(R (R Z7440 u16 16) u80 80),Z1447,Z1447⟩,(R u45 Z2301 45),Z3500⟩,⟨⟨Z767,(R Z5830 u103 103),Z767,Z767⟩,⟨(R (R Z1627 u16 16) u24 24),Z7558,(R (R Z1627 u16 16) u24 24),(R (R Z1627 u16 16) u24 24)⟩,(R u113 Z2515 113),Z3793⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4518,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R Z1118 u24 24),Z6795,(R Z1118 u24 24),(R Z1118 u24 24)⟩,(R Z1870 u104 104),(R Z2781 u120 120)⟩,⟨⟨(R u1 Z408 1),(R Z5144 u120 120),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1351,Z7213,Z1351,Z1351⟩,Z2183,Z3279⟩,⟨⟨Z565,Z5579,Z565,Z565⟩,⟨(R u29 Z1477 29),(R (R Z7468 u16 16) u80 80),(R u29 Z1477 29),(R u29 Z1477 29)⟩,(R u45 Z2334 45),Z3581⟩,⟨⟨Z906,(R (R Z5970 u16 16) u80 80),Z906,Z906⟩,⟨(R u113 (R u65 Z1695 65) 113),Z7748,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,(R u113 Z2549 113),Z3861⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4130,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z989,(R (R Z6294 u16 16) u80 80),Z989,Z989⟩,Z1788,(R u113 Z2602 113)⟩,⟨⟨(R u1 Z195 1),(R (R Z4636 u103 103) u120 120),(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R u88 Z1178 88),(R (R Z6945 u16 16) u80 80),(R u88 Z1178 88),(R u88 Z1178 88)⟩,(R Z1972 u104 104),(R u49 Z2902 49)⟩,⟨⟨Z492,(R (R Z5282 u60 60) u124 124),Z492,Z492⟩,⟨Z1390,Z7318,Z1390,Z1390⟩,Z2236,Z3359⟩,⟨⟨Z605,(R (R (R Z5702 u60 60) u120 120) u124 124),Z605,Z605⟩,⟨(R u29 Z1509 29),Z7496,(R u29 Z1509 29),(R u29 Z1509 29)⟩,(R u127 (R u109 Z2411 109) 127),Z3644⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z4238 u120 120),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u88 Z1021 88),Z6378,(R u88 Z1021 88),(R u88 Z1021 88)⟩,(R u40 Z1825 40),(R Z2653 u60 60)⟩,⟨⟨Z291,(R (R (R Z4711 u60 60) u120 120) u124 124),Z291,Z291⟩,⟨(R (R u88 (R Z1252 u72 72) 88) u120 120),(R (R Z7079 u16 16) u80 80),(R (R u88 (R Z1252 u72 72) 88) u120 120),(R (R u88 (R Z1252 u72 72) 88) u120 120)⟩,(R u40 (R u8 Z2045 8) 40),(R Z2995 u124 124)⟩,⟨⟨Z512,(R Z5374 u103 103),Z512,Z512⟩,⟨Z1413,(R (R Z7416 u16 16) u80 80),Z1413,Z1413⟩,(R Z2268 u60 60),Z3462⟩,⟨⟨(R Z694 u16 16),(R (R (R Z5783 u60 60) u120 120) u124 124),(R Z694 u16 16),(R Z694 u16 16)⟩,⟨(R u29 Z1564 29),Z7530,(R u29 Z1564 29),(R u29 Z1564 29)⟩,(R u49 Z2496 49),Z3726⟩⟩,⟨⟨⟨(R u1 Z102 1),Z4402,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨Z1065,(R (R Z6779 u16 16) u80 80),Z1065,Z1065⟩,Z1848,Z2736⟩,⟨⟨(R Z347 u72 72),(R (R Z5039 u60 60) u124 124),(R Z347 u72 72),(R Z347 u72 72)⟩,⟨Z1327,(R (R Z7193 u16 16) u80 80),Z1327,Z1327⟩,Z2150,Z3195⟩,⟨⟨Z547,Z5476,Z547,Z547⟩,⟨Z1456,(R (R Z7444 u16 16) u80 80),Z1456,Z1456⟩,(R u109 Z2314 109),Z3506⟩,⟨⟨(R Z773 u80 80),(R (R Z5844 u60 60) u124 124),(R Z773 u80 80),(R Z773 u80 80)⟩,⟨(R (R Z1631 u16 16) u24 24),Z7582,(R (R Z1631 u16 16) u24 24),(R (R Z1631 u16 16) u24 24)⟩,(R u113 Z2521 113),Z3799⟩⟩,⟨⟨⟨(R u8 Z160 8),(R Z4538 u120 120),(R u8 Z160 8),(R u8 Z160 8)⟩,⟨(R u88 Z1125 88),Z6830,(R u88 Z1125 88),(R u88 Z1125 88)⟩,(R u109 Z1905 109),Z2785⟩,⟨⟨(R u65 Z446 65),(R (R Z5162 u60 60) u124 124),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1356,Z7259,Z1356,Z1356⟩,Z2188,Z3306⟩,⟨⟨Z573,Z5603,Z573,Z573⟩,⟨(R u93 Z1486 93),(R (R Z7472 u16 16) u80 80),(R u93 Z1486 93),(R u93 Z1486 93)⟩,(R u45 Z2338 45),Z3591⟩,⟨⟨Z931,Z5990,Z931,Z931⟩,⟨Z1729,Z7818,Z1729,Z1729⟩,(R u113 Z2553 113),Z3874⟩⟩⟩,⟨⟨⟨⟨(R u65 Z34 65),Z4147,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z997,(R (R Z6310 u16 16) u80 80),Z997,Z997⟩,(R Z1812 u103 103),(R u113 Z2612 113)⟩,⟨⟨(R u65 Z227 65),Z4651,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R u88 Z1182 88),Z6952,(R u88 Z1182 88),(R u88 Z1182 88)⟩,(R u40 Z1983 40),(R u113 Z2933 113)⟩,⟨⟨Z498,(R (R Z5300 u60 60) u124 124),Z498,Z498⟩,⟨Z1394,(R (R Z7401 u16 16) u80 80),Z1394,Z1394⟩,Z2240,Z3417⟩,⟨⟨(R Z612 u80 80),(R Z5727 u103 103),(R Z612 u80 80),(R Z612 u80 80)⟩,⟨(R u93 Z1529 93),Z7513,(R u93 Z1529 93),(R u93 Z1529 93)⟩,(R u127 (R u109 Z2424 109) 127),Z3651⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4247,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u88 Z1026 88),Z6534,(R u88 Z1026 88),(R u88 Z1026 88)⟩,(R u40 Z1829 40),(R (R Z2676 u120 120) u124 124)⟩,⟨⟨(R Z296 u72 72),(R (R Z4934 u60 60) u124 124),(R Z296 u72 72),(R Z296 u72 72)⟩,⟨(R u93 Z1281 93),Z7084,(R u93 Z1281 93),(R u93 Z1281 93)⟩,(R u40 (R u8 Z2050 8) 40),Z2999⟩,⟨⟨Z525,(R (R Z5387 u60 60) u124 124),Z525,Z525⟩,⟨Z1425,(R (R Z7420 u16 16) u80 80),Z1425,Z1425⟩,Z2275,Z3467⟩,⟨⟨(R Z718 u80 80),(R (R Z5799 u60 60) u124 124),(R Z718 u80 80),(R Z718 u80 80)⟩,⟨(R u127 (R u93 Z1583 93) 127),Z7536,(R u127 (R u93 Z1583 93) 127),(R u127 (R u93 Z1583 93) 127)⟩,(R u113 Z2507 113),Z3733⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4442,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u93 Z1083 93),(R (R Z6784 u16 16) u80 80),(R u93 Z1083 93),(R u93 Z1083 93)⟩,Z1858,Z2754⟩,⟨⟨(R (R Z351 u72 72) u103 103),(R (R Z5070 u60 60) u124 124),(R (R Z351 u72 72) u103 103),(R (R Z351 u72 72) u103 103)⟩,⟨Z1341,(R (R Z7199 u16 16) u80 80),Z1341,Z1341⟩,Z2158,(R u127 Z3244 127)⟩,⟨⟨Z555,(R (R Z5491 u60 60) u124 124),Z555,Z555⟩,⟨(R Z1463 u124 124),(R (R Z7449 u16 16) u80 80),(R Z1463 u124 124),(R Z1463 u124 124)⟩,(R u109 Z2319 109),Z3538⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R (R (R Z5863 u60 60) u120 120) u124 124),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R u88 Z1643 88),Z7612,(R u88 Z1643 88),(R u88 Z1643 88)⟩,(R u49 Z2525 49),Z3818⟩⟩,⟨⟨⟨Z177,Z4547,Z177,Z177⟩,⟨(R u88 Z1135 88),Z6849,(R u88 Z1135 88),(R u88 Z1135 88)⟩,Z1924,Z2810⟩,⟨⟨Z471,(R (R Z5175 u60 60) u124 124),Z471,Z471⟩,⟨Z1360,(R (R Z7301 u16 16) u80 80),Z1360,Z1360⟩,Z2197,Z3319⟩,⟨⟨Z580,(R Z5627 u103 103),Z580,Z580⟩,⟨(R u93 Z1491 93),(R (R Z7480 u16 16) u80 80),(R u93 Z1491 93),(R u93 Z1491 93)⟩,(R u109 Z2358 109),Z3615⟩,⟨⟨Z936,Z6022,Z936,Z936⟩,Z1736,(R u113 Z2557 113),Z3878⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p19913 ok19913)
